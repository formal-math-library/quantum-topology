/-
Cone data under unitary equivalences of representations on different spaces.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.IndexData

/-!
# Equivalent representations

A unitary equivalence of two representations carries frames, implementers, cone data and their
cocycles from one to the other.

## Main results

* `SharedLemmas.Quantum.Lattice.IsConeFrame.map`, `SharedLemmas.Quantum.Lattice.IsConeData.map`: frames
  and data.
* `SharedLemmas.TwistedConjugation.IsObstruction.map`: the cocycle.
-/

open SharedLemmas Quantum.Lattice SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

universe u v w

namespace SharedLemmas

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The unitaries of one space carried to another by a unitary map. -/
noncomputable def carryUnitary (e : H ≃ₗᵢ[ℂ] K) : unitary (H →L[ℂ] H) ≃⋆* unitary (K →L[ℂ] K) :=
  Unitary.mapEquiv (.ofClass e.conjStarAlgEquiv)

/-- A carried cocycle is the same one. -/
theorem TwistedConjugation.IsObstruction.map {G : Type*} [Group G]
    {W : G → unitary (H →L[ℂ] H)} {u : G → G → unitary (H →L[ℂ] H)} {c : G → G → G → Circle}
    (h : TwistedConjugation.IsObstruction (Unitary.scalarHom H) W u c) (e : H ≃ₗᵢ[ℂ] K) :
    TwistedConjugation.IsObstruction (Unitary.scalarHom K) (carryUnitary e ∘ W)
      (fun g k => carryUnitary e (u g k)) c := fun g k l => by
  have hsc : carryUnitary e (Unitary.scalarHom H (c g k l)) =
      Unitary.scalarHom K (c g k l) := Subtype.ext (by
    show e.conjStarAlgEquiv ((c g k l : ℂ) • (1 : H →L[ℂ] H)) = (c g k l : ℂ) • (1 : K →L[ℂ] K)
    rw [map_smul, map_one])
  have := congrArg (carryUnitary e) (h g k l)
  simp only [map_mul, map_inv, hsc, TwistedConjugation.conjBy] at this ⊢
  exact this

/-- An equivalent representation of an irreducible one is irreducible. -/
theorem StarAlgHom.IsIrreducibleRep.map {B : Type*} [CStarAlgebra B] {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)}
    {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} {e : H ≃ₗᵢ[ℂ] K} (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a)
    (hπ : π.IsIrreducibleRep) : ρ.IsIrreducibleRep := by
  have := hπ.1
  refine ⟨e.toLinearEquiv.toEquiv.symm.nontrivial, fun S hS hinv => ?_⟩
  have key : ∀ a x, e (π a x) = ρ a (e x) := fun a x => by
    rw [← he, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  rcases hπ.2 (S.comap e.toLinearEquiv.toLinearMap) (hS.preimage e.continuous)
    (fun b x hx => by
      show e (π b x) ∈ S
      rw [key]
      exact hinv b _ hx) with h | h
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
    have := (Submodule.eq_bot_iff _).1 h (e.symm y)
      (show e (e.symm y) ∈ S by rwa [LinearIsometryEquiv.apply_symm_apply])
    rw [← e.apply_symm_apply y, this, map_zero]
  · refine Or.inr (Submodule.eq_top_iff'.2 fun y => ?_)
    have := Submodule.eq_top_iff'.1 h (e.symm y)
    rwa [Submodule.mem_comap, show e.toLinearEquiv.toLinearMap (e.symm y) = y from
      e.apply_symm_apply y] at this

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {e : H ≃ₗᵢ[ℂ] K} {L R : Set V}

/-- The implementers in the equivalent representation are the carried ones. -/
theorem IsQuasiLocalAlgebra.implements_map_iff (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a)
    {I : Type*} {β : I → A ≃⋆ₐ[ℂ] A} {u : I → unitary (H →L[ℂ] H)} :
    hι.Implements Set.univ β (ρ.comp (hι.regionAlgebra Set.univ).subtype)
        (fun i => carryUnitary e (u i)) ↔
      hι.Implements Set.univ β (π.comp (hι.regionAlgebra Set.univ).subtype) u := by
  refine implements_univ_iff.trans
    (Iff.trans (forall₂_congr fun i a => ?_) implements_univ_iff.symm)
  rw [← he, ← he, ← (EquivLike.injective e.conjStarAlgEquiv).eq_iff, map_mul, map_mul, map_star]
  rfl

/-- A frame of an equivalent representation. -/
theorem IsConeFrame.map (hF : IsConeFrame hι π L R) (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a) :
    IsConeFrame hι ρ L R := by
  refine ⟨hF.disjoint, hF.isIrreducibleRep.map he, fun f hf g hg w hw => ?_,
    fun f hf g hg u w hu hw => ?_⟩
  · obtain ⟨w, rfl⟩ := (carryUnitary e).surjective w
    obtain ⟨u, hu⟩ := hF.exists_implements f hf g hg w ((implements_map_iff he).1 hw)
    exact ⟨_, (implements_map_iff he).2 hu⟩
  · obtain ⟨u, rfl⟩ := (carryUnitary e).surjective u
    obtain ⟨w, rfl⟩ := (carryUnitary e).surjective w
    exact (hF.commute f hf g hg u w ((implements_map_iff he).1 hu)
      ((implements_map_iff he).1 hw)).map _

/-- Cone data of an equivalent representation. -/
theorem IsConeData.map {G : Type*} [Group G] {β : G →* (A ≃⋆ₐ[ℂ] A)}
    {ηL ηR : G → A ≃⋆ₐ[ℂ] A} {W : G → unitary (H →L[ℂ] H)}
    (hD : IsConeData hι π L R β ηL ηR W) (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a) :
    IsConeData hι ρ L R β ηL ηR (carryUnitary e ∘ W) :=
  ⟨hD.left_mem, hD.right_mem, hD.preserving, (implements_map_iff he).2 hD.implements⟩

end Quantum.Lattice

end SharedLemmas
