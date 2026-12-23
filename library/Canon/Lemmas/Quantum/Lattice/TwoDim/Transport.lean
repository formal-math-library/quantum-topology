/-
Cone data under unitary equivalences of representations on different spaces.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.IndexData

/-!
# Equivalent representations

A unitary equivalence of two representations carries frames, implementers, cone data and their
cocycles from one to the other.

## Main results

* `Quantum.Lattice.IsConeFrame.map`, `Quantum.Lattice.IsConeData.map`: frames and data.
* `TwistedConjugation.IsObstruction.map`: the cocycle.
-/

universe u v w

namespace StarAlgHom

variable {B : Type*} [CStarAlgebra B] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- The unitaries of one space carried to another by a unitary map. -/
noncomputable def carryUnitary (e : H ≃ₗᵢ[ℂ] K) : unitary (H →L[ℂ] H) →* unitary (K →L[ℂ] K) where
  toFun u := ⟨e.conjStarAlgEquiv u, Unitary.mem_iff.2
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- A carried implementer implements in the equivalent representation. -/
theorem IsImplementer.map {e : H ≃ₗᵢ[ℂ] K} (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a)
    {f : B ≃⋆ₐ[ℂ] B} {u : unitary (H →L[ℂ] H)} (h : π.IsImplementer f u) :
    ρ.IsImplementer f (carryUnitary e u) := fun a => by
  rw [← he, ← he, h a, map_mul, map_mul, map_star]
  rfl

/-- An implementer of the equivalent representation is a carried one. -/
theorem IsImplementer.exists_map_eq {e : H ≃ₗᵢ[ℂ] K} (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a)
    {f : B ≃⋆ₐ[ℂ] B} {w : unitary (K →L[ℂ] K)} (h : ρ.IsImplementer f w) :
    ∃ u, carryUnitary e u = w ∧ π.IsImplementer f u := by
  let u : unitary (H →L[ℂ] H) := ⟨e.conjStarAlgEquiv.symm w, Unitary.mem_iff.2
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem w.2, map_one],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem w.2, map_one]⟩⟩
  refine ⟨u, Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply _), fun a => ?_⟩
  apply EquivLike.injective e.conjStarAlgEquiv
  rw [map_mul, map_mul, map_star, he, he, h a]
  show _ = e.conjStarAlgEquiv (e.conjStarAlgEquiv.symm _) * ρ a *
    star (e.conjStarAlgEquiv (e.conjStarAlgEquiv.symm _))
  rw [StarAlgEquiv.apply_symm_apply]

/-- An equivalent representation of an irreducible one is irreducible. -/
theorem IsIrreducibleRep.map {e : H ≃ₗᵢ[ℂ] K} (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a)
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

end StarAlgHom

/-- A carried cocycle is the same one. -/
theorem TwistedConjugation.IsObstruction.map {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {G : Type*} [Group G]
    {W : G → unitary (H →L[ℂ] H)} {u : G → G → unitary (H →L[ℂ] H)} {c : G → G → G → Circle}
    (h : IsObstruction (Unitary.scalarHom H) W u c) (e : H ≃ₗᵢ[ℂ] K) :
    IsObstruction (Unitary.scalarHom K) (StarAlgHom.carryUnitary e ∘ W)
      (fun g k => StarAlgHom.carryUnitary e (u g k)) c := fun g k l => by
  have hsc : StarAlgHom.carryUnitary e (Unitary.scalarHom H (c g k l)) =
      Unitary.scalarHom K (c g k l) := Subtype.ext (by
    show e.conjStarAlgEquiv ((c g k l : ℂ) • (1 : H →L[ℂ] H)) = (c g k l : ℂ) • (1 : K →L[ℂ] K)
    rw [map_smul, map_one])
  have := congrArg (StarAlgHom.carryUnitary e) (h g k l)
  simp only [map_mul, map_inv, hsc, TwistedConjugation.conjBy] at this ⊢
  exact this

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {e : H ≃ₗᵢ[ℂ] K} {L R : Set V}

/-- A frame of an equivalent representation. -/
theorem IsConeFrame.map (hF : IsConeFrame hι π L R) (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a) :
    IsConeFrame hι ρ L R := by
  refine ⟨hF.disjoint, hF.isIrreducibleRep.map he, fun f hf g hg w hw => ?_,
    fun f hf g hg u w hu hw => ?_⟩
  · obtain ⟨w', -, hw'⟩ := hw.exists_map_eq he
    obtain ⟨u, hu⟩ := hF.exists_implementer f hf g hg w' hw'
    exact ⟨_, hu.map he⟩
  · obtain ⟨u', rfl, hu'⟩ := hu.exists_map_eq he
    obtain ⟨w', rfl, hw'⟩ := hw.exists_map_eq he
    exact (hF.commute f hf g hg u' w' hu' hw').map _

/-- Cone data of an equivalent representation. -/
theorem IsConeData.map {G : Type*} [Group G] {β : G →* (A ≃⋆ₐ[ℂ] A)}
    {ηL ηR : G → A ≃⋆ₐ[ℂ] A} {W : G → unitary (H →L[ℂ] H)}
    (hD : IsConeData hι π L R β ηL ηR W) (he : ∀ a, e.conjStarAlgEquiv (π a) = ρ a) :
    IsConeData hι ρ L R β ηL ηR (StarAlgHom.carryUnitary e ∘ W) :=
  ⟨hD.left_mem, hD.right_mem, hD.preserving, fun g => (hD.implements g).map he⟩

end Quantum.Lattice
