/-
The indices of a pure symmetric split state on complementary sets of sites.
-/
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.SplitEquivalence

/-!
# Complementary indices

In the GNS representation of a pure invariant split state the implementers of the two regions
multiply to the canonical unitaries up to phases, so the two classes are opposite.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.IsSymmetryIndex.eq_neg_of_compl`.
-/

open groupCohomology

universe u v

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type v} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {G : Type} [Group G] {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}

/-- The implementers of a symmetry index lift to unitaries of the algebra that the region generates
in a GNS representation of the whole state, with the same class. -/
theorem IsSymmetryIndex.exists_lift (hω : CStarAlgebra.IsPureState ω) (hs : hι.IsSplit Γ ω)
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ : hι.IsSymmetryIndex Γ β ω κ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} (hπ : π.IsGNSTriple ω Ω) :
    ∃ u : G → unitary (H →L[ℂ] H),
      (∀ g, (u g : H →L[ℂ] H) ∈
        (π.comp (hι.regionAlgebra Γ).subtype).generatedVonNeumannAlgebra) ∧
      (∀ g, ∀ a ∈ hι.regionAlgebra Γ,
        (u g : H →L[ℂ] H) * π a * star (u g : H →L[ℂ] H) = π (β g a)) ∧
      Representation.HasProjectiveClass u κ := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  obtain ⟨L, _, _, _, σ, Θ, K, _, _, _, ρ, w, hσ, hρ, hρσ, hw, hwκ⟩ := hκ
  obtain ⟨c, hc, hcκ⟩ := Representation.hasProjectiveClass_iff.1 hwκ
  let M := (π.comp (hι.regionAlgebra Γ).subtype).generatedVonNeumannAlgebra.toStarSubalgebra
  obtain ⟨e, he⟩ := hρ.exists_equiv_generated
    (hρσ.trans (IsSplit.isQuasiEquivalent_restrict hs hω hπ hσ).symm)
  have hu : ∀ g, ((e.symm (w g : K →L[ℂ] K) : M) : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := fun g =>
    Unitary.map_mem M.subtype (Unitary.map_mem e.symm (w g).2)
  refine ⟨fun g => ⟨_, hu g⟩, fun g => (e.symm _).2, fun g a ha => ?_,
    Representation.hasProjectiveClass_iff.2 ⟨c, fun g h => ?_, hcκ⟩⟩
  · have hb : β g a ∈ hι.regionAlgebra Γ := (hβ g).subset ⟨a, ha, rfl⟩
    have h1 : e.symm (w g : K →L[ℂ] K) *
        (⟨_, StarAlgHom.apply_mem_generatedVonNeumannAlgebra
          (π.comp (hι.regionAlgebra Γ).subtype) ⟨a, ha⟩⟩ : M) *
          star (e.symm (w g : K →L[ℂ] K)) =
        ⟨_, StarAlgHom.apply_mem_generatedVonNeumannAlgebra
          (π.comp (hι.regionAlgebra Γ).subtype) ⟨β g a, hb⟩⟩ := by
      apply EquivLike.injective e
      rw [map_mul, map_mul, map_star, StarAlgEquiv.apply_symm_apply, he, he]
      exact (hw g ⟨a, ha⟩ ⟨β g a, hb⟩ rfl).symm
    exact congrArg Subtype.val h1
  · show ((e.symm (w g : K →L[ℂ] K) : M) : H →L[ℂ] H) * (e.symm (w h : K →L[ℂ] K) : M) = _
    rw [← MulMemClass.coe_mul, ← map_mul, hc g h, map_smul]
    rfl

/-- The index of a pure invariant split state on the complement of a region is opposite to the
index on the region. -/
theorem IsSymmetryIndex.eq_neg_of_compl (hω : CStarAlgebra.IsPureState ω)
    (hinv : ∀ g a, ω (β g a) = ω a) (hs : hι.IsSplit Γ ω)
    (hgrp : ∀ g h a, β g (β h a) = β (g * h) a)
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hβ' : ∀ g, β g '' (hι.regionAlgebra Γᶜ : Set A) = hι.regionAlgebra Γᶜ)
    {κ κ' : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ : hι.IsSymmetryIndex Γ β ω κ)
    (hκ' : hι.IsSymmetryIndex Γᶜ β ω κ') : κ' = -κ := by
  obtain ⟨H, _, _, _, π, Ω, hπ⟩ := IsSplit.exists_isGNSTriple_of_isState hω.1
  have hirr := hω.isIrreducibleRep hπ
  have := hirr.1
  choose T hT hTu using fun g => hπ.existsUnique_implementer (β g) (hinv g)
  obtain ⟨u, hum, huπ, huκ⟩ := hκ.exists_lift hω hs hβ hπ
  obtain ⟨u', hum', huπ', huκ'⟩ := hκ'.exists_lift hω hs.compl hβ' hπ
  obtain ⟨c, hc, rfl⟩ := Representation.hasProjectiveClass_iff.1 huκ
  obtain ⟨c', hc', rfl⟩ := Representation.hasProjectiveClass_iff.1 huκ'
  -- the canonical unitaries multiply
  have hTmul : ∀ g h, (T g : H →L[ℂ] H) * T h = T (g * h) := fun g h => by
    have := hTu (g * h) (T g * T h) fun a => by
      rw [Submonoid.coe_mul, mul_apply_eq_comp, hT, hT, hgrp]
    rw [← Submonoid.coe_mul, this]
  have hT0 : Representation.HasProjectiveClass T
      (0 : H2 (Rep.trivial ℤ G (Additive Circle))) :=
    Representation.hasProjectiveClass_iff.2 ⟨0, fun g h => by
      rw [hTmul]
      exact (one_smul ℂ _).symm.trans (congrArg (· • (T (g * h) : H →L[ℂ] H)) Circle.coe_one.symm),
      map_zero _⟩
  -- the implementers of the two sides commute
  have hu'b : ∀ g, ∀ a ∈ hι.regionAlgebra Γ, Commute (u' g : H →L[ℂ] H) (π a) := fun g a ha =>
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra (hum' g) fun b =>
      (hι.commute_of_mem_regionAlgebra disjoint_compl_left b.2 ha).map π
  have hub : ∀ g, ∀ b ∈ hι.regionAlgebra Γᶜ, Commute (u g : H →L[ℂ] H) (π b) := fun g b hb =>
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra (hum g) fun a =>
      (hι.commute_of_mem_regionAlgebra disjoint_compl_right a.2 hb).map π
  have hcomm : ∀ g h, Commute (u g : H →L[ℂ] H) (u' h) := fun g h =>
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra (hum g) fun a => (hu'b h a a.2).symm
  set W : G → unitary (H →L[ℂ] H) := fun g => u g * u' g with hW
  have hWclass : Representation.HasProjectiveClass W
      (H2π (Rep.trivial ℤ G (Additive Circle)) c + H2π _ c') := by
    refine Representation.hasProjectiveClass_iff.2 ⟨c + c', fun g h => ?_, map_add _ c c'⟩
    simp only [hW, Submonoid.coe_mul]
    rw [mul_assoc, ← mul_assoc (u' g : H →L[ℂ] H), (hcomm h g).symm.eq, mul_assoc, ← mul_assoc,
      hc, hc', smul_mul_smul_comm, ← Circle.coe_mul]
    rfl
  have hphase : ∀ g, ∃ z : Circle, (W g : H →L[ℂ] H) = (z : ℂ) • (T g : H →L[ℂ] H) := fun g => by
    refine hirr.exists_circle_smul fun x => ?_
    rw [hπ.conj_apply (hT g)]
    have hgen : ∀ x, π (β g x) = (W g : H →L[ℂ] H) * π x * star (W g : H →L[ℂ] H) := fun x => by
      let f : A →⋆ₐ[ℂ] H →L[ℂ] H :=
        (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (W g)).toStarAlgHom.comp π
      have hf : ∀ y, f y = (W g : H →L[ℂ] H) * π y * star (W g : H →L[ℂ] H) := fun y =>
        Unitary.conjStarAlgAut_apply (S := ℂ) (W g) (π y)
      have hR : ∀ a ∈ hι.regionAlgebra Γ, π (β g a) = f a := fun a ha => by
        rw [hf, ← huπ g a ha, hW]
        simp only [Submonoid.coe_mul, star_mul]
        rw [mul_assoc (u g : H →L[ℂ] H) (u' g : H →L[ℂ] H), (hu'b g a ha).eq]
        simp only [mul_assoc]
        rw [← mul_assoc (u' g : H →L[ℂ] H) (star (u' g : H →L[ℂ] H)),
          Unitary.mul_star_self_of_mem (u' g).2, one_mul]
      have hL : ∀ b ∈ hι.regionAlgebra Γᶜ, π (β g b) = f b := fun b hb => by
        rw [hf, ← huπ' g b hb, hW]
        simp only [Submonoid.coe_mul, star_mul]
        have h1 : Commute (u g : H →L[ℂ] H)
            ((u' g : H →L[ℂ] H) * π b * star (u' g : H →L[ℂ] H)) := by
          rw [huπ' g b hb]
          exact hub g _ ((hβ' g).subset ⟨b, hb, rfl⟩)
        rw [show (u g : H →L[ℂ] H) * (u' g : H →L[ℂ] H) * π b *
            (star (u' g : H →L[ℂ] H) * star (u g : H →L[ℂ] H)) =
          (u g : H →L[ℂ] H) * ((u' g : H →L[ℂ] H) * π b * star (u' g : H →L[ℂ] H)) *
            star (u g : H →L[ℂ] H) by simp only [mul_assoc],
          h1.eq, mul_assoc _ (u g : H →L[ℂ] H), Unitary.mul_star_self_of_mem (u g).2, mul_one]
      let S : Submodule ℂ A := LinearMap.eqLocus
        ((π.comp (β g).toStarAlgHom).toAlgHom.toLinearMap) f.toAlgHom.toLinearMap
      have hcont : ∀ h : A →⋆ₐ[ℂ] H →L[ℂ] H, Continuous h := fun h =>
        AddMonoidHomClass.continuous_of_bound h 1 fun a => by
          simpa using NonUnitalStarAlgHom.norm_apply_le h a
      rw [← hf]
      refine hι.mem_of_forall_mul_mem (Γ := Γ) (S := S)
        (isClosed_eq (hcont _) (hcont _)) (fun a ha b hb => ?_) x
      show π (β g (a * b)) = f (a * b)
      rw [map_mul, map_mul, map_mul, hR a ha, hL b hb]
    exact hgen x
  exact eq_neg_of_add_eq_zero_right (hT0.eq_of_smul hWclass hphase).symm

end Quantum.Lattice.IsQuasiLocalAlgebra
