import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# The orientation-preserving elements of a group of isometries

The elements of a group of isometries of hyperbolic space that are Poincaré extensions form a
subgroup of index at most two. For a uniformizing group it uniformizes its quotient, and it has
finite covolume when the group has.

## Main results

* `Canon.UpperHalfSpace3.mul_mem_range_of_notMem`: two reversals compose to an extension.
* `Canon.IsUniformizingGroup.of_le`: subgroups uniformize their quotients.
* `Canon.IsUniformizingGroup.measure_inf_range_eq_two_mul`: a reversal doubles the covolume.
* `Canon.IsUniformizingGroup.measure_inf_range_ne_top`
-/

noncomputable section

open MeasureTheory Set
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- An isometry that is not a Poincaré extension is one after the conjugation. -/
theorem exists_eq_mul_conjugation {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (he : e ∉ toIsometryEquiv.range) : ∃ A : SL(2, ℂ), e = toIsometryEquiv A * conjugation := by
  obtain ⟨A, hA | hA⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
  · exact absurd ⟨A, IsometryEquiv.ext fun p => (hA p).symm⟩ he
  · exact ⟨A, IsometryEquiv.ext hA⟩

/-- Two isometries that are no Poincaré extensions compose to one. -/
theorem mul_mem_range_of_notMem {e f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (he : e ∉ toIsometryEquiv.range) (hf : f ∉ toIsometryEquiv.range) :
    e * f ∈ toIsometryEquiv.range := by
  obtain ⟨A, rfl⟩ := exists_eq_mul_conjugation he
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjugation hf
  refine ⟨A * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) B, IsometryEquiv.ext fun p => ?_⟩
  simp only [IsometryEquiv.mul_apply, toIsometryEquiv_apply, mul_smul, conjugation_smul]
  congr 2
  ext1 <;> simp [conjugation]

end UpperHalfSpace3

namespace IsUniformizingGroup

variable {X : Type*} [TopologicalSpace X] {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A subgroup of a uniformizing group uniformizes its quotient. -/
theorem of_le (h : IsUniformizingGroup Γ X) (hle : Γ' ≤ Γ) :
    IsUniformizingGroup Γ' (MulAction.orbitRel.Quotient Γ' UpperHalfSpace3) where
  properlyDiscontinuous := Subgroup.properlyDiscontinuousSMul_of_le h.properlyDiscontinuous hle
  eq_one_of_smul_eq γ p hp :=
    Subtype.ext (Subtype.ext_iff.1 (h.eq_one_of_smul_eq ⟨γ.1, hle γ.2⟩ p hp) :)
  nonempty_homeomorph := ⟨Homeomorph.refl _⟩

/-- A reversing element doubles the covolume of the orientation-preserving elements. -/
theorem measure_inf_range_eq_two_mul (h : IsUniformizingGroup Γ X)
    {r : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hr : r ∈ Γ) (hr' : r ∉ toIsometryEquiv.range)
    {s t : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (ht : IsFundamentalDomain (Γ ⊓ toIsometryEquiv.range : Subgroup _) t hyperbolicMeasure) :
    hyperbolicMeasure t = 2 * hyperbolicMeasure s := by
  obtain ⟨u, hu, huu⟩ := h.exists_measurableSet_existsUnique
  have := h.countable
  rw [h.measure_eq hs (.mk' hu.nullMeasurableSet huu)]
  have hu' : MeasurableSet (⇑r⁻¹ ⁻¹' u) := r⁻¹.continuous.measurable hu
  have huniq : ∀ x, ∀ γ ∈ Γ, ∀ δ ∈ Γ, γ x ∈ u → δ x ∈ u → γ = δ := fun x γ hγ δ hδ h1 h2 =>
    Subtype.ext_iff.1 ((huu x).unique (y₁ := ⟨γ, hγ⟩) (y₂ := ⟨δ, hδ⟩) h1 h2)
  have hd : Disjoint u (⇑r⁻¹ ⁻¹' u) := disjoint_left.2 fun y hy hy' => hr' <| by
    rw [inv_eq_one.1 (huniq y _ (inv_mem hr) _ (one_mem Γ) hy' hy)]
    exact one_mem _
  have hex : ∀ x, ∃! δ : (Γ ⊓ toIsometryEquiv.range : Subgroup _),
      δ • x ∈ u ∪ ⇑r⁻¹ ⁻¹' u := fun x => by
    obtain ⟨⟨γ, hγ⟩, hx, -⟩ := huu x
    have hstep : ∀ δ : (Γ ⊓ toIsometryEquiv.range : Subgroup _), δ • x ∈ u ∪ ⇑r⁻¹ ⁻¹' u →
        δ.1 = γ ∨ δ.1 = r * γ := fun δ hδ => by
      rcases hδ with hδ | hδ
      · exact .inl (huniq x _ δ.2.1 _ hγ hδ hx)
      · exact .inr (inv_mul_eq_iff_eq_mul.1 (huniq x _ (mul_mem (inv_mem hr) δ.2.1) _ hγ hδ hx))
    by_cases hγ' : γ ∈ toIsometryEquiv.range
    · refine ⟨⟨γ, hγ, hγ'⟩, .inl hx, fun δ hδ => Subtype.ext ((hstep δ hδ).resolve_right ?_)⟩
      intro h1
      refine hr' ?_
      rw [← mul_inv_cancel_right r γ, ← h1]
      exact mul_mem δ.2.2 (inv_mem hγ')
    · refine ⟨⟨r * γ, mul_mem hr hγ, mul_mem_range_of_notMem hr' hγ'⟩, .inr ?_,
        fun δ hδ => Subtype.ext ((hstep δ hδ).resolve_left fun h1 => hγ' (h1 ▸ δ.2.2))⟩
      show r⁻¹ ((r * γ) x) ∈ u
      rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
      exact hx
  rw [(h.of_le inf_le_left).measure_eq ht (.mk' (hu.union hu').nullMeasurableSet hex),
    measure_union hd hu', (measurePreserving_isometryEquiv r⁻¹).measure_preimage
      hu.nullMeasurableSet, two_mul]

/-- The orientation-preserving elements of a group of finite covolume have finite covolume. -/
theorem measure_inf_range_ne_top (h : IsUniformizingGroup Γ X) {s t : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    (ht : IsFundamentalDomain (Γ ⊓ toIsometryEquiv.range : Subgroup _) t hyperbolicMeasure) :
    hyperbolicMeasure t ≠ ⊤ := by
  by_cases hΓ : Γ ≤ toIsometryEquiv.range
  · rw [inf_eq_left.2 hΓ] at ht
    rwa [h.measure_eq ht hs]
  · obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1 hΓ
    rw [h.measure_inf_range_eq_two_mul hr hr' hs ht]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hsf

end IsUniformizingGroup

end Canon

end
