/-
The product part of the folded cylinder times a circle.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.BandFold
import Canon.Lemmas.Topology.ClosedQuotient

/-!
# Folding away from the branch values

Over a compact part of the disc of radius `2` missing the branch values `0` and `3/4` of `fold`,
the quotient of `S¹ × (ℝ × S¹)` by the involution `(σ, x) ↦ (-σ, flip x)` is a product with the
circle, the odd unit vector `angle` correcting the first coordinate.

## Main results

* `Manifold3.BandFold.exists_product_chart`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.BandFold

/-- **The product over the regular values.**  If `Θ` identifies exactly the points exchanged by
the involution, then over a compact set of regular values its image is that set times the circle,
compatibly with `fold`. -/
theorem exists_product_chart {M : Type*} [TopologicalSpace M] [T2Space M] {Z : Set ℂ}
    (hZ : IsCompact Z) (hZ2 : ∀ z ∈ Z, ‖z‖ ≤ 2) (hZ0 : (0 : ℂ) ∉ Z)
    (hZ1 : ((3 / 4 : ℝ) : ℂ) ∉ Z) {Θ : Circle × (ℝ × Circle) → M} (hΘc : Continuous Θ)
    (hΘ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 →
      (Θ x = Θ y ↔ y = x ∨ y = (-x.1, flip x.2))) :
    ∃ j : Z × Circle → M, IsClosedEmbedding j ∧
      (∀ y : Z × Circle,
        ∃ x : Circle × (ℝ × Circle), fold x.2 = (y.1 : ℂ) ∧ j y = Θ x) ∧
      ∀ (b : Z) (x : Circle × (ℝ × Circle)), fold x.2 = (b : ℂ) → ∃ τ, Θ x = j (b, τ) := by
  let X : Set (Circle × (ℝ × Circle)) := {x | fold x.2 ∈ Z}
  have hX : IsCompact X := by
    obtain ⟨H, hH⟩ := (isCompact_univ.image continuous_height).bddAbove
    refine (isCompact_univ.prod ((isCompact_Icc (a := -H) (b := H)).prod
      isCompact_univ)).of_isClosed_subset
      (hZ.isClosed.preimage (continuous_fold.comp continuous_snd))
      fun x (hx : fold x.2 ∈ Z) => ⟨trivial, ?_, trivial⟩
    exact abs_le.1 (((norm_fold_le_two_iff _).1 (hZ2 _ hx)).trans
      (hH (mem_image_of_mem _ (mem_univ _))))
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hX2 : ∀ x : X, ‖fold x.1.2‖ ≤ 2 := fun x => hZ2 _ x.2
  have hX0 : ∀ x : X, fold x.1.2 ≠ 0 ∧ fold x.1.2 ≠ ((3 / 4 : ℝ) : ℂ) := fun x =>
    ⟨fun h => hZ0 (h ▸ x.2), fun h => hZ1 (h ▸ x.2)⟩
  let F : X → Z × Circle := fun x =>
    (⟨fold x.1.2, x.2⟩, x.1.1 * (angle x.1.2)⁻¹)
  have hFc : Continuous F :=
    ((continuous_fold.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_fst.comp continuous_subtype_val).mul (continuousOn_angle.comp_continuous
        (continuous_snd.comp continuous_subtype_val) hX0).inv)
  have hFs : Surjective F := by
    rintro ⟨⟨z, hz⟩, τ⟩
    obtain ⟨y, rfl⟩ := fold_surjective z
    exact ⟨⟨(τ * angle y, y), hz⟩, Prod.ext rfl (mul_inv_cancel_right _ _)⟩
  have hFker : ∀ x y : X, F x = F y ↔ Θ x.1 = Θ y.1 := by
    rintro x y
    rw [hΘ _ _ (hX2 x) (hX2 y)]
    have hang : angle (flip x.1.2) = -angle x.1.2 :=
      Circle.ext (coe_angle_flip (hX0 x).1 (hX0 x).2)
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq, fold_eq_fold_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · rw [h] at h'
        exact Or.inl (Prod.ext (mul_right_cancel h').symm h)
      · rw [h, hang] at h'
        refine Or.inr (Prod.ext ?_ h)
        refine Circle.ext ?_
        have h'' := congrArg Subtype.val h'
        simp only [Circle.coe_mul, Circle.coe_inv] at h''
        have hne : ((-angle x.1.2 : Circle) : ℂ) = -(angle x.1.2 : ℂ) := rfl
        rw [hne, inv_neg, mul_neg] at h''
        have := mul_right_cancel₀ (inv_ne_zero (Circle.coe_ne_zero (angle x.1.2)))
          (h''.trans (neg_mul _ _).symm)
        show (y.1.1 : ℂ) = -(x.1.1 : ℂ)
        rw [this, neg_neg]
    · rintro (h | h)
      · simp [h]
      · refine ⟨Or.inr (by rw [h]), ?_⟩
        rw [h, hang]
        refine Circle.ext ?_
        simp [inv_neg]
  have hΘX : Continuous fun x : X => Θ x.1 := hΘc.comp continuous_subtype_val
  obtain ⟨j, hj, hjF⟩ := exists_isClosedEmbedding_of_isQuotientMap
    (hFc.isClosedMap.isQuotientMap hFc hFs) hΘX hΘX.isClosedMap hFker
  have hjr : ∀ y : Z × Circle,
      ∃ x : Circle × (ℝ × Circle), fold x.2 = (y.1 : ℂ) ∧ j y = Θ x := fun y => by
    obtain ⟨x, rfl⟩ := hFs y
    exact ⟨x.1, rfl, hjF x⟩
  have hjm : ∀ (b : Z) (x : Circle × (ℝ × Circle)), fold x.2 = (b : ℂ) →
      ∃ τ, Θ x = j (b, τ) := fun b x hx => by
    have hxX : x ∈ X := show fold x.2 ∈ _ from hx ▸ b.2
    refine ⟨(F ⟨x, hxX⟩).2, (hjF ⟨x, hxX⟩).symm.trans (congrArg j ?_)⟩
    exact Prod.ext (Subtype.ext hx) rfl
  exact ⟨j, hj, hjr, hjm⟩

end Manifold3.BandFold

end
