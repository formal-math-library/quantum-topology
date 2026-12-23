/-
Unfolding integrals over hyperbolic space along a discrete group.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unfolding along a discrete group of isometries

For a group of isometries of hyperbolic space that moves every ball off itself by all but
finitely many elements, and a measurable set meeting each orbit once, integrals over the space
unfold to integrals over the set.  An invariant function has integral over a compact set at most a
multiple of its integral over the set, and the double integral of a function that is invariant
under the diagonal action may exchange its two variables.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsUnfolding.exists_setLIntegral_le`
* `SpineCalculus.InfinitesimalRigidity.IsUnfolding.integral_swap`
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic

/-- Only finitely many elements of the group move a ball to meet itself, and the measurable set
`F` meets every orbit exactly once. -/
structure IsUnfolding (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (F : Set UpperHalfSpace) :
    Prop where
  /-- Only finitely many elements move a ball to meet itself. -/
  properlyDiscontinuous : ∀ (o : UpperHalfSpace) (r : ℝ),
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall o r ∩ closedBall o r).Nonempty}.Finite
  /-- The set is measurable. -/
  measurableSet : MeasurableSet F
  /-- The set meets every orbit exactly once. -/
  existsUnique : ∀ p, ∃! γ : Γ, γ • p ∈ F

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}

namespace IsUnfolding

variable (h : IsUnfolding Γ F)
include h

/-- Finitely many elements move a point of one compact set into another. -/
theorem finite_of_isCompact {K : Set UpperHalfSpace} (hK : IsCompact K) :
    {γ : Γ | ∃ p ∈ K, γ • p ∈ K}.Finite := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (UpperHalfSpace.mk 0 1 one_pos)
  refine ((h.properlyDiscontinuous (UpperHalfSpace.mk 0 1 one_pos) r).preimage
    (Subtype.val_injective (p := fun g => g ∈ Γ)).injOn).subset ?_
  rintro γ ⟨p, hp, hγp⟩
  exact ⟨γ.2, γ • p, ⟨p, hr hp, rfl⟩, hr hγp⟩

/-- The group is countable. -/
theorem countable : Countable Γ := by
  have hcov : (Set.univ : Set Γ) ⊆ ⋃ n : ℕ,
      {γ : Γ | ∃ p ∈ closedBall (UpperHalfSpace.mk 0 1 one_pos) n,
        γ • p ∈ closedBall (UpperHalfSpace.mk 0 1 one_pos) n} := by
    intro γ _
    obtain ⟨n, hn⟩ := exists_nat_ge (dist (γ • UpperHalfSpace.mk 0 1 one_pos)
      (UpperHalfSpace.mk 0 1 one_pos))
    exact mem_iUnion.2 ⟨n, UpperHalfSpace.mk 0 1 one_pos,
      mem_closedBall_self (Nat.cast_nonneg _), hn⟩
  exact countable_univ_iff.1 ((countable_iUnion fun n : ℕ =>
    (h.finite_of_isCompact (isCompact_closedBall _ _)).countable).mono hcov)

/-- The set is a fundamental domain. -/
theorem isFundamentalDomain : IsFundamentalDomain Γ F volume :=
  .mk' h.measurableSet.nullMeasurableSet h.existsUnique

omit h in
/-- The elements of the group preserve the volume. -/
theorem measurePreserving_smul (γ : Γ) :
    MeasurePreserving (fun p : UpperHalfSpace => γ • p) volume volume :=
  UpperHalfSpace.measurePreserving_isometryEquiv γ.1

omit h in
/-- The elements of the group are measurable embeddings. -/
theorem measurableEmbedding_smul (γ : Γ) :
    MeasurableEmbedding (fun p : UpperHalfSpace => γ • p) :=
  γ.1.toHomeomorph.measurableEmbedding

/-- An integral over the space is the sum of the integrals of the translates over the set. -/
theorem lintegral_eq_tsum (f : UpperHalfSpace → ℝ≥0∞) :
    ∫⁻ p, f p = ∑' γ : Γ, ∫⁻ p in F, f (γ • p) := by
  have := h.countable
  have : SMulInvariantMeasure Γ UpperHalfSpace volume :=
    ⟨fun γ _ hs => (measurePreserving_smul γ).measure_preimage hs.nullMeasurableSet⟩
  have : MeasurableConstSMul Γ UpperHalfSpace := ⟨fun γ => (measurableEmbedding_smul γ).measurable⟩
  exact h.isFundamentalDomain.lintegral_eq_tsum'' f

/-- An invariant function has integral over a compact set at most a multiple of that over the
fundamental set, the multiple depending only on the compact set. -/
theorem exists_setLIntegral_le {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ f : UpperHalfSpace → ℝ≥0∞, Measurable f → (∀ (γ : Γ) p, f (γ • p) = f p) →
      ∫⁻ p in K, f p ≤ N * ∫⁻ p in F, f p := by
  classical
  have := h.countable
  set N := (h.finite_of_isCompact hK).toFinset.card
  refine ⟨N, fun f hf hinv => ?_⟩
  rw [← lintegral_indicator hK.measurableSet, h.lintegral_eq_tsum, ← lintegral_tsum fun γ => by
    exact ((hf.indicator hK.measurableSet).comp
      (measurableEmbedding_smul γ).measurable).aemeasurable,
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun p => ?_
  rw [show (fun γ : Γ => K.indicator f (γ • p)) = fun γ => K.indicator 1 (γ • p) * f p from
    funext fun γ => by by_cases hm : γ • p ∈ K <;> simp [hm, hinv], ENNReal.tsum_mul_right]
  refine mul_le_mul' ?_ le_rfl
  by_cases hp : ∃ γ₀ : Γ, γ₀ • p ∈ K
  · obtain ⟨γ₀, hγ₀⟩ := hp
    rw [← (Equiv.mulRight γ₀).tsum_eq]
    rw [tsum_eq_sum (s := (h.finite_of_isCompact hK).toFinset) fun γ hγ => ?_]
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun γ _ => ?_).trans (by simp [N])
      exact indicator_le_self' (fun _ _ => zero_le) _
    · refine indicator_of_notMem (fun hm => hγ ?_) _
      rw [Set.Finite.mem_toFinset]
      exact ⟨γ₀ • p, hγ₀, by rwa [← mul_smul]⟩
  · simp only [not_exists] at hp
    simp [hp]

/-- The double integral over the set and the space of a function that is invariant under the
diagonal action does not depend on which variable runs over the set. -/
theorem lintegral_swap {G : UpperHalfSpace → UpperHalfSpace → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (hinv : ∀ (γ : Γ) p q, G (γ • p) (γ • q) = G p q) :
    ∫⁻ p in F, ∫⁻ q, G p q = ∫⁻ q in F, ∫⁻ p, G p q := by
  have := h.countable
  calc ∫⁻ p in F, ∫⁻ q, G p q = ∫⁻ p in F, ∑' γ : Γ, ∫⁻ q in F, G p (γ • q) :=
        lintegral_congr fun p => h.lintegral_eq_tsum _
    _ = ∑' γ : Γ, ∫⁻ p in F, ∫⁻ q in F, G p (γ • q) := lintegral_tsum fun γ => by
        exact ((hG.comp (measurable_fst.prodMk
          ((measurableEmbedding_smul γ).measurable.comp measurable_snd))).lintegral_prod_right'
            ).aemeasurable
    _ = ∑' γ : Γ, ∫⁻ q in F, ∫⁻ p in F, G (γ⁻¹ • p) q := by
        refine tsum_congr fun γ => (lintegral_lintegral_swap ?_).trans ?_
        · exact (hG.comp (measurable_fst.prodMk
            ((measurableEmbedding_smul γ).measurable.comp measurable_snd))).aemeasurable
        · refine lintegral_congr fun q => lintegral_congr fun p => ?_
          rw [← hinv γ⁻¹ p (γ • q), inv_smul_smul]
    _ = ∑' γ : Γ, ∫⁻ q in F, ∫⁻ p in F, G (γ • p) q :=
        (Equiv.inv Γ).tsum_eq (fun γ : Γ => ∫⁻ q in F, ∫⁻ p in F, G (γ • p) q)
    _ = ∫⁻ q in F, ∑' γ : Γ, ∫⁻ p in F, G (γ • p) q :=
        (lintegral_tsum fun γ => by
          exact ((hG.comp (((measurableEmbedding_smul γ).measurable.comp measurable_snd).prodMk
            measurable_fst)).lintegral_prod_right').aemeasurable).symm
    _ = ∫⁻ q in F, ∫⁻ p, G p q :=
        lintegral_congr fun q => (h.lintegral_eq_tsum fun p => G p q).symm

/-- The same for a real function with finite double integral. -/
theorem integral_swap {G : UpperHalfSpace → UpperHalfSpace → ℝ}
    (hG : Measurable (Function.uncurry G)) (hinv : ∀ (γ : Γ) p q, G (γ • p) (γ • q) = G p q)
    (hfin : ∫⁻ p in F, ∫⁻ q, ‖G p q‖ₑ ≠ ⊤) :
    ∫ p in F, ∫ q, G p q = ∫ q in F, ∫ p, G p q := by
  have key : ∀ H : UpperHalfSpace → UpperHalfSpace → ℝ, Measurable (Function.uncurry H) →
      ∫⁻ p in F, ∫⁻ q, ‖H p q‖ₑ ≠ ⊤ →
      Integrable (Function.uncurry H) ((volume.restrict F).prod volume) ∧
        ∫ p in F, ∫ q, H p q =
          (∫⁻ p in F, ∫⁻ q, ENNReal.ofReal (H p q)).toReal -
            (∫⁻ p in F, ∫⁻ q, ENNReal.ofReal (-H p q)).toReal := by
    intro H hH hHfin
    have hi : Integrable (Function.uncurry H) ((volume.restrict F).prod volume) :=
      ⟨hH.aestronglyMeasurable, lt_top_iff_ne_top.2 (by
        rw [lintegral_prod _ hH.enorm.aemeasurable]; exact hHfin)⟩
    refine ⟨hi, ?_⟩
    show ∫ p in F, ∫ q, Function.uncurry H (p, q) = _
    rw [← integral_prod _ hi, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      lintegral_prod _ hH.ennreal_ofReal.aemeasurable,
      lintegral_prod (fun a => ENNReal.ofReal (-Function.uncurry H a))
        hH.neg.ennreal_ofReal.aemeasurable]
    rfl
  have hG' : Measurable (Function.uncurry fun p q => G q p) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  have hfin' : ∫⁻ p in F, ∫⁻ q, ‖G q p‖ₑ ≠ ⊤ := by
    rw [← h.lintegral_swap (G := fun p q => ‖G p q‖ₑ) hG.enorm
      (fun γ p q => by rw [hinv])]
    exact hfin
  rw [(key G hG hfin).2, (key _ hG' hfin').2,
    h.lintegral_swap (G := fun p q => ENNReal.ofReal (G p q)) hG.ennreal_ofReal
      (fun γ p q => by rw [hinv]),
    h.lintegral_swap (G := fun p q => ENNReal.ofReal (-G p q)) hG.neg.ennreal_ofReal
      (fun γ p q => by rw [hinv])]

end IsUnfolding

end SpineCalculus.InfinitesimalRigidity

end
