/-
Two walls in a manifold that is glued from three bordisms.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.SeamOfGluing
import Canon.Lemmas.Supplements.FilledBordism.CornerHeight

/-!
# Walls

Three bordisms glued in a row meet in two walls.  The signed distances to the walls tell the pieces
apart.

## Main results

* `Supplements.range_eq_of_seamFunction`: the distance to a seam tells the two pieces apart.
* `Supplements.exists_wall`: the distance to the seam of two bordisms.
* `Supplements.exists_isSidePair`: the distances to the two walls of three bordisms.
-/

open Set BordismB BordismPresentation.Signature
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- A function that is a function of the first coordinate in a two-sided collar has no critical
points where the derivative of this function does not vanish. -/
theorem exists_mfderiv_ne_zero_of_collar {E E' H H' K N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N]
    {κ : ℝ × K → N} (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) {g : N → ℝ}
    (hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g) {s : ℝ → ℝ} (hs : ∀ p, g (κ p) = s p.1) {p : ℝ × K} {c : ℝ}
    (hc : HasDerivAt s c p.1) (h0 : c ≠ 0) :
    ∃ v : TangentSpace J (κ p), mfderiv J 𝓘(ℝ, ℝ) g (κ p) v ≠ (0 : ℝ) := by
  have h1 := hc.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p)
  have h2 : g ∘ κ = s ∘ Prod.fst := funext hs
  refine ⟨mfderiv (𝓘(ℝ, ℝ).prod I) J κ p ((1 : ℝ), (0 : E)), (mfderiv_comp_collar
    (D := (ContinuousLinearMap.toSpanSingleton ℝ c).comp (ContinuousLinearMap.fst ℝ ℝ E)) hd hg
      (h2 ▸ h1) (1, 0)).trans_ne ?_⟩
  exact (one_mul c).trans_ne h0

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold J ∞ Y] {U : Type} [TopologicalSpace U]
  [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U] {V : Type} [TopologicalSpace V]
  [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V] {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {cU : EuclideanHalfSpace 1 × Y → U}
  {cV : EuclideanHalfSpace 1 × Y → V} {oU : Manifold.Orientation I U}
  {oV : Manifold.Orientation I V} {oX : Manifold.Orientation I X} {u : U → X} {v : V → X}

/-- Away from the two-sided collar the signed distance to a seam is `-1` or `1`. -/
theorem mem_range_or_of_seamFunction (h : IsSeamGluing I J cU cV oU oV oX u v) {f : X → ℝ}
    (hU : ∀ a ∉ range cU, f (u a) = -1) (hV : ∀ b ∉ range cV, f (v b) = 1) (x : X) :
    x ∈ range (seamBicollar cU cV u v) ∨ |f x| = 1 := by
  rcases h.2.2.1.1.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a ∈ range cU
    · obtain ⟨q, rfl⟩ := ha
      exact .inl ⟨_, seamBicollar_neg_coord _ _ _ _ q⟩
    · exact .inr (by rw [hU a ha, abs_neg, abs_one])
  · by_cases hb : b ∈ range cV
    · obtain ⟨q, rfl⟩ := hb
      exact .inl ⟨_, h.seamBicollar_coord q⟩
    · exact .inr (by rw [hV b hb, abs_one])

/-- The signed distance to a seam is negative on the first piece and positive on the second. -/
theorem range_eq_of_seamFunction (h : IsSeamGluing I J cU cV oU oV oX u v) {f : X → ℝ}
    (hf : ∀ p, f (seamBicollar cU cV u v p) = clampStep p.1) (hU : ∀ a ∉ range cU, f (u a) = -1)
    (hV : ∀ b ∉ range cV, f (v b) = 1) : range u = {x | f x ≤ 0} ∧ range v = {x | 0 ≤ f x} := by
  have hu : ∀ a, f (u a) ≤ 0 ∧ (0 ≤ f (u a) → u a ∈ range v) := fun a => by
    by_cases ha : a ∈ range cU
    · obtain ⟨q, rfl⟩ := ha
      have h1 := seamBicollar_neg_coord cU cV u v q
      have h2 := hf (-(halfLineCoord q.1), q.2)
      rw [h1, clampStep_neg] at h2
      have h3 := halfLineCoord_nonneg q.1
      refine ⟨h2.trans_le (neg_nonpos.2 (clampStep_nonneg_iff.2 h3)), fun h4 => ?_⟩
      have h5 : halfLineCoord q.1 = 0 := clampStep_eq_zero_iff.1
        ((neg_nonneg.1 (h4.trans_eq h2)).antisymm (clampStep_nonneg_iff.2 h3))
      rw [h5, neg_zero, ← h5] at h1
      exact ⟨cV q, (h.seamBicollar_coord q).symm.trans h1⟩
    · rw [hU a ha]
      constructor <;> intros <;> linarith
  have hv : ∀ b, 0 ≤ f (v b) ∧ (f (v b) ≤ 0 → v b ∈ range u) := fun b => by
    by_cases hb : b ∈ range cV
    · obtain ⟨q, rfl⟩ := hb
      have h1 := h.seamBicollar_coord q
      have h2 := hf (halfLineCoord q.1, q.2)
      rw [h1] at h2
      have h3 := halfLineCoord_nonneg q.1
      refine ⟨(clampStep_nonneg_iff.2 h3).trans_eq h2.symm, fun h4 => ?_⟩
      have h5 : halfLineCoord q.1 = 0 := clampStep_eq_zero_iff.1
        ((h2.symm.trans_le h4).antisymm (clampStep_nonneg_iff.2 h3))
      have h6 := seamBicollar_neg_coord cU cV u v q
      rw [h5, neg_zero, ← h5] at h6
      exact ⟨cU q, h6.symm.trans h1⟩
    · rw [hV b hb]
      constructor <;> intros <;> linarith
  constructor
  · refine Subset.antisymm (range_subset_iff.2 fun a => (hu a).1) fun x hx => ?_
    rcases h.2.2.1.1.ge (mem_univ x) with hx' | ⟨b, rfl⟩
    · exact hx'
    · exact (hv b).2 hx
  · refine Subset.antisymm (range_subset_iff.2 fun b => (hv b).1) fun x hx => ?_
    rcases h.2.2.1.1.ge (mem_univ x) with ⟨a, rfl⟩ | hx'
    · exact (hu a).2 hx
    · exact hx'

end Seam

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}

/-- **The distance to the wall between two bordisms**, up to `2`. -/
theorem exists_wall {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∃ w : X.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x, |w x| ≤ 2) ∧
      (∀ x, |w x| < 1 → ∃ v, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) w x v ≠ (0 : ℝ)) ∧
      range j₁ = {x | w x ≤ 0} ∧ range j₂ = {x | 0 ≤ w x} ∧
      (∀ a ∉ range W₁.outCollar, w (j₁ a) = -2) ∧ ∀ b ∉ range W₂.inCollar, w (j₂ b) = 2 := by
  have hs := h.isSeamGluing
  obtain ⟨f, hf, hfκ, hU, hV⟩ := exists_seamFunction hs W₁.isLocalDiffeomorph_outCollar
    W₁.injective_outCollar W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar
  have hd := isLocalDiffeomorph_seamBicollar hs W₁.isLocalDiffeomorph_outCollar
    W₁.injective_outCollar W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar
  obtain ⟨hl, hr⟩ := range_eq_of_seamFunction hs hfκ hU hV
  have hcases := mem_range_or_of_seamFunction hs hU hV
  have hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => 2 * f x :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hf
  refine ⟨fun x => 2 * f x, hw, fun x => ?_, fun x hx => ?_, ?_, ?_, fun a ha => ?_,
    fun b hb => ?_⟩
  · rw [abs_mul, abs_two]
    rcases hcases x with ⟨p, rfl⟩ | h1
    · rw [hfκ]
      linarith [abs_clampStep_le_one p.1]
    · rw [h1]
      norm_num
  · rw [abs_mul, abs_two] at hx
    rcases hcases x with ⟨p, rfl⟩ | h1
    · rw [hfκ] at hx
      have h1 := abs_lt.1 (abs_lt_of_abs_clampStep_lt (t := p.1) (by linarith))
      have h2 : HasDerivAt clampStep 1 p.1 := by
        refine (hasDerivAt_id p.1).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with t ht
        exact clampStep_of_abs_le (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      exact exists_mfderiv_ne_zero_of_collar hd hw (s := fun t => 2 * clampStep t)
        (fun p => congrArg (2 * ·) (hfκ p)) (h2.const_mul 2) (by norm_num)
    · rw [h1] at hx
      norm_num at hx
  · refine hl.trans (Set.ext fun x => ?_)
    show f x ≤ 0 ↔ 2 * f x ≤ 0
    constructor <;> intro <;> linarith
  · refine hr.trans (Set.ext fun x => ?_)
    show 0 ≤ f x ↔ 0 ≤ 2 * f x
    constructor <;> intro <;> linarith
  · exact (congrArg (2 * ·) (hU a ha)).trans (by norm_num)
  · exact (congrArg (2 * ·) (hV b hb)).trans (by norm_num)

/-- **Three bordisms glued in a row are told apart by the distances to two walls.** -/
theorem exists_isSidePair {W₁ : BordismB M N} {W₂ : BordismB N P} {W₃ : BordismB P Q}
    {X : BordismB M P} {Z : BordismB M Q} {i₁ : W₁.carrier → X.carrier}
    {i₂ : W₂.carrier → X.carrier} {k : X.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
    (h₁₂ : IsGluing W₁ W₂ X i₁ i₂) (hX : ∀ q, X.outCollar q = i₂ (W₂.outCollar q))
    (h : IsGluing X W₃ Z k k₃) :
    ∃ w₀ w₁ : Z.carrier → ℝ, IsSidePair (𝓡∂ (m + 1)) w₀ w₁ ∧ range (k ∘ i₁) = {x | w₀ x ≤ 0} ∧
      range (k ∘ i₂) = {x | 0 ≤ w₀ x ∧ 0 ≤ w₁ x} ∧ range k₃ = {x | w₁ x ≤ 0} := by
  have h₂₃ := isGluing_glue W₂ W₃
  have h' := h₁₂.assoc h₂₃ h
  obtain ⟨w₀, hw₀, habs₀, hd₀, hl₀, hr₀, -, hout₀⟩ := exists_wall h'
  obtain ⟨w₁, hw₁, habs₁, hd₁, hl₁, hr₁, hin₁, -⟩ := exists_wall h
  -- the middle piece meets each wall in one of its two collars
  have hmid₀ : ∀ a ∉ range W₂.inCollar, w₀ (k (i₂ a)) = 2 := fun a ha =>
    (congrArg w₀ (h₁₂.assocMap_left h₂₃ h a).symm).trans <| hout₀ _ <| by
      rintro ⟨q, hq⟩
      exact ha ⟨q, h₂₃.injective_left hq⟩
  have hmid₁ : ∀ a ∉ range W₂.outCollar, w₁ (k (i₂ a)) = -2 := fun a ha => hin₁ _ <| by
    rintro ⟨q, hq⟩
    exact ha ⟨q, h₁₂.injective_right ((hX q).symm.trans hq)⟩
  have hfirst : ∀ a, w₁ (k (i₁ a)) = -2 := fun a => hin₁ _ <| by
    rintro ⟨q, hq⟩
    obtain ⟨y, -, hy⟩ := (h₁₂.eq_iff _ _).1 (hq.symm.trans (hX q))
    exact disjoint_left.1 W₂.disjoint_range ⟨_, hy.symm⟩ ⟨q, rfl⟩
  have hlast : ∀ a, w₀ (k₃ a) = 2 := fun a =>
    (congrArg w₀ (h₁₂.assocMap_right h₂₃ h a).symm).trans <| hout₀ _ <| by
      rintro ⟨q, hq⟩
      obtain ⟨y, hy, -⟩ := (h₂₃.eq_iff _ _).1 hq
      exact disjoint_left.1 W₂.disjoint_range ⟨q, rfl⟩ ⟨_, hy.symm⟩
  refine ⟨w₀, -w₁, ⟨hw₀, hw₁.neg, habs₀, fun x => (abs_neg _).trans_le (habs₁ x), fun x => ?_,
    hd₀, fun x hx => ?_⟩, hl₀, ?_, hr₁.trans (Set.ext fun x => (neg_nonpos (a := w₁ x)).symm)⟩
  · rcases h.range_union.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases h₁₂.range_union.ge (mem_univ a) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact .inr (neg_eq_iff_eq_neg.2 (hfirst a))
      · by_cases ha : a ∈ range W₂.inCollar
        · exact .inr (neg_eq_iff_eq_neg.2 (hmid₁ a (disjoint_left.1 W₂.disjoint_range ha)))
        · exact .inl (hmid₀ a ha)
    · exact .inl (hlast a)
  · obtain ⟨v, hv⟩ := hd₁ x ((abs_neg _).symm.trans_lt hx)
    exact ⟨v, fun h2 => hv (neg_eq_zero.1 ((mfderiv_neg_apply w₁ x v).symm.trans h2))⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨hr₀.subset ⟨glueInl W₂ W₃ a, h₁₂.assocMap_left h₂₃ h a⟩,
        neg_nonneg.2 (hl₁.subset ⟨_, rfl⟩)⟩
    · rintro x ⟨hx₀, hx₁⟩
      obtain ⟨a, rfl⟩ := hl₁.ge (show w₁ x ≤ 0 from neg_nonneg.1 hx₁)
      rcases h₁₂.range_union.ge (mem_univ a) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨b, hb⟩ := hr₀.ge hx₀
        obtain ⟨y, hy, -⟩ := (h'.eq_iff _ _).1 hb.symm
        exact ⟨W₂.inCollar (halfLineMk 0, y), congrArg k ((h₁₂.seam y).symm.trans
          (congrArg i₁ hy.symm))⟩
      · exact ⟨a, rfl⟩

end Supplements

end
