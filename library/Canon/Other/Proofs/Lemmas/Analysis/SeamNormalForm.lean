import Canon.Other.Proofs.Lemmas.Analysis.PlaneDet
import Canon.Other.Proofs.Lemmas.Analysis.SeamBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Normal form along a seam

A smooth map of the plane near the segment `(-1, 1) × {0}` that sends `(X, 0)` to `(g X, 0)` and
keeps the sides becomes exactly `(X, Y) ↦ (g X, κ X * Y)` near the segment after precomposition
with a diffeomorphism of the open disc that is the identity on the segment and on the circle.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- The open unit disc in coordinates. -/
def seamDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The disc is open. -/
lemma isOpen_seamDisc : IsOpen seamDisc := isOpen_lt (by fun_prop) continuous_const

/-- A band of width at most `1 - |X|` lies in the disc. -/
lemma seamBand_subset_seamDisc {η : ℝ → ℝ} (hη : ∀ X ∈ Ioo (-1 : ℝ) 1, η X ≤ 1 - |X|) :
    seamBand η ⊆ seamDisc := fun p hp => by
  have h := hη p.1 hp.1
  have := hp.2
  show p.1 ^ 2 + p.2 ^ 2 < 1
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]

/-- A diffeomorphism of the open disc that extends by the identity to a continuous map of the
plane and keeps the two sides of the axis. -/
structure IsDiscShift (h : ℝ × ℝ → ℝ × ℝ) : Prop where
  continuous : Continuous h
  eq_self : ∀ p, p ∉ seamDisc → h p = p
  bijOn : BijOn h seamDisc seamDisc
  contDiffOn : ContDiffOn ℝ ∞ h seamDisc
  det_pos : ∀ p ∈ seamDisc, 0 < (fderiv ℝ h p).det
  pos : ∀ p, 0 < p.2 → 0 < (h p).2
  neg : ∀ p, p.2 < 0 → (h p).2 < 0

/-- Disc shifts compose. -/
theorem IsDiscShift.comp {h k : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) (hk : IsDiscShift k) :
    IsDiscShift (h ∘ k) where
  continuous := hh.continuous.comp hk.continuous
  eq_self p hp := by rw [Function.comp_apply, hk.eq_self p hp, hh.eq_self p hp]
  bijOn := hh.bijOn.comp hk.bijOn
  contDiffOn := hh.contDiffOn.comp hk.contDiffOn hk.bijOn.mapsTo
  det_pos p hp := by
    have h₁ := (hh.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds (hk.bijOn.mapsTo hp)))
    have h₂ := (hk.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds hp))
    rw [fderiv_comp p (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hh.det_pos _ (hk.bijOn.mapsTo hp)) (hk.det_pos p hp)
  pos p hp := hh.pos _ (hk.pos p hp)
  neg p hp := hh.neg _ (hk.neg p hp)

/-- A disc shift takes the axis into itself. -/
lemma IsDiscShift.snd_axis {h : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) (X : ℝ) :
    (h (X, 0)).2 = 0 := by
  have hc : Tendsto (fun y : ℝ => (h (X, y)).2) (𝓝 0) (𝓝 (h (X, 0)).2) :=
    ((continuous_snd.comp hh.continuous).comp (Continuous.prodMk_right X)).tendsto 0
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto (hc.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (self_mem_nhdsWithin (s := Iio (0 : ℝ))) fun y hy => (hh.neg (X, y) hy).le)
  · exact ge_of_tendsto (hc.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun y hy => (hh.pos (X, y) hy).le)

/-- A disc shift takes the open upper half disc onto itself. -/
lemma IsDiscShift.bijOn_pos {h : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) :
    BijOn h (seamDisc ∩ {p | 0 < p.2}) (seamDisc ∩ {p | 0 < p.2}) := by
  refine ⟨fun p hp => ⟨hh.bijOn.mapsTo hp.1, hh.pos p hp.2⟩, hh.bijOn.injOn.mono inter_subset_left,
    fun q hq => ?_⟩
  obtain ⟨⟨X, Y⟩, hp, e⟩ := hh.bijOn.surjOn hq.1
  have hq2 : 0 < (h (X, Y)).2 := e ▸ hq.2
  refine ⟨(X, Y), ⟨hp, (lt_trichotomy Y 0).resolve_left (fun hy => ?_) |>.resolve_left
    fun hy => ?_⟩, e⟩
  · exact (hh.neg (X, Y) hy).not_gt hq2
  · rw [show Y = 0 from hy, hh.snd_axis] at hq2
    exact hq2.false

/-- A disc shift takes the open lower half disc onto itself. -/
lemma IsDiscShift.bijOn_neg {h : ℝ × ℝ → ℝ × ℝ} (hh : IsDiscShift h) :
    BijOn h (seamDisc ∩ {p | p.2 < 0}) (seamDisc ∩ {p | p.2 < 0}) := by
  refine ⟨fun p hp => ⟨hh.bijOn.mapsTo hp.1, hh.neg p hp.2⟩, hh.bijOn.injOn.mono inter_subset_left,
    fun q hq => ?_⟩
  obtain ⟨⟨X, Y⟩, hp, e⟩ := hh.bijOn.surjOn hq.1
  have hq2 : (h (X, Y)).2 < 0 := e ▸ hq.2
  refine ⟨(X, Y), ⟨hp, ((lt_trichotomy Y 0).resolve_right ?_)⟩, e⟩
  rintro (hy | hy)
  · rw [show Y = 0 from hy, hh.snd_axis] at hq2
    exact hq2.false
  · exact (hh.pos (X, Y) hy).not_gt hq2

/-- A strictly increasing map of an interval onto itself. -/
lemma bijOn_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) (ha : f a = a) (hb : f b = b) :
    BijOn f (Ioo a b) (Ioo a b) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, hm.injOn.mono Ioo_subset_Icc_self, ?_⟩
  · exact ha ▸ hm (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hx) hx.1
  · exact hb ▸ hm (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hab) hx.2
  · have h := intermediate_value_Ioo hab hc
    rwa [ha, hb] at h

/-! ### The cut-off -/

/-- An even cut-off: one on `[-1/2, 1/2]`, zero outside `(-1, 1)`, decreasing away from zero. -/
def seamCutoff (r : ℝ) : ℝ := Real.smoothTransition ((1 - r ^ 2) * (4 / 3))

/-- The cut-off is smooth. -/
lemma contDiff_seamCutoff : ContDiff ℝ ∞ seamCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off takes values in the unit interval. -/
lemma seamCutoff_mem (r : ℝ) : seamCutoff r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is one near zero. -/
lemma seamCutoff_eq_one {r : ℝ} (h : |r| ≤ 1 / 2) : seamCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs r, abs_nonneg r])

/-- The cut-off vanishes outside the unit interval. -/
lemma seamCutoff_eq_zero {r : ℝ} (h : 1 ≤ |r|) : seamCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs r, abs_nonneg r])

/-- The derivative of the cut-off vanishes outside the unit interval. -/
lemma deriv_seamCutoff_eq_zero {r : ℝ} (h : 1 ≤ |r|) : deriv seamCutoff r = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => seamCutoff_eq_zero h ▸
    (seamCutoff_mem x).1)

/-- The cut-off decreases away from zero. -/
lemma mul_deriv_seamCutoff_nonpos (r : ℝ) : r * deriv seamCutoff r ≤ 0 := by
  have hd : HasDerivAt seamCutoff
      (deriv Real.smoothTransition ((1 - r ^ 2) * (4 / 3)) * (-(2 * r) * (4 / 3))) r :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt.comp r
      (by simpa using (((hasDerivAt_id r).fun_pow 2).const_sub 1).mul_const (4 / 3 : ℝ))
  rw [hd.deriv]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := (1 - r ^ 2) * (4 / 3)), sq_nonneg r]

/-- The derivative of the cut-off is bounded. -/
lemma exists_deriv_seamCutoff_bound : ∃ L, 0 ≤ L ∧ ∀ r, |deriv seamCutoff r| ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_seamCutoff.continuous_deriv (by simp)).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨by norm_num, zero_le_one⟩)
  refine ⟨L, hL0, fun r => ?_⟩
  by_cases h : r ∈ Icc (-1 : ℝ) 1
  · exact hL r h
  · rw [deriv_seamCutoff_eq_zero (le_of_not_gt fun h' => h (abs_le.1 h'.le)), abs_zero]
    exact hL0

/-! ### Shifts supported in a band -/

open Classical in
/-- The map `p ↦ p + seamCutoff (Y / δ X) • D p` in a band, the identity outside. -/
def bandShift (η δ : ℝ → ℝ) (D : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ seamBand η then p + seamCutoff (p.2 / δ p.1) • D p else p

section BandShift

variable {η δ : ℝ → ℝ} {D : ℝ × ℝ → ℝ × ℝ}

/-- The shift inside the band. -/
lemma bandShift_of_mem {p : ℝ × ℝ} (h : p ∈ seamBand η) :
    bandShift η δ D p = p + seamCutoff (p.2 / δ p.1) • D p := if_pos h

variable (hη : Continuous η) (hη₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, η X ≤ 1 - |X|)
  (hδ : ContDiffOn ℝ ∞ δ (Ioo (-1) 1)) (hδ₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < δ X ∧ δ X < η X)
  (hD : ContDiffOn ℝ ∞ D (seamBand η))
  (hDb : ∀ p ∈ seamBand η, |p.2| < δ p.1 → ‖D p‖ ≤ 2 * (1 - |p.1|))

include hδ₀ in
/-- The shift is the identity outside its support. -/
lemma bandShift_eq_self {p : ℝ × ℝ} (h : p.1 ∈ Ioo (-1 : ℝ) 1 → δ p.1 ≤ |p.2|) :
    bandShift η δ D p = p := by
  by_cases hp : p ∈ seamBand η
  · rw [bandShift_of_mem hp, seamCutoff_eq_zero, zero_smul, add_zero]
    rw [abs_div, abs_of_pos (hδ₀ _ hp.1).1, one_le_div (hδ₀ _ hp.1).1]
    exact h hp.1
  · exact if_neg hp

include hη₀ in
/-- The shift is the identity outside the disc. -/
lemma bandShift_eq_self_of_notMem {p : ℝ × ℝ} (h : p ∉ seamDisc) : bandShift η δ D p = p :=
  if_neg fun h' => h (seamBand_subset_seamDisc hη₀ h')

include hη₀ hδ hδ₀ in
/-- Off the band the shift is the identity near the point, except at the two ends. -/
lemma bandShift_eventually_id {p : ℝ × ℝ} (hp : p ∉ seamBand η)
    (h₁ : p ≠ (1, 0)) (h₂ : p ≠ (-1, 0)) : bandShift η δ D =ᶠ[𝓝 p] id := by
  have hd : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (-1 : ℝ) 1 → δ q.1 ≤ 1 - |q.1| := fun q hq =>
    (hδ₀ _ hq).2.le.trans (hη₀ _ hq)
  by_cases hX : p.1 ∈ Ioo (-1 : ℝ) 1
  · have hlt : δ p.1 < |p.2| :=
      (hδ₀ _ hX).2.trans_le (not_lt.1 fun h => hp ⟨hX, h⟩)
    have hc : ContinuousAt (fun q : ℝ × ℝ => δ q.1) p :=
      ((hδ.contDiffAt (isOpen_Ioo.mem_nhds hX)).continuousAt).comp continuousAt_fst
    filter_upwards [hc.eventually_lt (continuous_abs.comp continuous_snd).continuousAt hlt]
      with q hq
    exact bandShift_eq_self hδ₀ fun _ => hq.le
  · have hX' : 1 ≤ |p.1| := le_of_not_gt fun h => hX (abs_lt.1 h)
    have hlt : 1 < |p.1| + |p.2| := by
      rcases hX'.lt_or_eq with h | h
      · linarith [abs_nonneg p.2]
      · have : p.2 ≠ 0 := fun h0 => by
          rcases eq_or_eq_neg_of_abs_eq h.symm with e | e
          · exact h₁ (Prod.ext e h0)
          · exact h₂ (Prod.ext e h0)
        linarith [abs_pos.2 this]
    filter_upwards [continuousAt_const.eventually_lt (by fun_prop :
      ContinuousAt (fun q : ℝ × ℝ => |q.1| + |q.2|) p) hlt] with q hq
    exact bandShift_eq_self hδ₀ fun hq' => by linarith [hd q hq']

include hη hη₀ hδ hδ₀ hD in
/-- The shift is smooth away from the two ends. -/
lemma contDiffAt_bandShift {p : ℝ × ℝ} (h₁ : p ≠ (1, 0)) (h₂ : p ≠ (-1, 0)) :
    ContDiffAt ℝ ∞ (bandShift η δ D) p := by
  by_cases hp : p ∈ seamBand η
  · have hn := (isOpen_seamBand hη).mem_nhds hp
    refine ContDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_of_mem hn fun q hq =>
      bandShift_of_mem hq)
    refine contDiffAt_id.add ((contDiff_seamCutoff.contDiffAt.comp p (contDiffAt_snd.div
      ((hδ.contDiffAt (isOpen_Ioo.mem_nhds hp.1)).comp p contDiffAt_fst) ?_)).smul
      (hD.contDiffAt hn))
    exact (hδ₀ _ hp.1).1.ne'
  · exact contDiffAt_id.congr_of_eventuallyEq (bandShift_eventually_id hη₀ hδ hδ₀ hp h₁ h₂)

include hη hη₀ hδ hδ₀ hD hDb in
/-- The shift is continuous. -/
lemma continuous_bandShift : Continuous (bandShift η δ D) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = (1, 0) ∨ p = (-1, 0)
  · have h0 : bandShift η δ D p = p := bandShift_eq_self_of_notMem hη₀ fun h => by
      rcases hp with rfl | rfl <;> simp [seamDisc] at h
    have hb : ∀ q : ℝ × ℝ, ‖bandShift η δ D q - q‖ ≤ 2 * |1 - (|q.1|)| := fun q => by
      by_cases hq : q.1 ∈ Ioo (-1 : ℝ) 1 ∧ |q.2| < δ q.1
      · have hqb : q ∈ seamBand η := ⟨hq.1, hq.2.trans (hδ₀ _ hq.1).2⟩
        rw [bandShift_of_mem hqb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (seamCutoff_mem _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (seamCutoff_mem _).2).trans
          ((hDb q hqb hq.2).trans (by linarith [le_abs_self (1 - |q.1|)]))
      · rw [bandShift_eq_self hδ₀ fun h => not_lt.1 fun h' => hq ⟨h, h'⟩, sub_self, norm_zero]
        positivity
    have hp1 : |p.1| = 1 := by rcases hp with rfl | rfl <;> simp
    have ht : Tendsto (fun q => bandShift η δ D q - q) (𝓝 p) (𝓝 0) :=
      squeeze_zero_norm hb (by
        simpa [hp1] using ((by fun_prop : Continuous fun q : ℝ × ℝ => 2 * |1 - (|q.1|)|)).tendsto p)
    have := ht.add (tendsto_id (x := 𝓝 p))
    simp only [id_eq, sub_add_cancel, zero_add] at this
    rwa [ContinuousAt, h0]
  · rw [not_or] at hp
    exact (contDiffAt_bandShift hη hη₀ hδ hδ₀ hD hp.1 hp.2).continuousAt

include hη hη₀ hδ hδ₀ hD in
/-- The shift is smooth on the disc. -/
lemma contDiffOn_bandShift : ContDiffOn ℝ ∞ (bandShift η δ D) seamDisc := fun p hp =>
  (contDiffAt_bandShift hη hη₀ hδ hδ₀ hD (fun h => by simp [h, seamDisc] at hp)
    fun h => by simp [h, seamDisc] at hp).contDiffWithinAt

end BandShift

/-- Derivatives along horizontal lines. -/
lemma hasDerivAt_horizontal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {X Y : ℝ} (hf : DifferentiableAt ℝ f (X, Y)) :
    HasDerivAt (fun x => f (x, Y)) (fderiv ℝ f (X, Y) (1, 0)) X := by
  exact hf.hasFDerivAt.comp_hasDerivAt X ((hasDerivAt_id X).prodMk (hasDerivAt_const X Y))

/-- Derivatives along vertical lines. -/
lemma hasDerivAt_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {X Y : ℝ} (hf : DifferentiableAt ℝ f (X, Y)) :
    HasDerivAt (fun y => f (X, y)) (fderiv ℝ f (X, Y) (0, 1)) Y := by
  exact hf.hasFDerivAt.comp_hasDerivAt Y ((hasDerivAt_const Y X).prodMk (hasDerivAt_id Y))

/-- A map keeping horizontal lines has for determinant its derivative along them. -/
lemma det_of_snd_eq {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ q in 𝓝 p, (f q).2 = q.2) : (fderiv ℝ f p).det = (fderiv ℝ f p (1, 0)).1 := by
  have e : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ f p) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hasFDerivAt_snd.comp p hf.hasFDerivAt).unique (hasFDerivAt_snd.congr_of_eventuallyEq h)
  have e₁ := DFunLike.congr_fun e (1, 0)
  have e₂ := DFunLike.congr_fun e (0, 1)
  simp at e₁ e₂
  rw [det_prod_eq, e₁, e₂]; ring

/-- A map keeping vertical lines has for determinant its derivative along them. -/
lemma det_of_fst_eq {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ q in 𝓝 p, (f q).1 = q.1) : (fderiv ℝ f p).det = (fderiv ℝ f p (0, 1)).2 := by
  have e : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f p) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.comp p hf.hasFDerivAt).unique (hasFDerivAt_fst.congr_of_eventuallyEq h)
  have e₁ := DFunLike.congr_fun e (1, 0)
  have e₂ := DFunLike.congr_fun e (0, 1)
  simp at e₁ e₂
  rw [det_prod_eq, e₁, e₂]; ring

/-- Horizontal straightening: one coordinate becomes constant along the verticals. -/
theorem exists_discShift_horizontal {O : Set (ℝ × ℝ)} (hO : IsOpen O) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u O) (hseam : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O)
    (hux : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < fderiv ℝ u (X, 0) (1, 0)) :
    ∃ h, IsDiscShift h ∧ (∀ X, h (X, 0) = (X, 0)) ∧ ∃ O', IsOpen O' ∧ O' ⊆ seamDisc ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O') ∧ MapsTo h O' O ∧
      ∀ p ∈ O', u (h p) = u (p.1, 0) ∧ (h p).2 = p.2 := by
  obtain ⟨L, hL0, hL⟩ := exists_deriv_seamCutoff_bound
  have hcu : ContinuousOn (fun p => fderiv ℝ u p (1, 0)) O :=
    (hu.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  obtain ⟨η₀, hη₀, hη₀b, hη₀m, hη₀O⟩ := exists_seamBand_subset
    (hcu.isOpen_inter_preimage hO (isOpen_Ioi (a := (0 : ℝ)))) fun X hX => ⟨hseam X hX, hux X hX⟩
  set B := seamBand η₀ with hB
  have hBo : IsOpen B := isOpen_seamBand hη₀
  have hdu : ∀ p ∈ B, DifferentiableAt ℝ u p := fun p hp =>
    (hu.contDiffAt (hO.mem_nhds (hη₀O hp).1)).differentiableAt (by simp)
  have hconv : ∀ X₁ X₂ X Y, (X₁, Y) ∈ B → (X₂, Y) ∈ B → X ∈ Icc X₁ X₂ → (X, Y) ∈ B :=
    fun X₁ X₂ X Y h₁ h₂ h => ⟨⟨h₁.1.1.trans_le h.1, h.2.trans_lt h₂.1.2⟩,
      (lt_min h₁.2 h₂.2).trans_le (hη₀m X₁ X X₂ h.1 h.2)⟩
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (u p, p.2)
  have hA : ContDiffOn ℝ ∞ A B :=
    (hu.mono fun p hp => (hη₀O hp).1).prodMk contDiffOn_snd
  have hAd : ∀ p ∈ B, (fderiv ℝ A p).det ≠ 0 := fun p hp => by
    have hd := (hdu p hp).hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [hd.fderiv, det_prod_eq]
    simpa using (hη₀O hp).2.ne'
  have hinj : InjOn A B := by
    rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ e
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
    by_contra hne
    wlog hlt : X₁ < X₂ generalizing X₁ X₂
    · exact this X₂ h₂ X₁ h₁ (Prod.ext e₁.symm rfl) e₁.symm (fun h => hne h.symm)
        ((not_lt.1 hlt).lt_of_ne fun h => hne (by rw [h]))
    have hm : StrictMonoOn (fun x => u (x, Y₁)) (Icc X₁ X₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => ?_) fun x hx => ?_
      · exact ((hasDerivAt_horizontal (hdu _ (hconv _ _ _ _ h₁ h₂ hx))).continuousAt
          ).continuousWithinAt
      · have hx' := hconv _ _ _ _ h₁ h₂ (interior_subset hx)
        rw [(hasDerivAt_horizontal (hdu _ hx')).deriv]
        exact (hη₀O hx').2
    exact absurd e₁ (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne
  have hAimg : IsOpen (A '' B) := isOpen_iff_mem_nhds.2 fun q ⟨p, hp, e⟩ =>
    e ▸ (contDiffAt_invFunOn hBo hA hinj hp (hAd p hp)).2
  have hmem0 : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ B := fun X hX =>
    ⟨hX, by simpa using (hη₀b X hX).1⟩
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (u (p.1, 0), p.2)
  have hT : ContDiffOn ℝ ∞ T B :=
    (hu.comp ((contDiffOn_fst).prodMk contDiffOn_const) fun p hp => hseam p.1 hp.1).prodMk
      contDiffOn_snd
  let dom : Set (ℝ × ℝ) := B ∩ T ⁻¹' (A '' B)
  have hdom : IsOpen dom := hT.continuousOn.isOpen_inter_preimage hBo hAimg
  let P : ℝ × ℝ → ℝ := fun p => (invFunOn A B (T p)).1
  have hPd : ContDiffOn ℝ ∞ P dom := fun p hp => by
    obtain ⟨q, hq, e⟩ := hp.2
    exact (contDiffAt_fst.comp p (ContDiffAt.comp p
      (e ▸ (contDiffAt_invFunOn hBo hA hinj hq (hAd q hq)).1)
      (hT.contDiffAt (hBo.mem_nhds hp.1)))).contDiffWithinAt
  have hPeq : ∀ p ∈ dom, (P p, p.2) ∈ B ∧ u (P p, p.2) = u (p.1, 0) := fun p hp => by
    have hm := invFunOn_mem hp.2
    have he : A (invFunOn A B (T p)) = T p := invFunOn_eq hp.2
    have h2 : (invFunOn A B (T p)).2 = p.2 := (congrArg (fun z : ℝ × ℝ => z.2) he :)
    have hq : (P p, p.2) = invFunOn A B (T p) := Prod.ext rfl h2.symm
    exact ⟨hq.symm ▸ hm, by rw [hq]; exact (congrArg (fun z : ℝ × ℝ => z.1) he :)⟩
  have hP0 : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ dom ∧ P (X, 0) = X := fun X hX => by
    have h : (X, (0 : ℝ)) ∈ dom := ⟨hmem0 X hX, _, hmem0 X hX, rfl⟩
    exact ⟨h, congrArg Prod.fst (hinj (hPeq _ h).1 (hmem0 X hX) (Prod.ext (hPeq _ h).2 rfl))⟩
  have hdP : ∀ p ∈ dom, DifferentiableAt ℝ P p := fun p hp =>
    (hPd.contDiffAt (hdom.mem_nhds hp)).differentiableAt (by simp)
  have hcP : ∀ v, ContinuousOn (fun p => fderiv ℝ P p v) dom := fun v =>
    (hPd.continuousOn_fderiv_of_isOpen hdom (by simp)).clm_apply continuousOn_const
  have hPx : ∀ X ∈ Ioo (-1 : ℝ) 1, fderiv ℝ P (X, 0) (1, 0) = 1 := fun X hX =>
    (hasDerivAt_horizontal (hdP _ (hP0 X hX).1)).unique ((hasDerivAt_id X).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hX) fun x hx => (hP0 x hx).2))
  let K : ℝ → ℝ := fun X => |fderiv ℝ P (X, 0) (0, 1)| + 1
  have hK : ContinuousOn K (Ioo (-1) 1) :=
    (((hcP (0, 1)).comp (by fun_prop) fun X hX => (hP0 X hX).1).abs).add continuousOn_const
  have hK1 : ∀ X, 1 ≤ K X := fun X => le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨η₁, hη₁, hη₁b, hη₁m, hη₁O⟩ := exists_seamBand_subset (O := dom ∩
      (fun p => (fderiv ℝ P p (1, 0), K p.1 - |fderiv ℝ P p (0, 1)|)) ⁻¹'
        (Ioi (1 / 2 : ℝ) ×ˢ Ioi (0 : ℝ)))
    ((((hcP (1, 0)).prodMk ((hK.comp continuousOn_fst fun p hp => hp.1.1).sub
      (hcP (0, 1)).abs))).isOpen_inter_preimage hdom (isOpen_Ioi.prod isOpen_Ioi))
    fun X hX => ⟨(hP0 X hX).1, by simp [hPx X hX, K]; norm_num⟩
  set B₁ := seamBand η₁
  have hPb : ∀ p ∈ B₁, |P p - p.1| ≤ K p.1 * |p.2| := fun p hp => by
    have hseg : ∀ y ∈ uIcc 0 p.2, (p.1, y) ∈ B₁ := fun y hy =>
      ⟨hp.1, (by simpa using abs_sub_left_of_mem_uIcc hy : |y| ≤ |p.2|).trans_lt hp.2⟩
    have := (convex_uIcc 0 p.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => P (p.1, y)) (C := K p.1)
      (fun y hy => (hasDerivAt_vertical (hdP _ (hη₁O (hseg y hy)).1)).hasDerivWithinAt)
      (fun y hy => by
        have h := ((hη₁O (hseg y hy)).2).2
        rw [mem_Ioi, sub_pos] at h
        exact h.le) left_mem_uIcc right_mem_uIcc
    simpa [(hP0 p.1 hp.1).2, Real.norm_eq_abs] using this
  obtain ⟨δ, hδ, hδb⟩ := exists_contDiffOn_le_deriv_le
    (η := fun X => η₁ X / (2 * (4 * L + 1) * K X))
    (hη₁.continuousOn.div (continuousOn_const.mul hK) fun X _ =>
      (mul_pos (by positivity) (zero_lt_one.trans_le (hK1 X))).ne')
    fun X hX => div_pos (hη₁b X hX).1 (mul_pos (by positivity) (zero_lt_one.trans_le (hK1 X)))
  have hle : ∀ X ∈ Ioo (-1 : ℝ) 1, δ X < η₁ X ∧ K X * δ X ≤ η₁ X ∧ K X * |deriv δ X| * L ≤ 1 / 8 :=
    fun X hX => by
      obtain ⟨h₀, h₁, h₂⟩ := hδb X hX
      have hK' := hK1 X
      have hd : 0 < 2 * (4 * L + 1) * K X := by positivity
      rw [le_div_iff₀ hd] at h₁ h₂
      obtain ⟨he₀, he₁⟩ := hη₁b X hX
      have : η₁ X ≤ 1 := by linarith [abs_nonneg X]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hK' h₀.le, mul_nonneg (mul_nonneg h₀.le hL0)
          (zero_le_one.trans hK')]
      · nlinarith [mul_nonneg (mul_nonneg h₀.le hL0) (zero_le_one.trans hK')]
      · nlinarith [mul_nonneg (abs_nonneg (deriv δ X)) (zero_le_one.trans hK')]
  let D : ℝ × ℝ → ℝ × ℝ := fun p => (P p - p.1, 0)
  have hD : ContDiffOn ℝ ∞ D B₁ :=
    ((hPd.mono fun p hp => (hη₁O hp).1).sub contDiffOn_fst).prodMk contDiffOn_const
  have hδ₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < δ X ∧ δ X < η₁ X := fun X hX =>
    ⟨(hδb X hX).1, (hle X hX).1⟩
  have hη₁' := fun X hX => (hη₁b X hX).2
  have hDb : ∀ p ∈ B₁, |p.2| < δ p.1 → ‖D p‖ ≤ 2 * (1 - |p.1|) := fun p hp hd => by
    simp only [D, Prod.norm_def, Real.norm_eq_abs, abs_zero]
    refine max_le ((hPb p hp).trans ?_) ?_
    · nlinarith [(hle _ hp.1).2.1, hη₁' _ hp.1, hK1 p.1, abs_nonneg p.2, (hη₁b _ hp.1).1]
    · linarith [hη₁' _ hp.1, (hη₁b _ hp.1).1]
  set h := bandShift η₁ δ D with hh
  have hsnd : ∀ p, (h p).2 = p.2 := fun p => by
    simp only [hh, bandShift]
    split_ifs <;> simp [D]
  have hsm := contDiffOn_bandShift hη₁ hη₁' hδ hδ₀ hD
  have hdh : ∀ p ∈ seamDisc, DifferentiableAt ℝ h p := fun p hp =>
    (hsm.contDiffAt (isOpen_seamDisc.mem_nhds hp)).differentiableAt (by simp)
  have hpos : ∀ p ∈ seamDisc, 0 < (fderiv ℝ h p (1, 0)).1 := fun p hp => by
    by_cases hpb : p ∈ B₁
    · obtain ⟨X, Y⟩ := p
      obtain ⟨hdom', hX', -⟩ := hη₁O hpb
      obtain ⟨hd0, -⟩ := hδb X hpb.1
      have hder : HasDerivAt (fun x => x + seamCutoff (Y / δ x) * (P (x, Y) - x))
          (1 + (deriv seamCutoff (Y / δ X) * (-(Y * deriv δ X) / δ X ^ 2) * (P (X, Y) - X) +
            seamCutoff (Y / δ X) * (fderiv ℝ P (X, Y) (1, 0) - 1))) X := by
        refine (hasDerivAt_id X).add (((contDiff_seamCutoff.differentiable (by simp)) _
          ).hasDerivAt.comp X ?_ |>.mul ((hasDerivAt_horizontal (hdP _ hdom')).sub
            (hasDerivAt_id X)))
        simpa using (hasDerivAt_const X Y).fun_div
          (((hδ.contDiffAt (isOpen_Ioo.mem_nhds hpb.1)).differentiableAt (by simp)).hasDerivAt)
          hd0.ne'
      have hev : (fun x => (h (x, Y)).1) =ᶠ[𝓝 X]
          fun x => x + seamCutoff (Y / δ x) * (P (x, Y) - x) := by
        filter_upwards [((isOpen_seamBand hη₁).preimage (Continuous.prodMk_left Y)).mem_nhds
          (show X ∈ (fun x => (x, Y)) ⁻¹' B₁ from hpb)] with x hx
        simp [hh, bandShift_of_mem hx, D]
      have he : (fderiv ℝ h (X, Y) (1, 0)).1 = _ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X
          (hasDerivAt_horizontal (hdh _ hp))).unique (hder.congr_of_eventuallyEq hev)
      rw [he]
      obtain ⟨w₀, w₁⟩ := seamCutoff_mem (Y / δ X)
      have hterm : |deriv seamCutoff (Y / δ X) * (-(Y * deriv δ X) / δ X ^ 2) * (P (X, Y) - X)| ≤
          1 / 8 := by
        rcases le_or_gt (δ X) |Y| with hY | hY
        · rw [deriv_seamCutoff_eq_zero (by rwa [abs_div, abs_of_pos hd0, one_le_div hd0])]
          norm_num
        · rw [abs_mul, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos hd0 2)]
          calc |deriv seamCutoff (Y / δ X)| * (|Y| * |deriv δ X| / δ X ^ 2) * |P (X, Y) - X|
              ≤ L * (δ X * |deriv δ X| / δ X ^ 2) * (K X * δ X) := by
                gcongr
                · exact hL _
                · exact (hPb _ hpb).trans (mul_le_mul_of_nonneg_left hY.le
                    (zero_le_one.trans (hK1 X)))
            _ = K X * |deriv δ X| * L := by field_simp
            _ ≤ 1 / 8 := (hle X hpb.1).2.2
      rw [mem_Ioi] at hX'
      nlinarith [(abs_le.1 hterm).1, mul_le_mul_of_nonneg_left hX'.le w₀]
    · rw [(bandShift_eventually_id hη₁' hδ hδ₀ hpb (fun e => by simp [e, seamDisc] at hp)
        fun e => by simp [e, seamDisc] at hp).fderiv_eq]
      simp
  have hslice : ∀ Y : ℝ, Y ^ 2 < 1 →
      BijOn (fun x => (h (x, Y)).1) (Ioo (-√(1 - Y ^ 2)) (√(1 - Y ^ 2)))
        (Ioo (-√(1 - Y ^ 2)) (√(1 - Y ^ 2))) := by
    intro Y hY
    have hc : Continuous fun x => (h (x, Y)).1 :=
      continuous_fst.comp ((continuous_bandShift hη₁ hη₁' hδ hδ₀ hD hDb).comp (by fun_prop))
    have hs := Real.sq_sqrt (sub_nonneg.2 hY.le)
    have hend : ∀ x, x ^ 2 = 1 - Y ^ 2 → h (x, Y) = (x, Y) := fun x hx =>
      bandShift_eq_self_of_notMem hη₁' fun hm => by
        simp only [seamDisc, mem_ofPred_eq] at hm; linarith
    refine bijOn_Ioo_of_strictMonoOn (by linarith [Real.sqrt_nonneg (1 - Y ^ 2)]) hc.continuousOn
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_)
      (by rw [hend _ (by rw [neg_sq, hs])]) (by rw [hend _ hs])
    rw [interior_Icc] at hx
    have hxm : (x, Y) ∈ seamDisc := by
      show x ^ 2 + Y ^ 2 < 1
      nlinarith [hx.1, hx.2]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_horizontal (hdh _ hxm))).deriv.symm ▸ hpos _ hxm
  have hchord : ∀ X Y : ℝ, (X, Y) ∈ seamDisc ↔
      Y ^ 2 < 1 ∧ X ∈ Ioo (-√(1 - Y ^ 2)) (√(1 - Y ^ 2)) := fun X Y => by
    rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg X), sq_abs]
    exact ⟨fun h => ⟨by nlinarith [show X ^ 2 + Y ^ 2 < 1 from h, sq_nonneg X],
      by linarith [show X ^ 2 + Y ^ 2 < 1 from h]⟩, fun h => show X ^ 2 + Y ^
        2 < 1 by linarith [h.2]⟩
  let O' : Set (ℝ × ℝ) := B₁ ∩ (fun p => δ p.1 - 2 * |p.2|) ⁻¹' Ioi 0
  have hO'h : ∀ p ∈ O', h p = (P p, p.2) := fun p hp => by
    have hd0 := (hδb _ hp.1.1).1
    have h2 : 0 < δ p.1 - 2 * |p.2| := hp.2
    rw [hh, bandShift_of_mem hp.1, seamCutoff_eq_one, one_smul]
    · exact Prod.ext (by simp [D]) (by simp [D])
    · rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
      linarith
  refine ⟨h, ⟨continuous_bandShift hη₁ hη₁' hδ hδ₀ hD hDb,
    fun p hp => bandShift_eq_self_of_notMem hη₁' hp, ⟨?_, ?_, ?_⟩, hsm, fun p hp => ?_,
    fun p hp => by rwa [hsnd], fun p hp => by rwa [hsnd]⟩, fun X => ?_, O', ?_,
    fun p hp => seamBand_subset_seamDisc hη₁' hp.1,
    fun X hX => ⟨⟨hX, by simpa using (hη₁b X hX).1⟩, by simpa using (hδb X hX).1⟩,
    fun p hp => ?_, fun p hp => ⟨?_, hsnd p⟩⟩
  · rintro ⟨X, Y⟩ hp
    rw [show h (X, Y) = ((h (X, Y)).1, Y) from Prod.ext rfl (hsnd _), hchord]
    exact ⟨((hchord X Y).1 hp).1, (hslice Y ((hchord X Y).1 hp).1).mapsTo ((hchord X Y).1 hp).2⟩
  · rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ e
    obtain rfl : Y₁ = Y₂ := by
      have := congrArg Prod.snd e
      rwa [hsnd, hsnd] at this
    obtain ⟨hY, hX₁⟩ := (hchord X₁ Y₁).1 h₁
    rw [(hslice Y₁ hY).injOn hX₁ ((hchord X₂ Y₁).1 h₂).2 (congrArg Prod.fst e)]
  · rintro ⟨X, Y⟩ hp
    obtain ⟨hY, hX⟩ := (hchord X Y).1 hp
    obtain ⟨x, hx, e⟩ := (hslice Y hY).surjOn hX
    exact ⟨(x, Y), (hchord x Y).2 ⟨hY, hx⟩, Prod.ext e (hsnd _)⟩
  · rw [det_of_snd_eq (hdh p hp) (Eventually.of_forall hsnd)]
    exact hpos p hp
  · by_cases hX : X ∈ Ioo (-1 : ℝ) 1
    · have hmem : (X, (0 : ℝ)) ∈ B₁ := ⟨hX, by simpa using (hη₁b X hX).1⟩
      simp [hh, bandShift_of_mem hmem, D, (hP0 X hX).2]
    · exact bandShift_eq_self hδ₀ fun h' => absurd h' hX
  · exact ((hδ.continuousOn.comp continuousOn_fst fun p hp => hp.1).sub
      (continuousOn_const.mul (continuous_abs.comp continuous_snd).continuousOn)
      ).isOpen_inter_preimage (isOpen_seamBand hη₁) isOpen_Ioi
  · rw [hO'h p hp]
    exact (hη₀O (hPeq p (hη₁O hp.1).1).1).1
  · rw [hO'h p hp]
    exact (hPeq p (hη₁O hp.1).1).2

/-- Vertical straightening: one coordinate becomes linear along the verticals. -/
theorem exists_discShift_vertical {O : Set (ℝ × ℝ)} (hO : IsOpen O) {s : ℝ × ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ s O) (hseam : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O)
    (hs0 : ∀ X ∈ Ioo (-1 : ℝ) 1, s (X, 0) = 0)
    {κ : ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ (Ioo (-1) 1))
    (hκ₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < κ X ∧ κ X < fderiv ℝ s (X, 0) (0, 1)) :
    ∃ h, IsDiscShift h ∧ (∀ X, h (X, 0) = (X, 0)) ∧ ∃ O', IsOpen O' ∧ O' ⊆ seamDisc ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O') ∧ MapsTo h O' O ∧
      ∀ p ∈ O', s (h p) = κ p.1 * p.2 ∧ (h p).1 = p.1 := by
  have hcs : ContinuousOn (fun p => fderiv ℝ s p (0, 1)) O :=
    (hs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hOI : IsOpen (O ∩ Prod.fst ⁻¹' Ioo (-1 : ℝ) 1) :=
    hO.inter (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨η₀, hη₀, hη₀b, -, hη₀O⟩ := exists_seamBand_subset
    (O := O ∩ Prod.fst ⁻¹' Ioo (-1 : ℝ) 1 ∩
      (fun p => fderiv ℝ s p (0, 1) - κ p.1) ⁻¹' Ioi (0 : ℝ))
    (((hcs.mono inter_subset_left).sub (hκ.continuousOn.comp continuousOn_fst
      fun p hp => hp.2)).isOpen_inter_preimage hOI isOpen_Ioi)
    fun X hX => ⟨⟨hseam X hX, hX⟩, sub_pos.2 (hκ₀ X hX).2⟩
  set B := seamBand η₀ with hB
  have hBo : IsOpen B := isOpen_seamBand hη₀
  have hmem0 : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ B := fun X hX =>
    ⟨hX, by simpa using (hη₀b X hX).1⟩
  have hslope : ∀ p ∈ B, κ p.1 < fderiv ℝ s p (0, 1) := fun p hp => sub_pos.1 (hη₀O hp).2
  have hsd : ∀ p ∈ B, DifferentiableAt ℝ s p := fun p hp =>
    (hs.contDiffAt (hO.mem_nhds (hη₀O hp).1.1)).differentiableAt (by simp)
  have hmono : ∀ X ∈ Ioo (-1 : ℝ) 1, ∀ c ≤ κ X,
      StrictMonoOn (fun y => s (X, y) - c * y) (Ioo (-η₀ X) (η₀ X)) := fun X hX c hc => by
    have hd : ∀ y ∈ Ioo (-η₀ X) (η₀ X), HasDerivAt (fun y => s (X, y) - c * y)
        (fderiv ℝ s (X, y) (0, 1) - c) y := fun y hy => by
      simpa using (hasDerivAt_vertical (hsd (X, y) ⟨hX, abs_lt.2 hy⟩)).fun_sub
        ((hasDerivAt_id y).const_mul c)
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hd y hy).deriv]
    linarith [hslope (X, y) ⟨hX, abs_lt.2 hy⟩]
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, s p)
  have hA : ContDiffOn ℝ ∞ A B := contDiffOn_fst.prodMk (hs.mono fun p hp => (hη₀O hp).1.1)
  have hAd : ∀ p ∈ B, (fderiv ℝ A p).det ≠ 0 := fun p hp => by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk (hsd p hp).hasFDerivAt
    rw [hd.fderiv, det_prod_eq]
    simpa using ((hκ₀ _ hp.1).1.trans (hslope p hp)).ne'
  have hinj : InjOn A B := by
    rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ e
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
    have hm := hmono X₁ h₁.1 0 (hκ₀ _ h₁.1).1.le
    exact Prod.ext rfl (hm.injOn (abs_lt.1 h₁.2) (abs_lt.1 h₂.2) (by simpa using e₂))
  have hAimg : IsOpen (A '' B) := isOpen_iff_mem_nhds.2 fun q ⟨p, hp, e⟩ =>
    e ▸ (contDiffAt_invFunOn hBo hA hinj hp (hAd p hp)).2
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, κ p.1 * p.2)
  have hT : ContDiffOn ℝ ∞ T B :=
    contDiffOn_fst.prodMk ((hκ.comp contDiffOn_fst fun p hp => hp.1).mul contDiffOn_snd)
  let dom : Set (ℝ × ℝ) := B ∩ T ⁻¹' (A '' B)
  have hdom : IsOpen dom := hT.continuousOn.isOpen_inter_preimage hBo hAimg
  let Q : ℝ × ℝ → ℝ := fun p => (invFunOn A B (T p)).2
  have hQd : ContDiffOn ℝ ∞ Q dom := fun p hp => by
    obtain ⟨q, hq, e⟩ := hp.2
    exact (contDiffAt_snd.comp p (ContDiffAt.comp p
      (e ▸ (contDiffAt_invFunOn hBo hA hinj hq (hAd q hq)).1)
      (hT.contDiffAt (hBo.mem_nhds hp.1)))).contDiffWithinAt
  have hQeq : ∀ p ∈ dom, (p.1, Q p) ∈ B ∧ s (p.1, Q p) = κ p.1 * p.2 := fun p hp => by
    have hm := invFunOn_mem hp.2
    have he : A (invFunOn A B (T p)) = T p := invFunOn_eq hp.2
    have h1 : (invFunOn A B (T p)).1 = p.1 := (congrArg (fun z : ℝ × ℝ => z.1) he :)
    have hq : (p.1, Q p) = invFunOn A B (T p) := Prod.ext h1.symm rfl
    exact ⟨hq.symm ▸ hm, by rw [hq]; exact (congrArg (fun z : ℝ × ℝ => z.2) he :)⟩
  have hQsign : ∀ p ∈ dom, (p.2 = 0 → Q p = 0) ∧ (0 < p.2 → 0 < Q p ∧ Q p ≤ p.2) ∧
      (p.2 < 0 → p.2 ≤ Q p ∧ Q p < 0) := fun p hp => by
    obtain ⟨hq, e⟩ := hQeq p hp
    have hX := hp.1.1
    have m₀ := hmono _ hX 0 (hκ₀ _ hX).1.le
    have mk := hmono _ hX (κ p.1) le_rfl
    have i0 : (0 : ℝ) ∈ Ioo (-η₀ p.1) (η₀ p.1) := abs_lt.1 (hmem0 _ hX).2
    have iY : p.2 ∈ Ioo (-η₀ p.1) (η₀ p.1) := abs_lt.1 hp.1.2
    have iQ : Q p ∈ Ioo (-η₀ p.1) (η₀ p.1) := abs_lt.1 hq.2
    refine ⟨fun h0 => m₀.injOn iQ i0 (by simp [e, h0, hs0 _ hX]), fun hY => ⟨?_, ?_⟩,
      fun hY => ⟨?_, ?_⟩⟩
    · refine lt_of_not_ge fun h => ?_
      have := m₀.monotoneOn iQ i0 h
      simp only [e, hs0 _ hX, zero_mul, sub_zero] at this
      nlinarith [(hκ₀ _ hX).1]
    · refine le_of_not_gt fun h => ?_
      have h₁ := mk i0 iY hY
      have h₂ := m₀ iY iQ h
      simp only [hs0 _ hX, mul_zero, sub_zero, e, zero_mul] at h₁ h₂
      linarith
    · refine le_of_not_gt fun h => ?_
      have h₁ := mk iY i0 hY
      have h₂ := m₀ iQ iY h
      simp only [hs0 _ hX, mul_zero, sub_zero, e, zero_mul] at h₁ h₂
      linarith
    · refine lt_of_not_ge fun h => ?_
      have := m₀.monotoneOn i0 iQ h
      simp only [e, hs0 _ hX, zero_mul, sub_zero] at this
      nlinarith [(hκ₀ _ hX).1]
  obtain ⟨η₁, hη₁, hη₁b, -, hη₁O⟩ := exists_seamBand_subset hdom
    fun X hX => ⟨hmem0 X hX, (X, 0), hmem0 X hX, Prod.ext rfl (by simp [T, A, hs0 X hX])⟩
  set B₁ := seamBand η₁
  have hdQ : ∀ p ∈ B₁, DifferentiableAt ℝ Q p := fun p hp =>
    (hQd.contDiffAt (hdom.mem_nhds (hη₁O hp))).differentiableAt (by simp)
  have hQy : ∀ p ∈ B₁, 0 < fderiv ℝ Q p (0, 1) := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hq, -⟩ := hQeq _ (hη₁O hp)
    have h₁ : HasDerivAt (fun y => s (X, Q (X, y))) (fderiv ℝ s (X, Q (X, Y)) (0, 1) *
        fderiv ℝ Q (X, Y) (0, 1)) Y :=
      ((hasDerivAt_vertical (f := s) (hsd _ hq)).comp Y (hasDerivAt_vertical (f := Q) (hdQ _ hp)) :)
    have h₂ : HasDerivAt (fun y => s (X, Q (X, y))) (κ X) Y := by
      refine HasDerivAt.congr_of_eventuallyEq (by simpa using (hasDerivAt_id Y).const_mul (κ X)) ?_
      filter_upwards [(hdom.preimage (Continuous.prodMk_right X)).mem_nhds
        (show Y ∈ (fun y => (X, y)) ⁻¹' dom from hη₁O hp)] with y hy using (hQeq _ hy).2
    have hk := (hκ₀ X hp.1).1
    have hsl : κ X < fderiv ℝ s (X, Q (X, Y)) (0, 1) := hslope _ hq
    nlinarith [h₁.unique h₂]
  obtain ⟨δ, hδ, hδb⟩ := exists_contDiffOn_le_deriv_le (η := fun X => η₁ X / 2)
    (hη₁.div_const 2).continuousOn fun X hX => half_pos (hη₁b X hX).1
  let D : ℝ × ℝ → ℝ × ℝ := fun p => (0, Q p - p.2)
  have hD : ContDiffOn ℝ ∞ D B₁ :=
    contDiffOn_const.prodMk ((hQd.mono fun p hp => hη₁O hp).sub contDiffOn_snd)
  have hδ₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < δ X ∧ δ X < η₁ X := fun X hX =>
    ⟨(hδb X hX).1, by linarith [(hδb X hX).2.1, (hη₁b X hX).1]⟩
  have hη₁' := fun X hX => (hη₁b X hX).2
  have hDb : ∀ p ∈ B₁, |p.2| < δ p.1 → ‖D p‖ ≤ 2 * (1 - |p.1|) := fun p hp hd => by
    simp only [D, Prod.norm_def, Real.norm_eq_abs, abs_zero]
    have hb : |p.2| ≤ 2 * (1 - |p.1|) := by
      linarith [hη₁' _ hp.1, (hδ₀ _ hp.1).2, (hη₁b _ hp.1).1]
    refine max_le ((abs_nonneg _).trans hb) (le_trans ?_ hb)
    obtain ⟨h0, hp', hn'⟩ := hQsign p (hη₁O hp)
    rcases lt_trichotomy p.2 0 with h | h | h
    · obtain ⟨a, b⟩ := hn' h; rw [abs_le, abs_of_neg h]; constructor <;> linarith
    · simp [h0 h, h]
    · obtain ⟨a, b⟩ := hp' h; rw [abs_le, abs_of_pos h]; constructor <;> linarith
  set h := bandShift η₁ δ D with hh
  have hfst : ∀ p, (h p).1 = p.1 := fun p => by
    simp only [hh, bandShift]
    split_ifs <;> simp [D]
  have hsgn : ∀ p, (p.2 = 0 → (h p).2 = 0) ∧ (0 < p.2 → 0 < (h p).2) ∧
      (p.2 < 0 → (h p).2 < 0) := fun p => by
    by_cases hpb : p ∈ B₁
    · obtain ⟨h0, hp', hn'⟩ := hQsign p (hη₁O hpb)
      obtain ⟨w₀, w₁⟩ := seamCutoff_mem (p.2 / δ p.1)
      rw [hh, bandShift_of_mem hpb]
      simp only [D, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      refine ⟨fun e => by simp [h0 e, e], fun e => ?_, fun e => ?_⟩
      · nlinarith [(hp' e).1, (hp' e).2]
      · nlinarith [(hn' e).1, (hn' e).2]
    · rw [hh, bandShift, if_neg hpb]
      exact ⟨id, id, id⟩
  have hsm := contDiffOn_bandShift hη₁ hη₁' hδ hδ₀ hD
  have hdh : ∀ p ∈ seamDisc, DifferentiableAt ℝ h p := fun p hp =>
    (hsm.contDiffAt (isOpen_seamDisc.mem_nhds hp)).differentiableAt (by simp)
  have hpos : ∀ p ∈ seamDisc, 0 < (fderiv ℝ h p (0, 1)).2 := fun p hp => by
    by_cases hpb : p ∈ B₁
    · obtain ⟨X, Y⟩ := p
      have hd0 := (hδb X hpb.1).1
      have hder : HasDerivAt (fun y => y + seamCutoff (y / δ X) * (Q (X, y) - y))
          (1 + (deriv seamCutoff (Y / δ X) * (1 / δ X) * (Q (X, Y) - Y) +
            seamCutoff (Y / δ X) * (fderiv ℝ Q (X, Y) (0, 1) - 1))) Y :=
        (hasDerivAt_id Y).add (((contDiff_seamCutoff.differentiable (by simp)) _
          ).hasDerivAt.comp Y (by simpa using (hasDerivAt_id Y).div_const (δ X)) |>.mul
          ((hasDerivAt_vertical (hdQ _ hpb)).sub (hasDerivAt_id Y)))
      have hev : (fun y => (h (X, y)).2) =ᶠ[𝓝 Y]
          fun y => y + seamCutoff (y / δ X) * (Q (X, y) - y) := by
        filter_upwards [((isOpen_seamBand hη₁).preimage (Continuous.prodMk_right X)).mem_nhds
          (show Y ∈ (fun y => (X, y)) ⁻¹' B₁ from hpb)] with y hy
        simp [hh, bandShift_of_mem hy, D]
      have he : (fderiv ℝ h (X, Y) (0, 1)).2 = _ :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Y
          (hasDerivAt_vertical (hdh _ hp))).unique (hder.congr_of_eventuallyEq hev)
      rw [he]
      obtain ⟨w₀, w₁⟩ := seamCutoff_mem (Y / δ X)
      have hterm : 0 ≤ deriv seamCutoff (Y / δ X) * (1 / δ X) * (Q (X, Y) - Y) := by
        obtain ⟨h0, hp', hn'⟩ := hQsign _ (hη₁O hpb)
        have hm := mul_deriv_seamCutoff_nonpos (Y / δ X)
        rcases lt_trichotomy Y 0 with hY | rfl | hY
        · have hc : 0 ≤ deriv seamCutoff (Y / δ X) := by nlinarith [div_neg_of_neg_of_pos hY hd0]
          exact mul_nonneg (mul_nonneg hc (by positivity)) (sub_nonneg.2 (hn' hY).1)
        · simp [h0 rfl]
        · have hc : deriv seamCutoff (Y / δ X) ≤ 0 := by nlinarith [div_pos hY hd0]
          exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
            (sub_nonpos.2 (hp' hY).2)
      have hq' := hQy _ hpb
      rcases w₁.eq_or_lt with hw | hw
      · rw [hw]; linarith
      · nlinarith [mul_nonneg w₀ hq'.le]
    · rw [(bandShift_eventually_id hη₁' hδ hδ₀ hpb (fun e => by simp [e, seamDisc] at hp)
        fun e => by simp [e, seamDisc] at hp).fderiv_eq]
      simp
  have hslice : ∀ X : ℝ, X ^ 2 < 1 →
      BijOn (fun y => (h (X, y)).2) (Ioo (-√(1 - X ^ 2)) (√(1 - X ^ 2)))
        (Ioo (-√(1 - X ^ 2)) (√(1 - X ^ 2))) := by
    intro X hX
    have hc : Continuous fun y => (h (X, y)).2 :=
      continuous_snd.comp ((continuous_bandShift hη₁ hη₁' hδ hδ₀ hD hDb).comp (by fun_prop))
    have hs := Real.sq_sqrt (sub_nonneg.2 hX.le)
    have hend : ∀ y, y ^ 2 = 1 - X ^ 2 → h (X, y) = (X, y) := fun y hy =>
      bandShift_eq_self_of_notMem hη₁' fun hm => by
        simp only [seamDisc, mem_ofPred_eq] at hm; linarith
    refine bijOn_Ioo_of_strictMonoOn (by linarith [Real.sqrt_nonneg (1 - X ^ 2)]) hc.continuousOn
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun y hy => ?_)
      (by rw [hend _ (by rw [neg_sq, hs])]) (by rw [hend _ hs])
    rw [interior_Icc] at hy
    have hym : (X, y) ∈ seamDisc := by
      show X ^ 2 + y ^ 2 < 1
      nlinarith [hy.1, hy.2]
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_vertical (hdh _ hym))).deriv.symm ▸ hpos _ hym
  have hchord : ∀ X Y : ℝ, (X, Y) ∈ seamDisc ↔
      X ^ 2 < 1 ∧ Y ∈ Ioo (-√(1 - X ^ 2)) (√(1 - X ^ 2)) := fun X Y => by
    rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg Y), sq_abs]
    exact ⟨fun h => ⟨by nlinarith [show X ^ 2 + Y ^ 2 < 1 from h, sq_nonneg Y],
      by linarith [show X ^ 2 + Y ^ 2 < 1 from h]⟩, fun h => show X ^ 2 + Y ^
        2 < 1 by linarith [h.2]⟩
  let O' : Set (ℝ × ℝ) := B₁ ∩ (fun p => δ p.1 - 2 * |p.2|) ⁻¹' Ioi 0
  have hO'h : ∀ p ∈ O', h p = (p.1, Q p) := fun p hp => by
    have hd0 := (hδb _ hp.1.1).1
    have h2 : 0 < δ p.1 - 2 * |p.2| := hp.2
    rw [hh, bandShift_of_mem hp.1, seamCutoff_eq_one, one_smul]
    · exact Prod.ext (by simp [D]) (by simp [D])
    · rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
      linarith
  refine ⟨h, ⟨continuous_bandShift hη₁ hη₁' hδ hδ₀ hD hDb,
    fun p hp => bandShift_eq_self_of_notMem hη₁' hp, ⟨?_, ?_, ?_⟩, hsm, fun p hp => ?_,
    fun p => (hsgn p).2.1, fun p => (hsgn p).2.2⟩, fun X => Prod.ext (hfst _) ((hsgn _).1 rfl),
    O', ?_, fun p hp => seamBand_subset_seamDisc hη₁' hp.1,
    fun X hX => ⟨⟨hX, by simpa using (hη₁b X hX).1⟩, by simpa using (hδb X hX).1⟩,
    fun p hp => ?_, fun p hp => ⟨?_, hfst p⟩⟩
  · rintro ⟨X, Y⟩ hp
    rw [show h (X, Y) = (X, (h (X, Y)).2) from Prod.ext (hfst _) rfl, hchord]
    exact ⟨((hchord X Y).1 hp).1, (hslice X ((hchord X Y).1 hp).1).mapsTo ((hchord X Y).1 hp).2⟩
  · rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ e
    obtain rfl : X₁ = X₂ := by
      have := congrArg Prod.fst e
      rwa [hfst, hfst] at this
    obtain ⟨hX, hY₁⟩ := (hchord X₁ Y₁).1 h₁
    rw [(hslice X₁ hX).injOn hY₁ ((hchord X₁ Y₂).1 h₂).2 (congrArg Prod.snd e)]
  · rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY⟩ := (hchord X Y).1 hp
    obtain ⟨y, hy, e⟩ := (hslice X hX).surjOn hY
    exact ⟨(X, y), (hchord X y).2 ⟨hX, hy⟩, Prod.ext (hfst _) e⟩
  · rw [det_of_fst_eq (hdh p hp) (Eventually.of_forall hfst)]
    exact hpos p hp
  · exact ((hδ.continuousOn.comp continuousOn_fst fun p hp => hp.1).sub
      (continuousOn_const.mul (continuous_abs.comp continuous_snd).continuousOn)
      ).isOpen_inter_preimage (isOpen_seamBand hη₁) isOpen_Ioi
  · rw [hO'h p hp]
    exact (hη₀O (hQeq p (hη₁O hp.1)).1).1.1
  · rw [hO'h p hp]
    exact (hQeq p (hη₁O hp.1)).2

/-- **Normal form along a seam.** -/
theorem exists_seam_normal_form {O : Set (ℝ × ℝ)} (hO : IsOpen O) {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (hseam : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O)
    {g : ℝ → ℝ} (hg : ∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = (g X, 0))
    (hu : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ (X, 0) (1, 0)).1)
    {κ : ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ (Ioo (-1) 1))
    (hκ₀ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < κ X ∧ κ X < (fderiv ℝ Ψ (X, 0) (0, 1)).2) :
    ∃ h, IsDiscShift h ∧ (∀ X, h (X, 0) = (X, 0)) ∧ ∃ O', IsOpen O' ∧ O' ⊆ seamDisc ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O') ∧ MapsTo h O' O ∧
      ∀ p ∈ O', Ψ (h p) = (g p.1, κ p.1 * p.2) := by
  have hd : ∀ p ∈ O, DifferentiableAt ℝ Ψ p := fun p hp =>
    (hΨ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hu' : ∀ p ∈ O, fderiv ℝ (fun q => (Ψ q).1) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Ψ p) := fun p hp =>
    (hasFDerivAt_fst.comp p (hd p hp).hasFDerivAt).fderiv
  obtain ⟨hB, hBs, hBa, OB, hOB, hOBd, hOBseam, hOBm, hOBe⟩ := exists_discShift_horizontal hO
    (contDiff_fst.comp_contDiffOn hΨ) hseam fun X hX => by
      rw [show (Prod.fst ∘ Ψ) = fun q => (Ψ q).1 from rfl, hu' _ (hseam X hX)]
      exact hu X hX
  have hκ₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, κ X < fderiv ℝ (fun p => (Ψ (hB p)).2) (X, 0) (0, 1) := by
    intro X hX
    have hin := hOBseam X hX
    have hdB : DifferentiableAt ℝ hB (X, 0) :=
      (hBs.contDiffOn.contDiffAt (isOpen_seamDisc.mem_nhds (hOBd hin))).differentiableAt (by simp)
    have hdΨ : DifferentiableAt ℝ Ψ (hB (X, 0)) := by rw [hBa]; exact hd _ (hseam X hX)
    have hcomp : fderiv ℝ (fun p => (Ψ (hB p)).2) (X, 0) = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((fderiv ℝ Ψ (X, 0)).comp (fderiv ℝ hB (X, 0))) := by
      have h :=
        hasFDerivAt_snd.comp (X, (0 : ℝ)) (hdΨ.hasFDerivAt.comp (X, (0 : ℝ)) hdB.hasFDerivAt)
      rw [hBa] at h
      exact h.fderiv
    have hsnd : (fderiv ℝ hB (X, 0) (0, 1)).2 = 1 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_vertical hdB)).unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
          (eventuallyEq_of_mem ((hOB.preimage (Continuous.prodMk_right X)).mem_nhds hin)
            fun y hy => (hOBe _ hy).2))
    have hsX : (fderiv ℝ Ψ (X, 0) (1, 0)).2 = 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X
        (hasDerivAt_horizontal (hd _ (hseam X hX)))).unique ((hasDerivAt_const X (0 : ℝ)
          ).congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hX)
            fun x hx => congrArg Prod.snd (hg x hx)))
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    rw [show fderiv ℝ hB (X, 0) (0, 1) = (fderiv ℝ hB (X, 0) (0, 1)).1 • (1, (0 : ℝ)) + (0, 1) from
      Prod.ext (by simp) (by simp [hsnd]), map_add, map_smul, Prod.snd_add, Prod.smul_snd, hsX,
      smul_zero, zero_add]
    exact (hκ₀ X hX).2
  obtain ⟨hA, hAs, hAa, OA, hOA, hOAd, hOAseam, hOAm, hOAe⟩ := exists_discShift_vertical hOB
    (s := fun p => (Ψ (hB p)).2) (contDiff_snd.comp_contDiffOn
      (hΨ.comp (hBs.contDiffOn.mono hOBd) hOBm)) hOBseam
    (fun X hX => by rw [hBa, hg X hX]) hκ fun X hX => ⟨(hκ₀ X hX).1, hκ₁ X hX⟩
  refine ⟨hB ∘ hA, hBs.comp hAs, fun X => by rw [Function.comp_apply, hAa, hBa], OA, hOA, hOAd, hOAseam, fun p hp => hOBm (hOAm hp),
    fun p hp => Prod.ext ?_ (hOAe p hp).1⟩
  show (Ψ (hB (hA p))).1 = g p.1
  have hX : p.1 ∈ Ioo (-1 : ℝ) 1 := by
    have : p.1 ^ 2 + p.2 ^ 2 < 1 := hOAd hp
    exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2]))
  refine (hOBe _ (hOAm hp)).1.trans ?_
  rw [(hOAe p hp).2]
  exact congrArg Prod.fst (hg _ hX)

end Canon
