import Canon.Models.TangleStacking.JuxtapositionExists

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The shift at height `h`: `n₀` within `W / 2` of the bottom plane, `n₁` within `W / 2` of the
top plane, `F` between the heights `W` and `1 - W`. -/
def wShift (n₀ n₁ : ℕ) (F W h : ℝ) : ℝ :=
  F - (F - n₀) * cutoff (W / 2) h - (F - n₁) * cutoff (W / 2) (1 - h)

/-- The shift is smooth. -/
theorem contDiff_wShift (n₀ n₁ : ℕ) (F W : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (wShift n₀ n₁ F W) := by
  unfold wShift
  have h1 := contDiff_cutoff (W / 2)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun h : ℝ => cutoff (W / 2) (1 - h) :=
    h1.comp (contDiff_const.sub contDiff_id)
  exact (contDiff_const.sub (contDiff_const.mul h1)).sub (contDiff_const.mul h2)

/-- Near the bottom plane the shift is `n₀`. -/
theorem wShift_of_le {n₀ n₁ : ℕ} {F W h : ℝ} (hW : 0 < W) (hW4 : W ≤ 1 / 4) (hh : h ≤ W / 2) :
    wShift n₀ n₁ F W h = n₀ := by
  unfold wShift
  rw [cutoff_of_le (by linarith) hh, cutoff_of_ge (by linarith) (by linarith)]
  ring

/-- Near the top plane the shift is `n₁`. -/
theorem wShift_of_ge {n₀ n₁ : ℕ} {F W h : ℝ} (hW : 0 < W) (hW4 : W ≤ 1 / 4)
    (hh : 1 - W / 2 ≤ h) : wShift n₀ n₁ F W h = n₁ := by
  unfold wShift
  rw [cutoff_of_le (by linarith) (by linarith : 1 - h ≤ W / 2),
    cutoff_of_ge (by linarith) (by linarith : 2 * (W / 2) ≤ h)]
  ring

/-- Between the heights `W` and `1 - W` the shift is `F`. -/
theorem wShift_of_mem {n₀ n₁ : ℕ} {F W h : ℝ} (hW : 0 < W) (h₀ : W ≤ h) (h₁ : h ≤ 1 - W) :
    wShift n₀ n₁ F W h = F := by
  unfold wShift
  rw [cutoff_of_ge (by linarith) (by linarith : 2 * (W / 2) ≤ h),
    cutoff_of_ge (by linarith) (by linarith : 2 * (W / 2) ≤ 1 - h)]
  ring

/-- The separating curve `x = g h` for the shift `wShift`; `B` bounds the horizontal coordinate
of the right tangle. -/
def wSep (n₀ n₁ : ℕ) (F W B h : ℝ) : ℝ :=
  (F - B - 1 / 2) - (F - B - n₀) * cutoff (W / 2) h - (F - B - n₁) * cutoff (W / 2) (1 - h)

/-- The separating curve is continuous. -/
theorem continuous_wSep (n₀ n₁ : ℕ) (F W B : ℝ) : Continuous (wSep n₀ n₁ F W B) := by
  unfold wSep
  have h1 := (contDiff_cutoff (W / 2)).continuous
  fun_prop

/-- The left tangle lies left of the separating curve, when `T₁` is straight at the width `W`
and `F` is at least the far shift of the chain. -/
theorem fst_lt_wSep (T₁ T₂ : RibbonTangle Lab) {F W : ℝ} (hS : StraightAt T₁ W)
    (hW4 : W ≤ 1 / 4) (hF : farShift T₁ T₂ ≤ F)
    (x : (Fin T₁.bands × I × I) ⊕ (Fin T₁.annuli × Circle × I)) :
    (T₁.toFun x).1 <
      wSep T₁.source.length T₁.target.length F W (fstBound T₂) (T₁.toFun x).2.2 := by
  have hw := hS.1
  have hI := T₁.mem_Icc x
  have hR₁ := abs_le.1 (abs_fst_le_fstBound T₁ x)
  have hR₂ := fstBound_nonneg T₂
  have hR₁' := fstBound_nonneg T₁
  have hn : (0 : ℝ) ≤ T₁.source.length := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ T₁.target.length := Nat.cast_nonneg _
  unfold farShift at hF
  unfold wSep
  set h := (T₁.toFun x).2.2 with hh
  set δ := W / 2 with hδ
  have s0 := cutoff_nonneg δ h
  have s1 := cutoff_le_one δ h
  have t0 := cutoff_nonneg δ (1 - h)
  have t1 := cutoff_le_one δ (1 - h)
  rcases lt_or_ge h W with hl | hl
  · have hb := bottom_fst_mem hS (by linarith) x hl
    rw [cutoff_of_ge (by linarith) (by linarith [hI.1] : 2 * δ ≤ 1 - h)]
    nlinarith [mul_nonneg (sub_nonneg.2 s1)
      (by linarith : (0 : ℝ) ≤ F - fstBound T₂ - T₁.source.length)]
  rcases lt_or_ge (1 - W) h with hu | hu
  · have hb := top_fst_mem hS (by linarith) x hu
    rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h)]
    nlinarith [mul_nonneg (sub_nonneg.2 t1)
      (by linarith : (0 : ℝ) ≤ F - fstBound T₂ - T₁.target.length)]
  · rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h),
      cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ 1 - h)]
    linarith

/-- The moved right tangle lies right of the separating curve, when `T₂` is straight at the width
`W` (whatever `F`). -/
theorem wSep_lt_wShift (T₁ T₂ : RibbonTangle Lab) {F W : ℝ} (hS : StraightAt T₂ W)
    (hW4 : W ≤ 1 / 4)
    (x : (Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) :
    wSep T₁.source.length T₁.target.length F W (fstBound T₂) (T₂.toFun x).2.2 <
      (T₂.toFun x).1 + wShift T₁.source.length T₁.target.length F W (T₂.toFun x).2.2 := by
  have hw := hS.1
  have hI := T₂.mem_Icc x
  have hR₂ := abs_le.1 (abs_fst_le_fstBound T₂ x)
  have hR₂' := fstBound_nonneg T₂
  have hR₁' := fstBound_nonneg T₁
  have hn : (0 : ℝ) ≤ T₁.source.length := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ T₁.target.length := Nat.cast_nonneg _
  unfold wSep wShift
  set h := (T₂.toFun x).2.2 with hh
  set δ := W / 2 with hδ
  have s0 := cutoff_nonneg δ h
  have s1 := cutoff_le_one δ h
  have t0 := cutoff_nonneg δ (1 - h)
  have t1 := cutoff_le_one δ (1 - h)
  rcases lt_or_ge h W with hl | hl
  · have hb := bottom_fst_mem hS (by linarith) x hl
    rw [cutoff_of_ge (by linarith) (by linarith [hI.1] : 2 * δ ≤ 1 - h)]
    nlinarith [mul_nonneg (sub_nonneg.2 s1) hR₂']
  rcases lt_or_ge (1 - W) h with hu | hu
  · have hb := top_fst_mem hS (by linarith) x hu
    rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h)]
    nlinarith [mul_nonneg (sub_nonneg.2 t1) hR₂']
  · rw [cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ h),
      cutoff_of_ge (by linarith) (by linarith : 2 * δ ≤ 1 - h)]
    linarith

/-- The placing `(x, y, h) ↦ (x + c h, y, h)` of a right tangle beside a tangle with the ends of
`T₁`. -/
def placeRight (T₁ : RibbonTangle Lab) (F W : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + wShift T₁.source.length T₁.target.length F W p.2.2, p.2.1, p.2.2)

/-- The inverse placing `(x, y, h) ↦ (x - c h, y, h)`. -/
def unplaceRight (T₁ : RibbonTangle Lab) (F W : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - wShift T₁.source.length T₁.target.length F W p.2.2, p.2.1, p.2.2)

/-- The inverse placing undoes the placing. -/
theorem unplaceRight_placeRight (T₁ : RibbonTangle Lab) (F W : ℝ) (p : ℝ × ℝ × ℝ) :
    unplaceRight T₁ F W (placeRight T₁ F W p) = p := by
  simp [unplaceRight, placeRight]

/-- The placing undoes the inverse placing. -/
theorem placeRight_unplaceRight (T₁ : RibbonTangle Lab) (F W : ℝ) (p : ℝ × ℝ × ℝ) :
    placeRight T₁ F W (unplaceRight T₁ F W p) = p := by
  simp [unplaceRight, placeRight]

/-- The placing is smooth. -/
theorem contDiff_placeRight (T₁ : RibbonTangle Lab) (F W : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (placeRight T₁ F W) :=
  (contDiff_fst.add ((contDiff_wShift _ _ F W).comp contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd)

/-- The inverse placing is smooth. -/
theorem contDiff_unplaceRight (T₁ : RibbonTangle Lab) (F W : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unplaceRight T₁ F W) :=
  (contDiff_fst.sub ((contDiff_wShift _ _ F W).comp contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd)

/-- The placing sees only the numbers of ends of the left tangle. -/
theorem placeRight_congr {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) (F W : ℝ) : placeRight T F W = placeRight T' F W := by
  unfold placeRight
  rw [hs, ht]

/-- A smooth map with injective differential, followed by the placing, has injective
differential. -/
theorem injective_fderiv_placeRight_comp (T₁ : RibbonTangle Lab) (F W : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {p : E}
    (hp : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (fderiv ℝ (placeRight T₁ F W ∘ g) p) := by
  rw [fderiv_comp p ((differentiable_of_top (contDiff_placeRight T₁ F W)) _)
    ((differentiable_of_top hg) p)]
  rw [ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_of_leftInverse ((differentiable_of_top (contDiff_placeRight T₁ F W)) _)
    ((differentiable_of_top (contDiff_unplaceRight T₁ F W)) _)
    (unplaceRight_placeRight T₁ F W)).comp hp

/-- The placing moves an end segment over slot `k` at a height within the lower zone to the end
segment over slot `n₀ + k`. -/
theorem placeRight_ribbonEnd_low (T₁ : RibbonTangle Lab) {F W h : ℝ} (hW : 0 < W)
    (hW4 : W ≤ 1 / 4) (k : ℕ) (d : Bool) (hh : h ≤ W / 2) (s : I) :
    placeRight T₁ F W (ribbonEnd k d h s) = ribbonEnd (T₁.source.length + k) d h s := by
  have hc : wShift T₁.source.length T₁.target.length F W (ribbonEnd k d h s).2.2 =
      T₁.source.length := wShift_of_le hW hW4 hh
  simp only [placeRight, hc]
  simp only [ribbonEnd, Nat.cast_add, Prod.mk.injEq, and_true]
  ring

/-- The placing moves an end segment over slot `k` at a height within the upper zone to the end
segment over slot `n₁ + k`. -/
theorem placeRight_ribbonEnd_high (T₁ : RibbonTangle Lab) {F W h : ℝ} (hW : 0 < W)
    (hW4 : W ≤ 1 / 4) (k : ℕ) (d : Bool) (hh : 1 - W / 2 ≤ h) (s : I) :
    placeRight T₁ F W (ribbonEnd k d h s) = ribbonEnd (T₁.target.length + k) d h s := by
  have hc : wShift T₁.source.length T₁.target.length F W (ribbonEnd k d h s).2.2 =
      T₁.target.length := wShift_of_ge hW hW4 hh
  simp only [placeRight, hc]
  simp only [ribbonEnd, Nat.cast_add, Prod.mk.injEq, and_true]
  ring

variable (T₁ T₂ : RibbonTangle Lab) (F W : ℝ)

/-- The map of the side-by-side tangle: `T₁` as it is, then `T₂` placed by `placeRight`. -/
def juxtWithFun :
    (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I) →
      ℝ × ℝ × ℝ
  | .inl (i, p) => Fin.addCases (motive := fun _ => ℝ × ℝ × ℝ)
      (fun b => T₁.toFun (.inl (b, p))) (fun b => placeRight T₁ F W (T₂.toFun (.inl (b, p)))) i
  | .inr (j, q) => Fin.addCases (motive := fun _ => ℝ × ℝ × ℝ)
      (fun a => T₁.toFun (.inr (a, q))) (fun a => placeRight T₁ F W (T₂.toFun (.inr (a, q)))) j

/-- On a component of `T₁` the side-by-side map is `T₁`. -/
theorem juxtWithFun_side₁ (y) : juxtWithFun T₁ T₂ F W (side₁ T₁ T₂ y) = T₁.toFun y := by
  rcases y with ⟨b, p⟩ | ⟨a, q⟩ <;> simp [juxtWithFun, side₁]

/-- On a component of `T₂` the side-by-side map is the placed `T₂`. -/
theorem juxtWithFun_side₂ (y) :
    juxtWithFun T₁ T₂ F W (side₂ T₁ T₂ y) = placeRight T₁ F W (T₂.toFun y) := by
  rcases y with ⟨b, p⟩ | ⟨a, q⟩ <;> simp [juxtWithFun, side₂]

/-- The side-by-side map is continuous. -/
theorem continuous_juxtWithFun : Continuous (juxtWithFun T₁ T₂ F W) := by
  refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i => ?_,
    continuous_prod_of_discrete_left.2 fun j => ?_⟩
  · induction i using Fin.addCases with
    | left b =>
      simp only [Function.comp_def, juxtWithFun, Fin.addCases_left]
      exact T₁.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    | right b =>
      simp only [Function.comp_def, juxtWithFun, Fin.addCases_right]
      exact (contDiff_placeRight T₁ F W).continuous.comp (T₂.toFun.continuous.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  · induction j using Fin.addCases with
    | left a =>
      simp only [Function.comp_def, juxtWithFun, Fin.addCases_left]
      exact T₁.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    | right a =>
      simp only [Function.comp_def, juxtWithFun, Fin.addCases_right]
      exact (contDiff_placeRight T₁ F W).continuous.comp (T₂.toFun.continuous.comp
        (continuous_inr.comp (continuous_const.prodMk continuous_id)))

variable {T₁ T₂ F W}

/-- A point of `T₁` is never a point of the placed `T₂`: the separating curve lies between. -/
theorem toFun_ne_placeRight (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W) (hS₂ : StraightAt T₂ W)
    (hF : farShift T₁ T₂ ≤ F) (y) (y') : T₁.toFun y ≠ placeRight T₁ F W (T₂.toFun y') := by
  intro h
  have h1 := fst_lt_wSep T₁ T₂ hS₁ hW4 hF y
  have h2 := wSep_lt_wShift T₁ T₂ (F := F) hS₂ hW4 y'
  have hx : (T₁.toFun y).1 =
      (T₂.toFun y').1 + wShift T₁.source.length T₁.target.length F W (T₂.toFun y').2.2 :=
    congrArg Prod.fst h
  have hh : (T₁.toFun y).2.2 = (T₂.toFun y').2.2 := congrArg (fun q => q.2.2) h
  rw [hh] at h1
  linarith

/-- The side-by-side map is injective. -/
theorem juxtWithFun_injective (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W)
    (hS₂ : StraightAt T₂ W) (hF : farShift T₁ T₂ ≤ F) :
    Function.Injective (juxtWithFun T₁ T₂ F W) := by
  intro x x' h
  rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases side_cover T₁ T₂ x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
  · rw [juxtWithFun_side₁, juxtWithFun_side₁] at h
    rw [T₁.isEmbedding.injective h]
  · rw [juxtWithFun_side₁, juxtWithFun_side₂] at h
    exact (toFun_ne_placeRight hW4 hS₁ hS₂ hF y y' h).elim
  · rw [juxtWithFun_side₂, juxtWithFun_side₁] at h
    exact (toFun_ne_placeRight hW4 hS₁ hS₂ hF y' y h.symm).elim
  · rw [juxtWithFun_side₂, juxtWithFun_side₂] at h
    have h' := congrArg (unplaceRight T₁ F W) h
    rw [unplaceRight_placeRight, unplaceRight_placeRight] at h'
    rw [T₂.isEmbedding.injective h']

variable (T₁ T₂ F W)

/-- `T₁ ⊗ T₂` placed with the far shift `F` and the width `W`: the ribbon tangle `T₁` with the
tangle `T₂` moved to its right by `placeRight T₁ F W` (by the number of bottom, respectively top,
ends of `T₁` near the two planes, and by `F` in between). Both tangles are straight at the width
`W ≤ ¼`, and `F` is at least the far shift `farShift T₁ T₂` beyond both tangles. -/
def juxtWith (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W) (hS₂ : StraightAt T₂ W)
    (hF : farShift T₁ T₂ ≤ F) : RibbonTangle Lab where
  source := T₁.source ++ T₂.source
  target := T₁.target ++ T₂.target
  bands := T₁.bands + T₂.bands
  annuli := T₁.annuli + T₂.annuli
  toFun := ⟨juxtWithFun T₁ T₂ F W, continuous_juxtWithFun T₁ T₂ F W⟩
  isEmbedding := ((continuous_juxtWithFun T₁ T₂ F W).isClosedEmbedding
    (juxtWithFun_injective hW4 hS₁ hS₂ hF)).isEmbedding
  smooth_band i := by
    induction i using Fin.addCases with
    | left b =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₁.smooth_band b
      exact ⟨g, hg, fun t s => by
        rw [hgeq]; exact (juxtWithFun_side₁ T₁ T₂ F W (.inl (b, t, s))).symm, hinj⟩
    | right b =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₂.smooth_band b
      exact ⟨placeRight T₁ F W ∘ g, (contDiff_placeRight T₁ F W).comp hg, fun t s => by
        rw [Function.comp_apply, hgeq]
        exact (juxtWithFun_side₂ T₁ T₂ F W (.inl (b, t, s))).symm,
        fun t s => injective_fderiv_placeRight_comp T₁ F W hg (hinj t s)⟩
  smooth_annulus j := by
    induction j using Fin.addCases with
    | left a =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₁.smooth_annulus a
      exact ⟨g, hg, fun θ s => by
        rw [hgeq]; exact (juxtWithFun_side₁ T₁ T₂ F W (.inr (a, Circle.exp θ, s))).symm, hinj⟩
    | right a =>
      obtain ⟨g, hg, hgeq, hinj⟩ := T₂.smooth_annulus a
      exact ⟨placeRight T₁ F W ∘ g, (contDiff_placeRight T₁ F W).comp hg, fun θ s => by
        rw [Function.comp_apply, hgeq]
        exact (juxtWithFun_side₂ T₁ T₂ F W (.inr (a, Circle.exp θ, s))).symm,
        fun θ s => injective_fderiv_placeRight_comp T₁ F W hg (hinj θ s)⟩
  label := juxtLabel T₁ T₂
  slot := juxtSlot T₁ T₂
  slot_spec i e := by
    have hw := hS₁.1
    induction i using Fin.addCases with
    | left b =>
      rw [juxtSlot_castAdd]
      have hsp := T₁.slot_spec b e
      rcases hs : T₁.slot (b, e) with k | k
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.source ++ T₂.source)[(leftIdx (l₂ := T₂.source) k : ℕ)] = _
          rw [getElem_leftIdx]
          simpa [juxtLabel] using h1
        · exact (juxtWithFun_side₁ T₁ T₂ F W (.inl (b, _, s))).trans (h2 s)
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.target ++ T₂.target)[(leftIdx (l₂ := T₂.target) k : ℕ)] = _
          rw [getElem_leftIdx]
          simpa [juxtLabel] using h1
        · exact (juxtWithFun_side₁ T₁ T₂ F W (.inl (b, _, s))).trans (h2 s)
    | right b =>
      rw [juxtSlot_natAdd]
      have hsp := T₂.slot_spec b e
      rcases hs : T₂.slot (b, e) with k | k
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.source ++ T₂.source)[(rightIdx (l₁ := T₁.source) k : ℕ)] = _
          rw [getElem_rightIdx]
          simpa [juxtLabel] using h1
        · refine (juxtWithFun_side₂ T₁ T₂ F W (.inl (b, _, s))).trans ?_
          rw [h2 s, placeRight_ribbonEnd_low T₁ hw hW4 _ _ (by linarith)]
          rfl
      · simp only [hs] at hsp
        obtain ⟨h1, h2⟩ := hsp
        refine ⟨?_, fun s => ?_⟩
        · show (T₁.target ++ T₂.target)[(rightIdx (l₁ := T₁.target) k : ℕ)] = _
          rw [getElem_rightIdx]
          simpa [juxtLabel] using h1
        · refine (juxtWithFun_side₂ T₁ T₂ F W (.inl (b, _, s))).trans ?_
          rw [h2 s, placeRight_ribbonEnd_high T₁ hw hW4 _ _ (by linarith)]
          rfl
  mem_Icc x := by
    rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · show (juxtWithFun T₁ T₂ F W (side₁ T₁ T₂ y)).2.2 ∈ _
      rw [juxtWithFun_side₁]
      exact T₁.mem_Icc y
    · show (juxtWithFun T₁ T₂ F W (side₂ T₁ T₂ y)).2.2 ∈ _
      rw [juxtWithFun_side₂]
      exact T₂.mem_Icc y
  mem_Ioo x := by
    rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases T₁.mem_Ioo y with h | ⟨b, e, s, rfl⟩
      · left
        show (juxtWithFun T₁ T₂ F W (side₁ T₁ T₂ y)).2.2 ∈ _
        rw [juxtWithFun_side₁]
        exact h
      · exact Or.inr ⟨Fin.castAdd _ b, e, s, rfl⟩
    · rcases T₂.mem_Ioo y with h | ⟨b, e, s, rfl⟩
      · left
        show (juxtWithFun T₁ T₂ F W (side₂ T₁ T₂ y)).2.2 ∈ _
        rw [juxtWithFun_side₂]
        exact h
      · exact Or.inr ⟨Fin.natAdd _ b, e, s, rfl⟩
  straight := by
    have hw := hS₁.1
    have hS₁' := hS₁.mono (half_pos hw) (by linarith)
    have hS₂' := hS₂.mono (half_pos hw) (by linarith)
    refine ⟨W / 2, half_pos hw, fun i e t s hte => ?_, fun x hx => ?_⟩
    · induction i using Fin.addCases with
      | left b =>
        rw [juxtSlot_castAdd]
        have hb := hS₁.2.1 b e t s (by linarith)
        rcases hs : T₁.slot (b, e) with k | k
        · simp only [hs] at hb
          exact (juxtWithFun_side₁ T₁ T₂ F W (.inl (b, t, s))).trans hb
        · simp only [hs] at hb
          exact (juxtWithFun_side₁ T₁ T₂ F W (.inl (b, t, s))).trans hb
      | right b =>
        rw [juxtSlot_natAdd]
        have hb := hS₂.2.1 b e t s (by linarith)
        rcases hs : T₂.slot (b, e) with k | k
        · simp only [hs] at hb
          refine (juxtWithFun_side₂ T₁ T₂ F W (.inl (b, t, s))).trans ?_
          rw [hb, placeRight_ribbonEnd_low T₁ hw hW4 _ _ hte.le]
          rfl
        · simp only [hs] at hb
          refine (juxtWithFun_side₂ T₁ T₂ F W (.inl (b, t, s))).trans ?_
          rw [hb, placeRight_ribbonEnd_high T₁ hw hW4 _ _ (by linarith)]
          rfl
    · rcases side_cover T₁ T₂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · have hx' : (T₁.toFun y).2.2 < W / 2 ∨ 1 - W / 2 < (T₁.toFun y).2.2 := by
          have := juxtWithFun_side₁ T₁ T₂ F W y
          have hx'' : (juxtWithFun T₁ T₂ F W (side₁ T₁ T₂ y)).2.2 < W / 2 ∨
              1 - W / 2 < (juxtWithFun T₁ T₂ F W (side₁ T₁ T₂ y)).2.2 := hx
          rwa [this] at hx''
        obtain ⟨b, e, t, s, hte, rfl⟩ := hS₁'.2.2 y hx'
        exact ⟨Fin.castAdd _ b, e, t, s, hte, rfl⟩
      · have hx' : (T₂.toFun y).2.2 < W / 2 ∨ 1 - W / 2 < (T₂.toFun y).2.2 := by
          have := juxtWithFun_side₂ T₁ T₂ F W y
          have hx'' : (juxtWithFun T₁ T₂ F W (side₂ T₁ T₂ y)).2.2 < W / 2 ∨
              1 - W / 2 < (juxtWithFun T₁ T₂ F W (side₂ T₁ T₂ y)).2.2 := hx
          rw [this] at hx''
          exact hx''
        obtain ⟨b, e, t, s, hte, rfl⟩ := hS₂'.2.2 y hx'
        exact ⟨Fin.natAdd _ b, e, t, s, hte, rfl⟩

variable (hW4 : W ≤ 1 / 4) (hS₁ : StraightAt T₁ W) (hS₂ : StraightAt T₂ W)
  (hF : farShift T₁ T₂ ≤ F)

/-- The flags of the side-by-side tangle are those of `T₁` and the placed flags of `T₂`. -/
theorem flags_juxtWith :
    ⋃ c, (juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF).flagsOf c =
      (flagMap (fun p => (p.1, p.2.1, p.2.2)) '' ⋃ c, T₁.flagsOf c) ∪
        (flagMap (fun p => (p.1 + wShift T₁.source.length T₁.target.length F W p.2.2, p.2.1,
          p.2.2)) '' ⋃ c, T₂.flagsOf c) := by
  ext q
  constructor
  · intro hq
    obtain ⟨c', hc'⟩ := mem_iUnion.1 hq
    obtain ⟨γ', hγ', rfl⟩ := hc'
    rcases forward_cover T₁ T₂ hγ' with ⟨c, γ, hγ, rfl, rfl⟩ | ⟨c, γ, hγ, rfl, rfl⟩
    · refine Or.inl ⟨(T₁.toFun ∘ γ, T₁.label c), mem_iUnion.2 ⟨c, γ, hγ, rfl⟩, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_castAdd T₁ T₂ c).symm
      exact (juxtWithFun_side₁ T₁ T₂ F W (γ u)).symm
    · refine Or.inr ⟨(T₂.toFun ∘ γ, T₂.label c), mem_iUnion.2 ⟨c, γ, hγ, rfl⟩, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_natAdd T₁ T₂ c).symm
      exact (juxtWithFun_side₂ T₁ T₂ F W (γ u)).symm
  · rintro (⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₁
      refine mem_iUnion.2 ⟨Sum.map (Fin.castAdd T₂.bands) (Fin.castAdd T₂.annuli) c,
        side₁ T₁ T₂ ∘ γ, side₁_forward T₁ T₂ hγ, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_castAdd T₁ T₂ c).symm
      exact (juxtWithFun_side₁ T₁ T₂ F W (γ u)).symm
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₁
      refine mem_iUnion.2 ⟨Sum.map (Fin.natAdd T₁.bands) (Fin.natAdd T₁.annuli) c,
        side₂ T₁ T₂ ∘ γ, side₂_forward T₁ T₂ hγ, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_natAdd T₁ T₂ c).symm
      exact (juxtWithFun_side₂ T₁ T₂ F W (γ u)).symm

/-- `juxtWith T₁ T₂ F W` places `T₁` and `T₂` side by side: `f₁ (x, h) = x`,
`f₂ (x, h) = x + c h`, separated by the curve `wSep`. -/
theorem isJuxtaposition_juxtWith :
    T₁.IsJuxtaposition T₂ (juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF) := by
  refine ⟨fun p => p.1, fun p => p.1 + wShift T₁.source.length T₁.target.length F W p.2,
    ⟨wSep T₁.source.length T₁.target.length F W (fstBound T₂), continuous_wSep _ _ _ _ _⟩,
    contDiff_fst, contDiff_fst.add ((contDiff_wShift _ _ F W).comp contDiff_snd),
    fun p => ?_, fun p => ?_, fun x => fst_lt_wSep T₁ T₂ hS₁ hW4 hF x,
    fun x => wSep_lt_wShift T₁ T₂ hS₂ hW4 x, ?_⟩
  · have h : fderiv ℝ (fun p : ℝ × ℝ => p.1) p = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst (p := p)).fderiv
    rw [h]
    simp
  · have hc := ((differentiable_of_top
      (contDiff_wShift T₁.source.length T₁.target.length F W)) p.2).hasDerivAt
    have h := (hasFDerivAt_fst (p := p)).add
      (hc.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    have h' : fderiv ℝ (fun p : ℝ × ℝ => p.1 + wShift T₁.source.length T₁.target.length F W p.2)
        p = _ := h.fderiv
    rw [h']
    simp
  · have hFl := flags_juxtWith T₁ T₂ F W hW4 hS₁ hS₂ hF
    exact isAssembledFrom_of_subset' hFl.ge hFl.le

end TangleStacking
