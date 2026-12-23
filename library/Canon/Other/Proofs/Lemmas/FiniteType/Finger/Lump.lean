import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Drawing

/-!
# The lump left by a finger with one crossing

A finger that turns at the two ends of a single crossing is a small knotless lump. It is
straightened through embedded curves: first it is lifted, so that its parts lie in separate
depths, then its height is made monotone, and last the graph is flattened.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon.BraidWord.Finger

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A curve that differs from the vertical line only in a zone of heights about `1 / 2`. -/
structure IsLump (Λ : ℝ → V) : Prop where
  contDiff : ContDiff ℝ ∞ Λ
  deriv_ne_zero : ∀ t, deriv Λ t ≠ 0
  injective : InjOn Λ (Icc 0 1)
  outside : ∀ t ∉ Ioo (0 : ℝ) 1, Λ t = !₂[0, 0, t]
  mem : ∀ t ∈ Icc (0 : ℝ) 1, Λ t 2 ∈ Icc (0 : ℝ) 1
  bounds : ∀ t, Λ t 0 ∈ Icc (0 : ℝ) 2 ∧ |Λ t 1| ≤ 1
  zone : ∀ t, Λ t 0 ≠ 0 ∨ Λ t 1 ≠ 0 → Λ t 2 ∈ Icc (2 / 5 : ℝ) (3 / 5)

/-- How far the crossing has carried a strand sideways at a height. -/
def crossing (h : ℝ) : ℝ := smoothTransition (2 - 3 * h)

/-- How far the crossing has pushed a strand in depth at a height. -/
def crossingDepth (h : ℝ) : ℝ := layerBump (2 - 3 * h) / 2

/-- The sideways position along the lump. -/
def lumpX (t : ℝ) : ℝ :=
  (1 - crossing (height t)) + capWeight t * (2 - (1 - crossing (height t))) +
    cupWeight t * (crossing (height t) - 2)

/-- The depth along the lump. -/
def lumpY (t : ℝ) : ℝ := (capWeight t + cupWeight t - 1) * crossingDepth (height t)

/-- The lump, lifted by `α` and with its height taken towards the parameter by `β`. -/
def lump (α β t : ℝ) : V :=
  !₂[lumpX t, lumpY t + α * lift t, shrink (1 / 6) ((1 - β) * height t + β * t)]

/-- The lifted graph, flattened by `r`. -/
def flatLump (r t : ℝ) : V :=
  !₂[(1 - r) * lumpX t, (1 - r) * (lumpY t + lift t), shrink (1 / 6) t]

lemma crossing_mem (h : ℝ) : crossing h ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma crossing_of_ge {h : ℝ} (hh : 2 / 3 ≤ h) : crossing h = 0 ∧ crossingDepth h = 0 :=
  ⟨smoothTransition.zero_of_nonpos (by linarith),
    by simp [crossingDepth, layerBump_outside (Or.inl (by linarith : 2 - 3 * h ≤ 0))]⟩

lemma crossing_of_le {h : ℝ} (hh : h ≤ 1 / 3) : crossing h = 1 ∧ crossingDepth h = 0 :=
  ⟨smoothTransition.one_of_one_le (by linarith),
    by simp [crossingDepth, layerBump_outside (Or.inr (by linarith : 1 ≤ 2 - 3 * h))]⟩

lemma crossingDepth_mem (h : ℝ) : crossingDepth h ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨h₀, h₁⟩ := layerBump_mem (2 - 3 * h)
  constructor <;> simp only [crossingDepth] <;> linarith

lemma contDiff_crossing : ContDiff ℝ ∞ crossing ∧ ContDiff ℝ ∞ crossingDepth :=
  ⟨smoothTransition.contDiff.comp (by fun_prop),
    (Layer.contDiff_layerBump.comp (by fun_prop)).div_const 2⟩

lemma contDiff_lumpX : ContDiff ℝ ∞ lumpX := by
  have h := contDiff_crossing.1.comp contDiff_height
  exact ((contDiff_const.sub h).add (contDiff_capWeight.mul
    (contDiff_const.sub (contDiff_const.sub h)))).add (contDiff_cupWeight.mul (h.sub contDiff_const))

lemma contDiff_lumpY : ContDiff ℝ ∞ lumpY :=
  ((contDiff_capWeight.add contDiff_cupWeight).sub contDiff_const).mul
    (contDiff_crossing.2.comp contDiff_height)

variable {t : ℝ}

lemma lump_first (h : t ≤ 7 / 24) : lumpX t = 1 - crossing (height t) ∧
    lumpY t = -crossingDepth (height t) := by
  simp [lumpX, lumpY, capWeight, cupWeight,
    window_of_le (by norm_num : (7 / 24 : ℝ) < 3 / 8) h,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.trans (by norm_num))]

lemma lump_middle (h : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) : lumpX t = 2 ∧ lumpY t = 0 := by
  simp [lumpX, lumpY, capWeight, cupWeight,
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) h.1,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) h.2]

lemma lump_last (h : 17 / 24 ≤ t) : lumpX t = crossing (height t) ∧
    lumpY t = crossingDepth (height t) := by
  simp [lumpX, lumpY, capWeight, cupWeight,
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (by linarith : (3 / 8 : ℝ) ≤ t),
    window_of_ge (by norm_num : (5 / 8 : ℝ) < 17 / 24) h]

lemma lump_cap (h : t ∈ Icc (7 / 24 : ℝ) (3 / 8)) :
    lumpX t = 1 + capWeight t ∧ lumpY t = 0 := by
  obtain ⟨hc, hd⟩ := crossing_of_ge (le_trans (by norm_num) (height_cap_mem h).1)
  simp [lumpX, lumpY, cupWeight, hc, hd,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.2.trans (by norm_num))]
  ring

lemma lump_cup (h : t ∈ Icc (5 / 8 : ℝ) (17 / 24)) :
    lumpX t = 2 - cupWeight t ∧ lumpY t = 0 := by
  obtain ⟨hc, hd⟩ := crossing_of_le (le_trans (height_cup_mem h).2 (by norm_num))
  simp [lumpX, lumpY, capWeight, hc, hd,
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (le_trans (by norm_num) h.1)]
  ring

/-- Away from the ends of the unit interval the height lies in the band. -/
lemma height_mem_band' (h : t ∈ Icc (1 / 16 : ℝ) (15 / 16)) :
    height t ∈ Icc (1 / 16 : ℝ) (15 / 16) := by
  rcases le_or_gt t (7 / 24) with h₁ | h₁
  · rw [height_first h₁, window_of_ge (by norm_num) h.1]
    constructor <;> linarith [h.1]
  rcases le_or_gt (17 / 24) t with h₂ | h₂
  · rw [height_last h₂, window_of_le (by norm_num) h.2]
    constructor <;> linarith [h.2]
  · exact height_mem_band ⟨h₁.le, h₂.le⟩

/-- Near the ends of the unit interval the finger is past the crossing. -/
lemma height_tail (h : t ∉ Ioo (1 / 16 : ℝ) (15 / 16)) :
    t ≤ 1 / 16 ∧ height t ≤ 5 / 32 ∨ 15 / 16 ≤ t ∧ 27 / 32 ≤ height t := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · refine Or.inl ⟨h, ?_⟩
    have := strictMonoOn_height_first.monotoneOn (mem_Iic.2 (h.trans (by norm_num)))
      (mem_Iic.2 (by norm_num : (1 / 16 : ℝ) ≤ 7 / 24)) h
    rw [height_first (by norm_num : (1 / 16 : ℝ) ≤ 7 / 24),
      window_of_ge (by norm_num) le_rfl] at this
    linarith
  · refine Or.inr ⟨h, ?_⟩
    have := strictMonoOn_height_last.monotoneOn (mem_Ici.2 (by norm_num : (17 / 24 : ℝ) ≤ 15 / 16))
      (mem_Ici.2 (le_trans (by norm_num) h)) h
    rw [height_last (by norm_num : (17 / 24 : ℝ) ≤ 15 / 16),
      window_of_le (by norm_num) le_rfl] at this
    linarith

lemma lump_tail (h : t ∉ Ioo (1 / 16 : ℝ) (15 / 16)) :
    lumpX t = 0 ∧ lumpY t = 0 ∧ lift t = 0 := by
  refine ⟨?_, ?_, lift_of_notMem h⟩ <;> rcases height_tail h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  all_goals
    first
      | (obtain ⟨hc, hd⟩ := crossing_of_le (h₂.trans (by norm_num : (5 / 32 : ℝ) ≤ 1 / 3))
         obtain ⟨ex, ey⟩ := lump_first (h₁.trans (by norm_num : (1 / 16 : ℝ) ≤ 7 / 24))
         simp [ex, ey, hc, hd])
      | (obtain ⟨hc, hd⟩ := crossing_of_ge (le_trans (by norm_num : (2 / 3 : ℝ) ≤ 27 / 32) h₂)
         obtain ⟨ex, ey⟩ := lump_last (le_trans (by norm_num : (17 / 24 : ℝ) ≤ 15 / 16) h₁)
         simp [ex, ey, hc, hd])

lemma lumpX_mem (t : ℝ) : lumpX t ∈ Icc (0 : ℝ) 2 ∧ |lumpY t| ≤ 1 / 2 := by
  obtain ⟨c₀, c₁⟩ := crossing_mem (height t)
  obtain ⟨d₀, d₁⟩ := crossingDepth_mem (height t)
  rcases le_or_gt t (7 / 24) with h | h
  · simp only [lump_first h, abs_neg, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt t (3 / 8) with h' | h'
  · obtain ⟨w₀, w₁⟩ := window_mem (7 / 24) (3 / 8) t
    simp only [lump_cap ⟨h.le, h'⟩, capWeight, mem_Icc, abs_zero]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  rcases le_or_gt t (5 / 8) with h'' | h''
  · simp [lump_middle ⟨h'.le, h''⟩]
  rcases le_or_gt t (17 / 24) with h₃ | h₃
  · obtain ⟨w₀, w₁⟩ := window_mem (5 / 8) (17 / 24) t
    simp only [lump_cup ⟨h''.le, h₃⟩, cupWeight, mem_Icc, abs_zero]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  · simp only [lump_last h₃.le, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma contDiff_lump : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => lump q.1 q.2.1 q.2.2 := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [lump]
  · exact contDiff_lumpX.comp h₁
  · exact (contDiff_lumpY.comp h₁).add (contDiff_fst.mul (contDiff_lift.comp h₁))
  · exact contDiff_shrink.comp (contDiff_const.prodMk
      (((contDiff_const.sub h₂).mul (contDiff_height.comp h₁)).add (h₂.mul h₁)))

lemma contDiff_flatLump : ContDiff ℝ ∞ fun q : ℝ × ℝ => flatLump q.1 q.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [flatLump]
  · exact (contDiff_const.sub contDiff_fst).mul (contDiff_lumpX.comp contDiff_snd)
  · exact (contDiff_const.sub contDiff_fst).mul
      ((contDiff_lumpY.comp contDiff_snd).add (contDiff_lift.comp contDiff_snd))
  · exact contDiff_shrink.comp (contDiff_const.prodMk contDiff_snd)

lemma shrink_band_zone {z : ℝ} (h : z ∈ Icc (1 / 16 : ℝ) (15 / 16)) :
    shrink (1 / 6) z ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
  rw [shrink_of_mem _ h]
  constructor <;> linarith [h.1, h.2]

/-- Lifting first and then making the height monotone keeps the lump embedded. -/
theorem isLump_lump {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (h : β = 0 ∨ α = 1) : IsLump (lump α β) := by
  have hsm : ContDiff ℝ ∞ (lump α β) :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ => lump q.1 q.2.1 q.2.2) (f := fun t => (α, β, t))
      contDiff_lump (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hshrink := shrink_strictMono (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)
  set Z : ℝ → ℝ := fun t => (1 - β) * height t + β * t with hZ
  have hmix : ∀ {x y x' y' : ℝ}, x < y → x' < y' →
      (1 - β) * x + β * x' < (1 - β) * y + β * y' := fun hxy hxy' => by
    rcases hβ.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [hβ.2]))
        (mul_lt_mul_of_pos_left hxy' h0)
  have hP : StrictMonoOn Z (Iic (7 / 24)) := fun s hs t ht hst =>
    hmix (strictMonoOn_height_first hs ht hst) hst
  have hR : StrictMonoOn Z (Ici (17 / 24)) := fun s hs t ht hst =>
    hmix (strictMonoOn_height_last hs ht hst) hst
  refine
    { contDiff := hsm
      deriv_ne_zero := fun t h0 => ?_
      injective := fun s _ t _ e => ?_
      outside := fun t ht => ?_
      mem := fun t ht => ?_
      bounds := fun t => ?_
      zone := fun t ht => ?_ }
  · have hcomp : ∀ i : Fin 3, HasDerivAt (fun s => lump α β s i) 0 t := fun i => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
          (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt : HasDerivAt (lump α β) (0 : V) t)
    have hzd : HasDerivAt (fun s => shrink (1 / 6) (Z s))
        (deriv (shrink (1 / 6)) (Z t) * ((1 - β) * deriv height t + β * 1)) t :=
      ((contDiff_shrink.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        (Z t)).hasDerivAt.comp t
          (((contDiff_height.differentiable (by simp) t).hasDerivAt.const_mul (1 - β)).add
            ((hasDerivAt_id' t).const_mul β))
    have hz0 := hzd.unique (by simpa [lump, hZ] using hcomp 2)
    rcases mul_eq_zero.1 hz0 with hz | hz
    · exact (deriv_shrink_pos (by norm_num) (by norm_num) _).ne' hz
    obtain ⟨d₁, d₂, d₃⟩ := deriv_height t
    rcases le_or_gt t (7 / 24) with h₁ | h₁
    · nlinarith [d₁ h₁, hβ.1, hβ.2]
    rcases le_or_gt (17 / 24) t with h₄ | h₄
    · nlinarith [d₃ h₄, hβ.1, hβ.2]
    rcases lt_or_ge t (3 / 8) with h₂ | h₂
    · have hev : (fun s => lump α β s 0) =ᶠ[𝓝 t] fun s => 1 + capWeight s := by
        filter_upwards [Ioo_mem_nhds h₁ h₂] with u hu
        simp [lump, lump_cap ⟨hu.1.le, hu.2.le⟩]
      exact (deriv_window_pos (by norm_num) ⟨h₁, h₂⟩).ne'
        (((hcomp 0).congr_of_eventuallyEq hev.symm).unique
          ((hasDerivAt_window _ _ t).const_add 1)).symm
    rcases le_or_gt t (5 / 8) with h₃ | h₃
    · rw [d₂ ⟨h₂, h₃⟩] at hz
      rcases h with h | h
      · rw [h] at hz; norm_num at hz
      · have hy : HasDerivAt lumpY 0 t := by
          refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
          filter_upwards [Ioo_mem_nhds h₁ h₄] with u hu
          rcases le_or_gt u (3 / 8) with g | g
          · exact (lump_cap ⟨hu.1.le, g⟩).2
          rcases le_or_gt u (5 / 8) with g' | g'
          · exact (lump_middle ⟨g.le, g'⟩).2
          · exact (lump_cup ⟨g'.le, hu.2.le⟩).2
        have hl : HasDerivAt lift 1 t := by
          refine ((hasDerivAt_id' t).sub_const (1 / 2)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (show (1 / 8 : ℝ) < t by linarith)
            (show t < (7 / 8 : ℝ) by linarith)] with u hu
          exact lift_middle ⟨hu.1.le, hu.2.le⟩
        have hsum : HasDerivAt (fun s => lump α β s 1) (0 + 1) t := by
          simpa [lump, h, Pi.add_def] using hy.add hl
        linarith [(hcomp 1).unique hsum]
    · have hev : (fun s => lump α β s 0) =ᶠ[𝓝 t] fun s => 2 - cupWeight s := by
        filter_upwards [Ioo_mem_nhds h₃ h₄] with u hu
        simp [lump, lump_cup ⟨hu.1.le, hu.2.le⟩]
      exact neg_ne_zero.2 (deriv_window_pos (by norm_num) ⟨h₃, h₄⟩).ne'
        (((hcomp 0).congr_of_eventuallyEq hev.symm).unique
          ((hasDerivAt_window _ _ t).const_sub 2)).symm
  · have ex : lumpX s = lumpX t := by simpa [lump] using congrArg (fun v : V => v 0) e
    have ey : lumpY s + α * lift s = lumpY t + α * lift t := by
      simpa [lump] using congrArg (fun v : V => v 1) e
    have ez : Z s = Z t := hshrink.injective (by simpa [lump, hZ] using congrArg (fun v : V => v 2) e)
    have hβ0 : β = 0 → height s = height t := fun hb => by simpa [hZ, hb] using ez
    -- a part beside the middle one and a part on a side have different positions
    have hside : ∀ {u : ℝ}, u ≤ 7 / 24 ∨ 17 / 24 ≤ u → lumpX u ≤ 1 := fun {u} hu => by
      obtain ⟨c₀, c₁⟩ := crossing_mem (height u)
      rcases hu with hu | hu
      · rw [(lump_first hu).1]; linarith
      · rw [(lump_last hu).1]; exact c₁
    -- the two sides differ
    have hPR : ∀ {u v : ℝ}, u ≤ 7 / 24 → 17 / 24 ≤ v → lumpX u = lumpX v →
        lumpY u + α * lift u = lumpY v + α * lift v → Z u = Z v →
        (β = 0 → height u = height v) → False := by
      intro u v hu hv hx hy hz hb
      obtain ⟨xu, yu⟩ := lump_first hu
      obtain ⟨xv, yv⟩ := lump_last hv
      have du := (crossingDepth_mem (height u)).1
      have dv := (crossingDepth_mem (height v)).1
      have lu := lift_nonpos (t := u) (by linarith)
      have lv := lift_nonneg (t := v) (by linarith)
      rw [yu, yv] at hy
      have zu : crossingDepth (height u) = 0 := by
        nlinarith [mul_nonneg hα.1 lv, mul_nonpos_of_nonneg_of_nonpos hα.1 lu]
      rcases h with h | h
      · rw [xu, xv, ← hb h] at hx
        have hc := Layer.smoothTransition_eq_half (u := 2 - 3 * height u)
          (show crossing (height u) = 1 / 2 by linarith)
        rw [crossingDepth, hc] at zu
        norm_num [layerBump] at zu
      · subst h
        have zl : lift u = 0 ∧ lift v = 0 := by constructor <;> linarith
        have tu := (lift_eq_zero zl.1).resolve_right (by linarith)
        have tv := (lift_eq_zero zl.2).resolve_right (by linarith)
        rcases height_tail tu with ⟨au, bu⟩ | ⟨au, -⟩
        · rcases height_tail tv with ⟨av, -⟩ | ⟨av, bv⟩
          · linarith
          · simp only [hZ] at hz
            nlinarith [hβ.1, hβ.2]
        · linarith
    rcases le_or_gt s (7 / 24) with s₁ | s₁ <;> rcases le_or_gt t (7 / 24) with t₁ | t₁
    · exact hP.injOn s₁ t₁ ez
    · rcases le_or_gt (17 / 24) t with t₄ | t₄
      · exact (hPR s₁ t₄ ex ey ez hβ0).elim
      · exfalso
        have := hside (Or.inl s₁)
        rcases lt_or_ge t (3 / 8) with t₂ | t₂
        · rw [ex, (lump_cap ⟨t₁.le, t₂.le⟩).1] at this
          linarith [(show capWeight t ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨t₁, t₂⟩).1]
        rcases le_or_gt t (5 / 8) with t₃ | t₃
        · rw [ex, (lump_middle ⟨t₂, t₃⟩).1] at this; linarith
        · rw [ex, (lump_cup ⟨t₃.le, t₄.le⟩).1] at this
          linarith [(show cupWeight t ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨t₃, t₄⟩).2]
    · rcases le_or_gt (17 / 24) s with s₄ | s₄
      · exact (hPR t₁ s₄ ex.symm ey.symm ez.symm fun hb => (hβ0 hb).symm).elim
      · exfalso
        have := hside (Or.inl t₁)
        rcases lt_or_ge s (3 / 8) with s₂ | s₂
        · rw [← ex, (lump_cap ⟨s₁.le, s₂.le⟩).1] at this
          linarith [(show capWeight s ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨s₁, s₂⟩).1]
        rcases le_or_gt s (5 / 8) with s₃ | s₃
        · rw [← ex, (lump_middle ⟨s₂, s₃⟩).1] at this; linarith
        · rw [← ex, (lump_cup ⟨s₃.le, s₄.le⟩).1] at this
          linarith [(show cupWeight s ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨s₃, s₄⟩).2]
    · -- both parameters are past the first part
      have hmid : ∀ {u : ℝ}, 7 / 24 < u → u < 17 / 24 → 1 < lumpX u ∧ lumpY u = 0 := by
        intro u u₁ u₄
        rcases lt_or_ge u (3 / 8) with u₂ | u₂
        · exact ⟨by rw [(lump_cap ⟨u₁.le, u₂.le⟩).1]
                    linarith [(show capWeight u ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨u₁, u₂⟩).1],
            (lump_cap ⟨u₁.le, u₂.le⟩).2⟩
        rcases le_or_gt u (5 / 8) with u₃ | u₃
        · exact ⟨by rw [(lump_middle ⟨u₂, u₃⟩).1]; norm_num, (lump_middle ⟨u₂, u₃⟩).2⟩
        · exact ⟨by rw [(lump_cup ⟨u₃.le, u₄.le⟩).1]
                    linarith [(show cupWeight u ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨u₃, u₄⟩).2],
            (lump_cup ⟨u₃.le, u₄.le⟩).2⟩
      rcases le_or_gt (17 / 24) s with s₄ | s₄ <;> rcases le_or_gt (17 / 24) t with t₄ | t₄
      · exact hR.injOn s₄ t₄ ez
      · exact absurd (hside (Or.inr s₄)) (by linarith [(hmid t₁ t₄).1])
      · exact absurd (hside (Or.inr t₄)) (by linarith [(hmid s₁ s₄).1])
      rcases h with hb | ha
      · -- with the height of the finger
        have eh := hβ0 hb
        rcases lt_or_ge s (3 / 8) with s₂ | s₂ <;> rcases lt_or_ge t (3 / 8) with t₂ | t₂
        · rw [(lump_cap ⟨s₁.le, s₂.le⟩).1, (lump_cap ⟨t₁.le, t₂.le⟩).1] at ex
          exact (window_strictMonoOn (by norm_num : (7 / 24 : ℝ) < 3 / 8)).injOn
            ⟨s₁.le, s₂.le⟩ ⟨t₁.le, t₂.le⟩ (by simpa [capWeight] using ex)
        · exfalso
          rcases le_or_gt t (5 / 8) with t₃ | t₃
          · rw [(lump_cap ⟨s₁.le, s₂.le⟩).1, (lump_middle ⟨t₂, t₃⟩).1] at ex
            linarith [(show capWeight s ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨s₁, s₂⟩).2]
          · linarith [(height_cap_mem ⟨s₁.le, s₂.le⟩).1, (height_cup_mem ⟨t₃.le, t₄.le⟩).2]
        · exfalso
          rcases le_or_gt s (5 / 8) with s₃ | s₃
          · rw [(lump_middle ⟨s₂, s₃⟩).1, (lump_cap ⟨t₁.le, t₂.le⟩).1] at ex
            linarith [(show capWeight t ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨t₁, t₂⟩).2]
          · linarith [(height_cup_mem ⟨s₃.le, s₄.le⟩).2, (height_cap_mem ⟨t₁.le, t₂.le⟩).1]
        · rcases le_or_gt s (5 / 8) with s₃ | s₃ <;> rcases le_or_gt t (5 / 8) with t₃ | t₃
          · rw [height_middle ⟨s₂, s₃⟩, height_middle ⟨t₂, t₃⟩] at eh
            linarith
          · rw [(lump_middle ⟨s₂, s₃⟩).1, (lump_cup ⟨t₃.le, t₄.le⟩).1] at ex
            linarith [(show cupWeight t ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨t₃, t₄⟩).1]
          · rw [(lump_middle ⟨t₂, t₃⟩).1, (lump_cup ⟨s₃.le, s₄.le⟩).1] at ex
            linarith [(show cupWeight s ∈ Ioo (0 : ℝ) 1 from window_mem_Ioo (by norm_num) ⟨s₃, s₄⟩).1]
          · rw [(lump_cup ⟨s₃.le, s₄.le⟩).1, (lump_cup ⟨t₃.le, t₄.le⟩).1] at ex
            exact (window_strictMonoOn (by norm_num : (5 / 8 : ℝ) < 17 / 24)).injOn
              ⟨s₃.le, s₄.le⟩ ⟨t₃.le, t₄.le⟩ (by simpa [cupWeight] using ex)
      · -- lifted
        rw [(hmid s₁ s₄).2, (hmid t₁ t₄).2, ha, lift_middle ⟨by linarith, by linarith⟩,
          lift_middle ⟨by linarith, by linarith⟩] at ey
        linarith
  · have hm : t ∉ Ioo (1 / 16 : ℝ) (15 / 16) :=
      fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    obtain ⟨ex, ey, el⟩ := lump_tail hm
    rw [lump, ex, ey, el, height_of_notMem ht,
      show (1 - β) * t + β * t = t by ring, shrink_of_notMem _ ht, mul_zero, add_zero]
  · have hh := height_mem ht
    have hz : Z t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> simp only [hZ] <;> nlinarith [hβ.1, hβ.2, hh.1, hh.2, ht.1, ht.2]
    simpa [lump, hZ] using shrink_mem (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) hz
  · obtain ⟨hx, hy⟩ := lumpX_mem t
    refine ⟨by simpa [lump] using hx, ?_⟩
    have hl : |α * lift t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hα.1]
      nlinarith [lift_abs_le t, abs_nonneg (lift t), hα.2, hα.1]
    simpa [lump] using (abs_add_le _ _).trans (by linarith)
  · have hm : t ∈ Ioo (1 / 16 : ℝ) (15 / 16) := by
      by_contra hm
      obtain ⟨ex, ey, el⟩ := lump_tail hm
      simp [lump, ex, ey, el] at ht
    have hh := height_mem_band' ⟨hm.1.le, hm.2.le⟩
    have hz : Z t ∈ Icc (1 / 16 : ℝ) (15 / 16) := by
      constructor <;> simp only [hZ] <;>
        nlinarith [hβ.1, hβ.2, hh.1, hh.2, hm.1, hm.2]
    simpa [lump, hZ] using shrink_band_zone hz

/-- The flattened graphs are lumps. -/
theorem isLump_flatLump {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : IsLump (flatLump r) := by
  have hmono := shrink_strictMono (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)
  have hsm : ContDiff ℝ ∞ (flatLump r) :=
    contDiff_flatLump.comp ((contDiff_const (c := r)).prodMk contDiff_id)
  refine
    { contDiff := hsm
      deriv_ne_zero := fun t h0 => ?_
      injective := fun s _ t _ e =>
        hmono.injective (by simpa [flatLump] using congrArg (fun v : V => v 2) e)
      outside := fun t ht => ?_
      mem := fun t ht => by
        simpa [flatLump] using shrink_mem (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) ht
      bounds := fun t => ?_
      zone := fun t ht => ?_ }
  · have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt : HasDerivAt (flatLump r) (0 : V) t)
    have hz : HasDerivAt (shrink (1 / 6)) 0 t := by
      simpa [Function.comp_def, flatLump] using h
    exact (deriv_shrink_pos (by norm_num) (by norm_num) t).ne' hz.deriv
  · have hm : t ∉ Ioo (1 / 16 : ℝ) (15 / 16) :=
      fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    obtain ⟨ex, ey, el⟩ := lump_tail hm
    rw [flatLump, ex, ey, el, shrink_of_notMem _ ht]
    simp
  · obtain ⟨⟨x₀, x₁⟩, hy⟩ := lumpX_mem t
    have hs : |lumpY t + lift t| ≤ 1 := (abs_add_le _ _).trans (by linarith [lift_abs_le t])
    refine ⟨⟨by simpa [flatLump] using mul_nonneg (by linarith [hr.2] : 0 ≤ 1 - r) x₀, ?_⟩, ?_⟩
    · simp [flatLump]
      nlinarith [hr.1, hr.2]
    · simp only [flatLump, Matrix.cons_val, abs_mul]
      rw [abs_of_nonneg (by linarith [hr.2] : 0 ≤ 1 - r)]
      nlinarith [abs_nonneg (lumpY t + lift t), hr.1, hr.2]
  · have hm : t ∈ Ioo (1 / 16 : ℝ) (15 / 16) := by
      by_contra hm
      obtain ⟨ex, ey, el⟩ := lump_tail hm
      simp [flatLump, ex, ey, el] at ht
    simpa [flatLump] using shrink_band_zone ⟨hm.1.le, hm.2.le⟩

/-- The shrunk vertical line is a lump. -/
theorem isLump_line {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    IsLump fun t => (!₂[0, 0, shrink k t] : V) := by
  have hsm : ContDiff ℝ ∞ fun t => (!₂[0, 0, shrink k t] : V) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    exacts [contDiff_const, contDiff_const,
      contDiff_shrink.comp (contDiff_const.prodMk contDiff_id)]
  refine
    { contDiff := hsm
      deriv_ne_zero := fun t h0 => ?_
      injective := fun s _ t _ e =>
        (shrink_strictMono hk hk1).injective (by simpa using congrArg (fun v : V => v 2) e)
      outside := fun t ht => by rw [shrink_of_notMem k ht]
      mem := fun t ht => by simpa using shrink_mem hk hk1 ht
      bounds := fun t => by simp
      zone := fun t ht => by simp at ht }
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt :
      HasDerivAt (fun t => (!₂[0, 0, shrink k t] : V)) (0 : V) t)
  have hz : HasDerivAt (shrink k) 0 t := by simpa [Function.comp_def] using h
  exact (deriv_shrink_pos hk hk1 t).ne' hz.deriv

end Canon.BraidWord.Finger
