import Canon.Models.BridgeTrefoil.Statement

noncomputable section

open Function Set Real Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- The clamp of a real number to `[-1, 1]`. -/
def clampOne (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The clamp is continuous. -/
theorem continuous_clampOne : Continuous clampOne :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The clamp lies in `[-1, 1]`. -/
theorem abs_clampOne_le (t : ℝ) : |clampOne t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamp of a number at least `1` is `1`. -/
theorem clampOne_of_one_le {t : ℝ} (h : 1 ≤ t) : clampOne t = 1 := by
  rw [clampOne, min_eq_left h]
  norm_num

/-- The clamp of a number at most `-1` is `-1`. -/
theorem clampOne_of_le_neg_one {t : ℝ} (h : t ≤ -1) : clampOne t = -1 := by
  rw [clampOne, min_eq_right (by linarith), max_eq_left h]

/-- The clamp of a number in `[-1, 1]` is the number. -/
theorem clampOne_of_mem {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : clampOne t = t := by
  rw [clampOne, min_eq_right h2, max_eq_right h1]

/-- The level stretch `x ↦ x + (S - W) · clamp (x / W)`. -/
def stretch (W S x : ℝ) : ℝ := x + (S - W) * clampOne (x / W)

/-- The inverse level stretch `y ↦ y - (S - W) · clamp (y / S)`. -/
def unstretch (W S y : ℝ) : ℝ := y - (S - W) * clampOne (y / S)

/-- The inverse stretch undoes the stretch, where both widths vanish or `0 < W ≤ S`. -/
theorem unstretch_stretch {W S : ℝ} (h : (W = 0 ∧ S = 0) ∨ (0 < W ∧ W ≤ S)) (x : ℝ) :
    unstretch W S (stretch W S x) = x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hW, hWS⟩
  · simp [stretch, unstretch]
  have hS : 0 < S := hW.trans_le hWS
  rcases le_total W x with hx | hx
  · have c1 : clampOne (x / W) = 1 := clampOne_of_one_le ((le_div_iff₀ hW).2 (by linarith))
    have c2 : clampOne ((x + (S - W) * 1) / S) = 1 :=
      clampOne_of_one_le ((le_div_iff₀ hS).2 (by linarith))
    simp only [stretch, unstretch, c1, c2]
    ring
  rcases le_total x (-W) with hx' | hx'
  · have c1 : clampOne (x / W) = -1 :=
      clampOne_of_le_neg_one ((div_le_iff₀ hW).2 (by linarith))
    have c2 : clampOne ((x + (S - W) * -1) / S) = -1 :=
      clampOne_of_le_neg_one ((div_le_iff₀ hS).2 (by linarith))
    simp only [stretch, unstretch, c1, c2]
    ring
  · have m1 : -1 ≤ x / W := (le_div_iff₀ hW).2 (by linarith)
    have m2 : x / W ≤ 1 := (div_le_iff₀ hW).2 (by linarith)
    have c1 : clampOne (x / W) = x / W := clampOne_of_mem m1 m2
    have e : (x + (S - W) * (x / W)) / S = x / W := by
      field_simp
      ring
    simp only [stretch, unstretch, c1, e]
    ring

/-- The stretch undoes the inverse stretch, where both widths vanish or `0 < W ≤ S`. -/
theorem stretch_unstretch {W S : ℝ} (h : (W = 0 ∧ S = 0) ∨ (0 < W ∧ W ≤ S)) (y : ℝ) :
    stretch W S (unstretch W S y) = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hW, hWS⟩
  · simp [stretch, unstretch]
  have hS : 0 < S := hW.trans_le hWS
  rcases le_total S y with hy | hy
  · have c1 : clampOne (y / S) = 1 := clampOne_of_one_le ((le_div_iff₀ hS).2 (by linarith))
    have c2 : clampOne ((y - (S - W) * 1) / W) = 1 :=
      clampOne_of_one_le ((le_div_iff₀ hW).2 (by linarith))
    simp only [stretch, unstretch, c1, c2]
    ring
  rcases le_total y (-S) with hy' | hy'
  · have c1 : clampOne (y / S) = -1 :=
      clampOne_of_le_neg_one ((div_le_iff₀ hS).2 (by linarith))
    have c2 : clampOne ((y - (S - W) * -1) / W) = -1 :=
      clampOne_of_le_neg_one ((div_le_iff₀ hW).2 (by linarith))
    simp only [stretch, unstretch, c1, c2]
    ring
  · have m1 : -1 ≤ y / S := (le_div_iff₀ hS).2 (by linarith)
    have m2 : y / S ≤ 1 := (div_le_iff₀ hS).2 (by linarith)
    have c1 : clampOne (y / S) = y / S := clampOne_of_mem m1 m2
    have e : (y - (S - W) * (y / S)) / W = y / S := by
      field_simp
      ring
    simp only [stretch, unstretch, c1, e]
    ring

/-- The stretch carries `W` to `S`, where both widths vanish or `0 < W ≤ S`. -/
theorem stretch_self {W S : ℝ} (h : (W = 0 ∧ S = 0) ∨ (0 < W ∧ W ≤ S)) : stretch W S W = S := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hW, -⟩
  · simp [stretch]
  rw [stretch, div_self hW.ne', clampOne_of_one_le le_rfl]
  ring

/-- The stretch carries `-W` to `-S`, where both widths vanish or `0 < W ≤ S`. -/
theorem stretch_neg_self {W S : ℝ} (h : (W = 0 ∧ S = 0) ∨ (0 < W ∧ W ≤ S)) :
    stretch W S (-W) = -S := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hW, -⟩
  · simp [stretch]
  rw [stretch, neg_div, div_self hW.ne', clampOne_of_le_neg_one le_rfl]
  ring

/-- A map `x ↦ x + (B - C) · clamp (x / D)`, with `B`, `C`, `D` continuous in a parameter and
`B - C = 0` wherever `D = 0`, is jointly continuous in the point and the parameter. -/
theorem continuous_shift {B C D : ℝ → ℝ} (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (hz : ∀ c, D c = 0 → B c - C c = 0) (σ : ℝ) :
    Continuous fun p : ℝ × ℝ => p.1 + σ * ((B p.2 - C p.2) * clampOne (p.1 / D p.2)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hBC : Continuous fun q : ℝ × ℝ => B q.2 - C q.2 :=
    (hB.comp continuous_snd).sub (hC.comp continuous_snd)
  by_cases h0 : D p.2 = 0
  · have hlim : Tendsto (fun q : ℝ × ℝ => (B q.2 - C q.2) * clampOne (q.1 / D q.2)) (𝓝 p)
        (𝓝 0) := by
      refine squeeze_zero_norm (a := fun q : ℝ × ℝ => |B q.2 - C q.2|) (fun q => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_clampOne_le _)
      · have := (continuous_abs.comp hBC).tendsto p
        simp only [comp_apply, hz _ h0, abs_zero] at this
        exact this
    have ht := (continuous_fst.tendsto p).add (hlim.const_mul σ)
    simp only [mul_zero, add_zero] at ht
    show Tendsto _ (𝓝 p) (𝓝 (p.1 + σ * ((B p.2 - C p.2) * clampOne (p.1 / D p.2))))
    rw [hz _ h0, zero_mul, mul_zero, add_zero]
    exact ht
  · have hq : ContinuousAt (fun q : ℝ × ℝ => q.1 / D q.2) p :=
      continuous_fst.continuousAt.div (hD.comp continuous_snd).continuousAt h0
    exact continuous_fst.continuousAt.add (continuousAt_const.mul
      (hBC.continuousAt.mul (continuous_clampOne.continuousAt.comp hq)))

/-- The point `(u, v, w)` of `ℝ³` depends continuously on continuous coordinates. -/
theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {u v w : X → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => (!₂[u x, v x, w x] : ℝ³) := by
  fun_prop

/-- A lens width vanishes exactly at the ends of its interval of heights. -/
theorem IsLensWidth.eq_zero_iff {w : ℝ → ℝ} {a b : ℝ} (hw : IsLensWidth w a b) {t : ℝ}
    (ht : t ∈ Icc a b) : w t = 0 ↔ t ∉ Ioo a b := by
  obtain ⟨-, -, ha, hb, hpos⟩ := hw
  constructor
  · intro h hin
    exact (hpos t hin).ne' h
  · intro h
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e]
      exact ha
    rcases eq_or_lt_of_le ht.2 with e' | e'
    · rw [e']
      exact hb
    exact absurd ⟨e, e'⟩ h

/-- A lens width is nonnegative on its interval of heights. -/
theorem IsLensWidth.nonneg {w : ℝ → ℝ} {a b : ℝ} (hw : IsLensWidth w a b) {t : ℝ}
    (ht : t ∈ Icc a b) : 0 ≤ w t := by
  by_cases hin : t ∈ Ioo a b
  · exact (hw.2.2.2.2 t hin).le
  · exact ((hw.eq_zero_iff ht).2 hin).ge

/-- A lens is carried onto the lens of a wider width over the same heights by a homeomorphism
of `ℝ³` that keeps every height. -/
theorem homeoEquiv_lens_of_le {w s : ℝ → ℝ} {a b : ℝ} (hw : IsLensWidth w a b)
    (hs : IsLensWidth s a b) (hle : ∀ t : ℝ, t ∈ Icc a b → w t ≤ s t) :
    HomeoEquiv (lensSet w a b) (lensSet s a b) := by
  have hab := hw.1
  let pr : ℝ → ℝ := fun c => (projIcc a b hab.le c : ℝ)
  have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprI : ∀ c, pr c ∈ Icc a b := fun c => (projIcc a b hab.le c).2
  have hprc : ∀ c ∈ Icc a b, pr c = c := fun c hc =>
    congrArg Subtype.val (projIcc_of_mem hab.le hc)
  let W : ℝ → ℝ := fun c => w (pr c) / 2
  let S : ℝ → ℝ := fun c => s (pr c) / 2
  have hW : Continuous W := (hw.2.1.comp_continuous hpr hprI).div_const 2
  have hS : Continuous S := (hs.2.1.comp_continuous hpr hprI).div_const 2
  have hcase : ∀ c, (W c = 0 ∧ S c = 0) ∨ (0 < W c ∧ W c ≤ S c) := by
    intro c
    by_cases hin : pr c ∈ Ioo a b
    · have h1 := hw.2.2.2.2 _ hin
      have h2 := hle _ (hprI c)
      exact Or.inr ⟨by simp only [W]; linarith, by simp only [W, S]; linarith⟩
    · exact Or.inl ⟨by simp only [W, (hw.eq_zero_iff (hprI c)).2 hin, zero_div],
        by simp only [S, (hs.eq_zero_iff (hprI c)).2 hin, zero_div]⟩
  have hzW : ∀ c, W c = 0 → S c - W c = 0 := fun c h => by
    rcases hcase c with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1, h2, sub_zero]
    · linarith
  have hzS : ∀ c, S c = 0 → S c - W c = 0 := fun c h => by
    rcases hcase c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, sub_zero]
    · linarith
  have hf : Continuous fun p : ℝ × ℝ => stretch (W p.2) (S p.2) p.1 :=
    (continuous_shift hS hW hW hzW 1).congr fun p => by simp only [stretch, one_mul]
  have hg : Continuous fun p : ℝ × ℝ => unstretch (W p.2) (S p.2) p.1 :=
    (continuous_shift hS hW hS hzS (-1)).congr fun p => by simp only [unstretch]; ring
  have h02 : Continuous fun x : ℝ³ => (x 0, x 2) := by fun_prop
  let F : ℝ³ → ℝ³ := fun x => !₂[stretch (W (x 2)) (S (x 2)) (x 0), x 1, x 2]
  let G : ℝ³ → ℝ³ := fun y => !₂[unstretch (W (y 2)) (S (y 2)) (y 0), y 1, y 2]
  have hGF : ∀ x, G (F x) = x := by
    intro x
    ext i
    fin_cases i
    · show unstretch (W (x 2)) (S (x 2)) (stretch (W (x 2)) (S (x 2)) (x 0)) = x 0
      exact unstretch_stretch (hcase _) _
    · rfl
    · rfl
  have hFG : ∀ y, F (G y) = y := by
    intro y
    ext i
    fin_cases i
    · show stretch (W (y 2)) (S (y 2)) (unstretch (W (y 2)) (S (y 2)) (y 0)) = y 0
      exact stretch_unstretch (hcase _) _
    · rfl
    · rfl
  let Φ : ℝ³ ≃ₜ ℝ³ :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := continuous_vec3 (hf.comp h02) (by fun_prop) (by fun_prop)
      continuous_invFun := continuous_vec3 (hg.comp h02) (by fun_prop) (by fun_prop) }
  refine ⟨Φ, ?_⟩
  simp only [lensSet, arcsSet, image_union, image_image]
  have hWc : ∀ c ∈ Icc a b, W c = w c / 2 := fun c hc => by simp only [W, hprc c hc]
  have hSc : ∀ c ∈ Icc a b, S c = s c / 2 := fun c hc => by simp only [S, hprc c hc]
  congr 1
  · refine image_congr fun c hc => ?_
    have key := stretch_neg_self (hcase c)
    rw [hWc c hc, hSc c hc] at key
    ext i
    fin_cases i
    · show stretch (W c) (S c) (-((w c : ℂ) / 2)).re = (-((s c : ℂ) / 2)).re
      rw [hWc c hc, hSc c hc]
      simpa using key
    · show (-((w c : ℂ) / 2)).im = (-((s c : ℂ) / 2)).im
      simp
    · rfl
  · refine image_congr fun c hc => ?_
    have key := stretch_self (hcase c)
    rw [hWc c hc, hSc c hc] at key
    ext i
    fin_cases i
    · show stretch (W c) (S c) ((w c : ℂ) / 2).re = ((s c : ℂ) / 2).re
      rw [hWc c hc, hSc c hc]
      simpa using key
    · show ((w c : ℂ) / 2).im = ((s c : ℂ) / 2).im
      simp
    · rfl

/-- (5a) holds: a lens and the round lens over the same heights are both carried onto the lens
of the sum of their widths; hence one onto the other. -/
theorem holds_owed_5a_round_lens : owed_5a_round_lens := by
  intro d a b hd
  have h0 := isLensWidth_roundWidth hd.1
  have hsum : IsLensWidth (fun c => d c + roundWidth a b c) a b :=
    ⟨hd.1, hd.2.1.add h0.2.1, by simp [hd.2.2.1, h0.2.2.1], by simp [hd.2.2.2.1, h0.2.2.2.1],
      fun c hc => add_pos (hd.2.2.2.2 c hc) (h0.2.2.2.2 c hc)⟩
  exact homeoEquiv_equivalence.trans
    (homeoEquiv_lens_of_le hd hsum fun t ht => le_add_of_nonneg_right (h0.nonneg ht))
    (homeoEquiv_equivalence.symm
      (homeoEquiv_lens_of_le h0 hsum fun t ht => le_add_of_nonneg_left (hd.nonneg ht)))

end BridgeTrefoil
