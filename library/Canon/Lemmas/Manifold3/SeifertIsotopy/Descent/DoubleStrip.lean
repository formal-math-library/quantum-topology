/-
A periodic line that turns about one spot is a straight line up to homotopy.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SpotPolar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTurn

/-!
# A turn about a spot in a double strip

Let a periodic line pass the sides in turn except near one side in a period, where it may move
about in the two strips beside the side and pass the line of the side only next to a spot there.
If its angle about the spot turns from the left to the right as a straight passage above or below
the spot does, it is homotopic off the spots to the polygon of any heights with the integral parts
of its crossings and of that passage.

## Main results

* `Manifold3.SeifertIsotopy.isPeriodicHomotopy_of_turn`
-/

open Set Function Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The piece between the two strips beside the spot, replaced by a straight passage. -/
private theorem exists_straightened {p q : ℤ} {g : ℝ → ℂ} {C : ℂ} {U W : ℝ} (hg : Continuous g)
    (hper : ∀ t, g (t + 1) = g t + (p + q * I)) (hoff : ∀ t, g t ∉ spots) (hC : C ∈ spots)
    (hUW : U < W) (hWU : W ≤ U + 1) (hgU : (g U).re = C.re - 1 / 2)
    (hgWre : (g W).re = C.re + 1 / 2)
    (hnear : ∀ t ∈ Icc U W, |(g t).re - C.re| ≤ 1 / 2 ∧
      ((g t).re = C.re → |(g t).im - C.im| < 1))
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc U W))
    (hpolar : ∀ t ∈ Icc U W, turnPoint C 1 ‖g t - C‖ (θ t) = g t) (below : Bool)
    (hθU : |θ U - π| ≤ π / 2) (hθW : |θ W - cond below (2 * π) 0| ≤ π / 2) :
    ∃ g' : ℝ → ℂ, Continuous g' ∧ (∀ t, g' (t + 1) = g' t + (p + q * I)) ∧
      (∀ t, g' t ∉ spots) ∧ IsPeriodicHomotopy spots (p + q * I) g g' ∧
      (∀ t : ℝ, (∀ j : ℤ, t + (j : ℝ) ∉ Ioo U W) → g' t = g t) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, (g' (U + v * (W - U))).re = C.re - 1 / 2 + v) ∧
      (g' (U + 1 / 2 * (W - U))).im = C.im + cond below (-1) 1 / 2 := by
  obtain ⟨m₀, n₀, hm₀, hn₀⟩ := id hC
  set c : ℝ → ℝ := fun y => (projIcc (0 : ℝ) 1 zero_le_one y : ℝ) with hcdef
  have hc : Continuous c := by fun_prop
  have hcI : ∀ y, c y ∈ Icc (0 : ℝ) 1 := fun y => (projIcc (0 : ℝ) 1 zero_le_one y).2
  have hce : ∀ y ∈ Icc (0 : ℝ) 1, c y = y := fun y hy => by simp [c, projIcc_of_mem _ hy]
  -- the straight passage
  set ι : ℝ := cond below (-1) 1 with hιdef
  set ym : ℝ := C.im + ι / 2
  set z : ℝ → ℂ := fun v => equivRealProdCLM.symm (C.re - 1 / 2 + c v,
    if c v ≤ 1 / 2 then (g U).im + 2 * c v * (ym - (g U).im)
      else ym + (2 * c v - 1) * ((g W).im - ym)) with hzdef
  have hzc : Continuous z := equivRealProdCLM.symm.continuous.comp
    ((continuous_const.add hc).prodMk (Continuous.if_le (by fun_prop) (by fun_prop) hc
      continuous_const fun v hv => by rw [hv]; ring))
  have hzre : ∀ v ∈ Icc (0 : ℝ) 1, (z v).re = C.re - 1 / 2 + v := fun v hv => by
    simp [z, hce v hv]
  have hz0 : z 0 = g U := by
    apply Complex.ext <;> simp [z, hce 0 (left_mem_Icc.2 zero_le_one), hgU]
  have hz1 : z 1 = g W := by
    apply Complex.ext <;> norm_num [z, hce 1 (right_mem_Icc.2 zero_le_one), hgWre]
    ring
  have hzhalf : (z (1 / 2)).re = C.re ∧ (z (1 / 2)).im = ym := by
    have e := hce (1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨by rw [hzre _ ⟨by norm_num, by norm_num⟩]; ring, ?_⟩
    simp only [z, e, le_refl, if_true]
    simp
  have hι : ι = 1 ∨ ι = -1 := by cases below <;> simp [ι]
  have hzoff : ∀ v ∈ Icc (0 : ℝ) 1, z v ∉ spots := fun v hv => by
    rcases hv.1.eq_or_lt with rfl | h0
    · rw [hz0]; exact hoff U
    rcases hv.2.eq_or_lt with rfl | h1
    · rw [hz1]; exact hoff W
    rcases lt_trichotomy v (1 / 2) with g1 | g1 | g1
    · refine notMem_spots_of_re (m := m₀ - 1) ?_
      rw [hzre v hv, hm₀]
      push_cast
      constructor <;> linarith
    · subst g1
      refine notMem_spots_of_im (n := n₀ - cond below 1 0) ?_
      rw [hzhalf.2]
      refine ⟨?_, ?_⟩ <;> cases below <;> simp [ym, ι, hn₀] <;> linarith
    · refine notMem_spots_of_re (m := m₀) ?_
      rw [hzre v hv, hm₀]
      constructor <;> linarith
  have hznear : ∀ v ∈ Icc (0 : ℝ) 1, |(z v).re - C.re| ≤ 1 / 2 ∧
      ((z v).re = C.re → |(z v).im - C.im| < 1) := fun v hv => by
    rw [hzre v hv]
    refine ⟨abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, fun e => ?_⟩
    obtain rfl : v = 1 / 2 := by linarith
    rw [hzhalf.2]
    rcases hι with e' | e' <;> simp [ym, e'] <;> norm_num
  have hne : ∀ {p : ℂ}, p ∉ spots → p ≠ C := fun hp e => hp (e ▸ hC)
  have hrpos : ∀ {p : ℂ}, p ∉ spots → 0 < ‖p - C‖ := fun hp =>
    norm_pos_iff.2 (sub_ne_zero.2 (hne hp))
  have hcos : ∀ {p : ℂ} {φ : ℝ}, turnPoint C 1 ‖p - C‖ φ = p →
      ‖p - C‖ * Real.cos φ = p.re - C.re ∧ ‖p - C‖ * Real.sin φ = p.im - C.im := fun {p φ} hp => by
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 hp
    simp at e₁ e₂
    exact ⟨by linarith, by linarith⟩
  have hU' : turnPoint C 1 ‖z 0 - C‖ (θ U) = z 0 := by
    rw [hz0]
    exact hpolar U ⟨le_rfl, hUW.le⟩
  obtain ⟨φ, hφc, hφ0, hφ⟩ := exists_polar zero_le_one hzc.continuousOn
    (fun v hv => hne (hzoff v hv)) hU'
  -- its angle at the gate and at the end
  have hleft := abs_sub_le_of_sign (u := 0) (w := 1 / 2) (m := 1)
    (hφc.mono (Icc_subset_Icc le_rfl (by norm_num))) (fun v hv => by
      obtain ⟨e, -⟩ := hcos (hφ v ⟨hv.1.le, by linarith [hv.2]⟩)
      rw [hzre v ⟨hv.1.le, by linarith [hv.2]⟩] at e
      rw [Int.cast_one, one_mul, Real.cos_pi]
      nlinarith [norm_nonneg (z v - C), hv.2])
    (by rw [hφ0, Int.cast_one, one_mul]; exact hθU) (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hmid : φ (1 / 2) = π - ι * (π / 2) := by
    have hh2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨e₁, e₂⟩ := hcos (hφ _ hh2)
    have hr := hrpos (hzoff _ hh2)
    rw [hzhalf.1, sub_self, mul_eq_zero] at e₁
    rw [hzhalf.2] at e₂
    have := angle_eq_of_cos_eq_zero hleft (e₁.resolve_left hr.ne') hι (by
      rcases hι with e | e <;> simp [e, ym] at e₂ ⊢ <;> nlinarith)
    rw [this, Int.cast_one, one_mul, Real.cos_pi]
    ring
  set mT : ℤ := cond below 2 0 with hmT
  have hmTπ : (mT : ℝ) * π = cond below (2 * π) 0 := by cases below <;> simp [mT]
  have hmTcos : Real.cos (mT * π) = 1 := by cases below <;> simp [mT]
  have hright := abs_sub_le_of_sign (u := 1 / 2) (w := 1) (m := mT)
    (hφc.mono (Icc_subset_Icc (by norm_num) le_rfl)) (fun v hv => by
      obtain ⟨e, -⟩ := hcos (hφ v ⟨by linarith [hv.1], hv.2.le⟩)
      rw [hzre v ⟨by linarith [hv.1], hv.2.le⟩] at e
      rw [hmTcos]
      nlinarith [norm_nonneg (z v - C), hv.1])
    (by
      rw [hmid, hmTπ]
      rw [abs_le]
      constructor <;> cases below <;> simp [ι] <;> linarith [Real.pi_pos])
    (right_mem_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
  rw [hmTπ] at hright
  have hend : θ W = φ 1 := by
    have hz1' := hφ 1 (right_mem_Icc.2 zero_le_one)
    rw [hz1] at hz1'
    refine angle_eq_of_turnPoint_eq (hrpos (hoff W)).ne'
      ((hpolar W ⟨hUW.le, le_rfl⟩).trans hz1'.symm) ?_
    obtain ⟨a1, a2⟩ := abs_le.1 hθW
    obtain ⟨b1, b2⟩ := abs_le.1 hright
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  -- the homotopy of the piece
  have hin : ∀ v ∈ Icc (0 : ℝ) 1, U + v * (W - U) ∈ Icc U W := fun v hv =>
    ⟨by nlinarith [hv.1, hUW], by nlinarith [hv.2, hUW]⟩
  obtain ⟨G, hG, hG0, hG1, hGe, hGoff⟩ := exists_polar_homotopy hC
    (r := fun v => ‖g (U + c v * (W - U)) - C‖) (θ := fun v => θ (U + c v * (W - U)))
    (r' := fun v => ‖z v - C‖) (θ' := fun v => φ (c v)) (by fun_prop) (by fun_prop)
    (hθ.comp_continuous (by fun_prop) fun v => hin _ (hcI v)) (hφc.comp_continuous hc hcI)
    (fun v _ => hrpos (hoff _)) (fun v hv => hrpos (hzoff v hv))
    (fun v hv l hl => by
      obtain ⟨k1, k2⟩ := hnear _ (hin _ (hcI v))
      exact shrunk_notMem_spots hC (hoff _) k1 k2 (hpolar _ (hin _ (hcI v))) hl)
    (fun v hv l hl => by
      obtain ⟨k1, k2⟩ := hznear v hv
      rw [hce v hv]
      exact shrunk_notMem_spots hC (hzoff v hv) k1 k2 (hφ v hv) hl)
    (by simp [hce 0 (left_mem_Icc.2 zero_le_one), hz0, hφ0])
    (by simp [hce 1 (right_mem_Icc.2 zero_le_one), hz1, hend])
  have hG0' : ∀ v ∈ Icc (0 : ℝ) 1, G (0, v) = g (U + v * (W - U)) := fun v hv => by
    simp only [hG0 v hv, hce v hv]
    exact hpolar _ (hin v hv)
  obtain ⟨g', hg', hper', hoff', hhom, hin', hout'⟩ := exists_replace_piece hg hper hoff hUW hWU
    hG hG0' (fun s => by
      obtain ⟨a, b⟩ := hGe s
      rw [a, b]
      simp only [hce 0 (left_mem_Icc.2 zero_le_one), hce 1 (right_mem_Icc.2 zero_le_one),
        zero_mul, add_zero, one_mul, add_sub_cancel]
      exact ⟨hpolar U ⟨le_rfl, hUW.le⟩, hpolar W ⟨hUW.le, le_rfl⟩⟩) hGoff
  refine ⟨g', hg', hper', hoff', hhom, hout', fun v hv => ?_, ?_⟩
  · rw [hin' v hv, hG1 v hv, hce v hv, hφ v hv, hzre v hv]
  · have hh2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hin' _ hh2, hG1 _ hh2, hce _ hh2, hφ _ hh2, hzhalf.2]

/-- **A turn about a spot is straightened.** -/
theorem isPeriodicHomotopy_of_turn {P Q K : ℤ} {g : ℝ → ℂ} {x : ℤ → ℝ} {C : ℂ} (hP : 2 ≤ P)
    (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (P + Q * I)) (hoff : ∀ t, g t ∉ spots)
    (hC : C ∈ spots) (hCre : C.re = ((K + 2 * P : ℤ) : ℝ) / 2)
    (hx : ∀ j, 0 < j → j + 1 < 2 * P → x j < x (j + 1)) (hwrap : x (2 * P - 1) < x 1 + 1)
    (hre : ∀ j, 0 < j → j < 2 * P → (g (x j)).re = ((K + j : ℤ) : ℝ) / 2)
    (hmem : ∀ j, 0 < j → j + 1 < 2 * P → ∀ t ∈ Ioo (x j) (x (j + 1)),
      (g t).re ∈ Ioo (((K + j : ℤ) : ℝ) / 2) (((K + j : ℤ) + 1) / 2))
    (hnear : ∀ t ∈ Icc (x (2 * P - 1)) (x 1 + 1), |(g t).re - C.re| ≤ 1 / 2 ∧
      ((g t).re = C.re → |(g t).im - C.im| < 1))
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc (x (2 * P - 1)) (x 1 + 1)))
    (hpolar : ∀ t ∈ Icc (x (2 * P - 1)) (x 1 + 1), turnPoint C 1 ‖g t - C‖ (θ t) = g t)
    (below : Bool) (hθU : |θ (x (2 * P - 1)) - π| ≤ π / 2)
    (hθW : |θ (x 1 + 1) - cond below (2 * π) 0| ≤ π / 2) {h : ℤ → ℝ}
    (hh : ∀ m, h (m + 2 * P) = h m + Q) (hn : ∀ m, ∀ n : ℤ, h m ≠ n)
    (hfl : ∀ j, 0 < j → j < 2 * P → ⌊h (K + j)⌋ = ⌊(g (x j)).im⌋)
    (hflC : ⌊h (K + 2 * P)⌋ = ⌊C.im⌋ - cond below 1 0) :
    IsPeriodicHomotopy spots (P + Q * I) g (heightLine P h) := by
  set U := x (2 * P - 1) with hUdef
  set W := x 1 + 1 with hWdef
  have hmono : ∀ (i : ℤ) (n : ℕ), 0 < i → i + n < 2 * P → x i ≤ x (i + n) := fun i n hi => by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hlt
      push_cast at hlt ⊢
      rw [← add_assoc]
      exact (ih (by omega)).trans (hx (i + n) (by omega) (by omega)).le
  have hxle : ∀ i j, 0 < i → i ≤ j → j < 2 * P → x i ≤ x j := fun i j hi hij hj => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
    exact hmono i n hi hj
  have h1U : x 1 ≤ U := hxle 1 _ one_pos (by omega) (by omega)
  have hUW : U < W := hwrap
  have hWU : W ≤ U + 1 := by linarith
  obtain ⟨-, n₀, -, hn₀⟩ := id hC
  have hgU : (g U).re = C.re - 1 / 2 := by
    rw [hUdef, hre _ (by omega) (by omega), hCre]
    push_cast
    ring
  have hgWre : (g W).re = C.re + 1 / 2 := by
    rw [hWdef, hper]
    simp [hre 1 one_pos (by omega), hCre]
    ring
  obtain ⟨g', hg', hper', hoff', hhom, hout', hgre, hgim⟩ := exists_straightened hg hper hoff hC
    hUW hWU hgU hgWre hnear hθ hpolar below hθU hθW
  have hkeep : ∀ t ∈ Icc (x 1) U, g' t = g t := fun t ht => hout' t fun i hi => by
    rcases le_or_gt i 0 with e | e
    · have : (i : ℝ) ≤ 0 := by exact_mod_cast e
      linarith [hi.1, ht.2]
    · have : (1 : ℝ) ≤ i := by exact_mod_cast e
      linarith [hi.2, ht.1]
  -- the times of the sides
  set f : ℤ → ℝ := fun j => if j + 1 = 2 * P then (U + W) / 2 else x (j + 1) with hfdef
  have hf : ∀ j, j + 1 < 2 * P → f j = x (j + 1) := fun j h1 => if_neg h1.ne
  obtain ⟨τ, hτm, hτadd, hτf⟩ := exists_periodic_times (show 0 < 2 * P by omega) (K + 1) f
    (fun j h0 h1 => by
      rw [hf j h1]
      rcases eq_or_ne (j + 1 + 1) (2 * P) with e | e
      · rw [show f (j + 1) = (U + W) / 2 from if_pos e, show j + 1 = 2 * P - 1 by omega]
        linarith
      · rw [hf _ (by omega)]
        exact hx _ (by omega) (by omega))
    (by
      rw [show f (2 * P - 1) = (U + W) / 2 from if_pos (by ring), hf 0 (by omega), zero_add]
      linarith)
  have hτx : ∀ j, 0 < j → j < 2 * P → τ (K + j) = x j := fun j h0 h1 => by
    rw [show K + j = K + 1 + (j - 1) by ring, hτf _ (by omega) (by omega), hf _ (by omega),
      sub_add_cancel]
  have hτC : τ (K + 2 * P) = (U + W) / 2 := by
    rw [show K + 2 * P = K + 1 + (2 * P - 1) by ring, hτf _ (by omega) (by omega)]
    exact if_pos (by ring)
  have hmidv : g' ((U + W) / 2) = g' (U + 1 / 2 * (W - U)) := congrArg g' (by ring)
  have hpiece : ∀ t ∈ Icc U W, (g' t).re = C.re - 1 / 2 + (t - U) / (W - U) := fun t ht => by
    have hΔ := sub_pos.2 hUW
    rw [← hgre _ ⟨div_nonneg (by linarith [ht.1]) hΔ.le,
      (div_le_one hΔ).2 (by linarith [ht.2])⟩, div_mul_cancel₀ _ hΔ.ne', add_sub_cancel]
  have hτ : IsCrossingTimes P g' τ := by
    refine .of_period (by omega) (K + 1) hper' hτm hτadd (fun m h0 h1 => ?_)
      fun m h0 h1 t ht => ?_
    · obtain ⟨j, rfl⟩ : ∃ j, m = K + j := ⟨m - K, by ring⟩
      rcases eq_or_ne j (2 * P) with rfl | e
      · rw [hτC, hmidv, hgre _ ⟨by norm_num, by norm_num⟩, hCre]
        ring
      · rw [hτx j (by omega) (by omega), hkeep _ ⟨hxle 1 j one_pos (by omega) (by omega),
          hxle j _ (by omega) (by omega) (by omega)⟩]
        exact hre j (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, m = K + j := ⟨m - K, by ring⟩
      rcases eq_or_ne j (2 * P) with rfl | hj
      · rw [hτC, show K + 2 * P + 1 = K + 1 + 2 * P by ring, hτadd, hτx 1 one_pos (by omega)] at ht
        have hv : (t - U) / (W - U) ∈ Ioo (1 / 2 : ℝ) 1 :=
          ⟨(lt_div_iff₀ (sub_pos.2 hUW)).2 (by linarith [ht.1]),
            (div_lt_one (sub_pos.2 hUW)).2 (by linarith [ht.2])⟩
        rw [hpiece t ⟨by linarith [ht.1], ht.2.le⟩, hCre]
        push_cast
        constructor <;> linarith [hv.1, hv.2]
      rw [hτx j (by omega) (by omega)] at ht
      rcases eq_or_ne (j + 1) (2 * P) with e | e
      · rw [show K + j + 1 = K + 2 * P by omega, hτC, show j = 2 * P - 1 by omega] at ht
        have hv : (t - U) / (W - U) ∈ Ioo (0 : ℝ) (1 / 2) :=
          ⟨div_pos (by linarith [ht.1]) (sub_pos.2 hUW),
            (div_lt_iff₀ (sub_pos.2 hUW)).2 (by linarith [ht.2])⟩
        rw [hpiece t ⟨ht.1.le, by linarith [ht.2]⟩, hCre,
          show j = 2 * P - 1 by omega]
        push_cast
        constructor <;> linarith [hv.1, hv.2]
      rw [add_assoc, hτx (j + 1) (by omega) (by omega)] at ht
      rw [hkeep t ⟨(hxle 1 j one_pos (by omega) (by omega)).trans ht.1.le,
        ht.2.le.trans (hxle _ _ (by omega) (by omega) (by omega))⟩]
      exact hmem j (by omega) (by omega) t ht
  refine hhom.trans (hτ.isPeriodicHomotopy hg' hper' hoff' hh (fun m => ?_) hn)
  -- the integral parts agree over one period, so everywhere
  obtain ⟨j, l, hj0, hj1, rfl⟩ : ∃ j l : ℤ, 0 < j ∧ j ≤ 2 * P ∧ m = K + j + l * (2 * P) :=
    ⟨(m - K - 1) % (2 * P) + 1, (m - K - 1) / (2 * P),
      by linarith [Int.emod_nonneg (m - K - 1) (show (2 * P) ≠ 0 by omega)],
      by linarith [Int.emod_lt_of_pos (m - K - 1) (show 0 < 2 * P by omega)],
      by linarith [Int.emod_add_mul_ediv (m - K - 1) (2 * P),
        mul_comm ((m - K - 1) / (2 * P)) (2 * P)]⟩
  have hhl : h (K + j + l * (2 * P)) = h (K + j) + (l * Q : ℤ) := by
    induction l using Int.induction_on with
    | zero => simp
    | succ l ih =>
      rw [show K + j + ((l : ℤ) + 1) * (2 * P) = K + j + l * (2 * P) + 2 * P by ring, hh, ih]
      push_cast; ring
    | pred l ih =>
      have e := hh (K + j + (-(l : ℤ) - 1) * (2 * P))
      rw [show K + j + (-(l : ℤ) - 1) * (2 * P) + 2 * P = K + j + -(l : ℤ) * (2 * P) by ring,
        ih] at e
      push_cast at e ⊢
      linarith
  rw [hτ.add_periods, line_add_intCast hper', hhl, Int.floor_add_intCast,
    show (g' (τ (K + j)) + (l : ℂ) * (P + Q * I)).im = (g' (τ (K + j))).im + ((l * Q : ℤ) : ℝ) by
      simp, Int.floor_add_intCast]
  congr 1
  rcases hj1.eq_or_lt with rfl | hj
  · rw [hτC, hmidv, hgim, hflC, hn₀, Int.floor_intCast]
    cases below <;> rw [Int.floor_eq_iff] <;> constructor <;> simp <;> linarith
  · rw [hτx j hj0 hj, hkeep _ ⟨hxle 1 j one_pos hj0 hj, hxle j _ hj0 (by omega) (by omega)⟩,
      hfl j hj0 hj]

end Manifold3.SeifertIsotopy

end
