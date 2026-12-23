import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A horseshoe chart below a level

Finitely many points of a level of the plane, an even number, are cut in two halves. The plane is
charted onto an open rectangle below the level so that the upright segments just below the points
of the two halves continue the two ends of straight lines: a point far out on a line lies below
a point of the second half, and far back below the point of the first half nested with it.

## Main results

* `Canon.exists_horseshoe`
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

/-- The first coordinate over the second of the turn of a horseshoe, up to a constant: the odd
step from `-1` to `1` times the square exponential. -/
private def bendSlope (v : ℝ) : ℝ := (2 * smoothTransition ((v + 1) / 2) - 1) * exp (v ^ 2)

private lemma contDiff_bendSlope : ContDiff ℝ ∞ bendSlope :=
  ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const).mul
    (contDiff_exp.comp (by fun_prop))

private lemma bendSlope_far {v : ℝ} : (1 ≤ v → bendSlope v = exp (v ^ 2)) ∧
    (v ≤ -1 → bendSlope v = -exp (v ^ 2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [bendSlope, smoothTransition.one_of_one_le (by linarith)]; ring
  · rw [bendSlope, smoothTransition.zero_of_nonpos (by linarith)]; ring

private lemma deriv_bendSlope_pos (v : ℝ) : 0 < deriv bendSlope v := by
  have hd : HasDerivAt bendSlope ((2 * (deriv smoothTransition ((v + 1) / 2) * (1 / 2))) *
      exp (v ^ 2) + (2 * smoothTransition ((v + 1) / 2) - 1) * (exp (v ^ 2) * (2 * v))) v := by
    exact (((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp v
      (((hasDerivAt_id v).add_const 1).div_const 2)).const_mul 2).sub_const 1).fun_mul
        (((hasDerivAt_id v).pow 2).exp) |>.congr_deriv (by simp)
  rw [hd.deriv]
  have he := exp_pos (v ^ 2)
  have hm : 0 ≤ deriv smoothTransition ((v + 1) / 2) := smoothTransition.monotone.deriv_nonneg
  have h0 := smoothTransition_half
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have : smoothTransition ((v + 1) / 2) < 1 / 2 := smoothTransition_lt_half (by linarith)
    nlinarith [mul_nonneg hm he.le, mul_pos (mul_pos_of_neg_of_neg
      (show 2 * smoothTransition ((v + 1) / 2) - 1 < 0 by linarith) hv) he]
  · subst hv
    have := deriv_smoothTransition_pos (x := (0 + 1) / 2) (by norm_num) (by norm_num)
    simp only [mul_zero, add_zero]
    positivity
  · have : 1 / 2 < smoothTransition ((v + 1) / 2) := by
      rcases lt_or_ge ((v + 1) / 2) 1 with h | h
      · rw [← h0]
        exact smoothTransition_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h.le⟩
          (by linarith)
      · rw [smoothTransition.one_of_one_le h]; norm_num
    nlinarith [mul_nonneg hm he.le, mul_pos (mul_pos
      (show 0 < 2 * smoothTransition ((v + 1) / 2) - 1 by linarith) hv) he]

private lemma exists_bendSlope_eq (t : ℝ) : ∃ v, bendSlope v = t := by
  set w := |t| + 1
  have hw : 1 ≤ w := le_add_of_nonneg_left (abs_nonneg t)
  have he : |t| ≤ exp (w ^ 2) := by
    nlinarith [add_one_le_exp (w ^ 2), abs_nonneg t]
  obtain ⟨v, -, hv⟩ := intermediate_value_Icc (show -w ≤ w by linarith)
    contDiff_bendSlope.continuous.continuousOn (show t ∈ Icc (bendSlope (-w)) (bendSlope w) by
      rw [bendSlope_far.1 hw, bendSlope_far.2 (by linarith), neg_sq]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  exact ⟨v, hv⟩

/-- An increasing map of the line into an interval through given points. -/
private lemma exists_increasing_into {n : ℕ} {t p : Fin (n + 1) → ℝ} (ht : StrictMono t)
    (hp : StrictMono p) {a b : ℝ} (hab : ∀ i, p i ∈ Ioo a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧ (∀ x, φ x ∈ Ioo a b) ∧
      ∀ i, φ (t i) = p i := by
  have hba : 0 < b - a := by linarith [(hab 0).1, (hab 0).2]
  have hq : ∀ i, ∃ l, sigmoid l = (p i - a) / (b - a) := fun i => by
    have : (p i - a) / (b - a) ∈ range sigmoid := by
      rw [range_sigmoid, mem_Ioo, lt_div_iff₀ hba, div_lt_one hba]
      constructor <;> linarith [(hab i).1, (hab i).2]
    exact this
  choose l hl using hq
  have hlm : StrictMono l := fun i j h => sigmoid_strictMono.lt_iff_lt.1 (by
    rw [hl, hl, div_lt_div_iff_of_pos_right hba]; linarith [hp h])
  obtain ⟨f, hf, hf', hfv⟩ := exists_increasing_through n t l ht hlm
  have hd : ∀ x, HasDerivAt (fun x => a + (b - a) * sigmoid (f x))
      ((b - a) * (sigmoid (f x) * (1 - sigmoid (f x)) * deriv f x)) x := fun x =>
    (((hasDerivAt_sigmoid _).comp x (hf.differentiable (by simp) x).hasDerivAt).const_mul
      _).const_add a
  refine ⟨fun x => a + (b - a) * sigmoid (f x),
    contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp hf)),
    fun x => ?_, fun x => ?_, fun i => ?_⟩
  · rw [(hd x).deriv]
    have := sub_pos.2 (sigmoid_lt_one (f x))
    have := sigmoid_pos (f x)
    have := hf' x
    positivity
  · have := mul_pos hba (sigmoid_pos (f x))
    have := mul_lt_of_lt_one_right hba (sigmoid_lt_one (f x))
    constructor <;> linarith
  · show a + (b - a) * sigmoid (f (t i)) = p i
    rw [hfv, hl, mul_div_cancel₀ _ hba.ne']
    ring

/-- **The horseshoe.** A chart of the plane onto a rectangle below a level in which a line, beyond
distance one, runs just below the level straight under one of the given points and, the other way,
under the one nested with it. A set in the rectangle that near the level lies under the points
only is covered, within the square in the first coordinate and near the level outside it. -/
theorem exists_horseshoe {n : ℕ} {q : Fin (n + n) → ℝ} (hq : StrictMono q)
    {xl a b xr Λ lo H δ : ℝ} (ha : xl < a) (hab : a < b) (hb : b < xr)
    (hqab : ∀ k, q k ∈ Ioo a b) (hlo : Λ - H < lo) (hδ : 0 < δ) (hδH : δ < H) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (x : Fin n → ℝ), ContDiff ℝ ∞ G ∧ Injective G ∧
      (∀ z, 0 < (fderiv ℝ G z (1, 0)).1 * (fderiv ℝ G z (0, 1)).2 -
        (fderiv ℝ G z (0, 1)).1 * (fderiv ℝ G z (1, 0)).2) ∧
      (∀ z, (G z).1 ∈ Ioo xl xr ∧ (G z).2 ∈ Ioo (Λ - H) Λ) ∧
      Icc a b ×ˢ Ico lo Λ ⊆ range G ∧
      StrictMono x ∧ (∀ i, |x i| < 1) ∧
      (∀ i v, v ≤ -1 → (G (x i, v)).1 = q (Fin.castAdd n i.rev)) ∧
      (∀ i v, 1 ≤ v → (G (x i, v)).1 = q (Fin.natAdd n i)) ∧
      (∀ i v, 1 ≤ |v| → Λ - δ < (G (x i, v)).2) ∧
      (∀ z k, 1 ≤ |z.2| → (G z).1 = q k → ∃ i, z.1 = x i) ∧
      ∀ z, G z ∈ Icc a b ×ˢ Ico lo Λ → (1 ≤ |z.2| → Λ - δ < (G z).2) ∧
        ((Λ - δ < (G z).2 → ∃ k, (G z).1 = q k) → |z.1| < 1) := by
  -- the first coordinate
  let t : Fin (n + n + 1 + 1) → ℝ :=
    fun k => if (k : ℕ) ≤ n then (k : ℝ) - (n + 1) else (k : ℝ) - n
  let p : Fin (n + n + 1 + 1) → ℝ := fun k => if h₀ : (k : ℕ) = 0 then a
    else if h₁ : (k : ℕ) ≤ n + n then q ⟨k - 1, by omega⟩ else b
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by
    simp only [t, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h h' <;> push_cast <;> linarith
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.2 fun i => by
    simp only [p, Fin.val_castSucc, Fin.val_succ]
    have := i.isLt
    split_ifs <;> first
      | contradiction
      | omega
      | exact (hqab _).1
      | exact hq (Fin.mk_lt_mk.2 (by omega))
      | exact (hqab _).2
  obtain ⟨φ, hφ, hφ', hφI, hφv⟩ := exists_increasing_into ht hp (a := xl) (b := xr) fun k => by
    simp only [p, mem_Ioo]
    split_ifs
    · exact ⟨ha, by linarith⟩
    · exact ⟨by linarith [(hqab ⟨(k : ℕ) - 1, by omega⟩).1],
        by linarith [(hqab ⟨(k : ℕ) - 1, by omega⟩).2]⟩
    · exact ⟨by linarith, hb⟩
  have hφm := strictMono_of_deriv_pos hφ'
  have hφa : φ (-(n + 1)) = a := by
    have := hφv ⟨0, by omega⟩
    simpa [t, p] using this
  have hφb : φ (n + 1) = b := by
    have := hφv ⟨n + n + 1, by omega⟩
    simp only [t, p] at this
    rw [dif_neg (by simp), dif_neg (by simp), if_neg (by simp)] at this
    rw [← this]
    push_cast
    ring_nf
  have hφl : ∀ i : Fin n, φ (-((i : ℝ) + 1)) = q (Fin.castAdd n i.rev) := fun i => by
    have hi := i.isLt
    have := hφv ⟨n - i, by omega⟩
    simp only [t, p] at this
    rw [dif_neg (by omega), dif_pos (by omega), if_pos (by simp)] at this
    rw [show -((i : ℝ) + 1) = ((n - i : ℕ) : ℝ) - (n + 1) by
      rw [Nat.cast_sub hi.le]; ring, this]
    exact congrArg q (Fin.ext (by simp [Fin.val_rev]; omega))
  have hφr : ∀ i : Fin n, φ ((i : ℝ) + 1) = q (Fin.natAdd n i) := fun i => by
    have hi := i.isLt
    have := hφv ⟨n + i + 1, by omega⟩
    simp only [t, p] at this
    rw [dif_neg (by simp), dif_pos (by omega), if_neg (by simp)] at this
    rw [show (i : ℝ) + 1 = ((n + i + 1 : ℕ) : ℝ) - n by push_cast; ring, this]
    exact congrArg q (Fin.ext (by simp; omega))
  have hφq : ∀ k, ∃ i : Fin n, φ (-((i : ℝ) + 1)) = q k ∨ φ ((i : ℝ) + 1) = q k := by
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · exact ⟨i.rev, .inl (by rw [hφl, Fin.rev_rev])⟩
    · exact ⟨i, .inr (hφr i)⟩
  -- the second coordinate
  set k₀ := 2 * H / π with hk₀
  have hH : 0 < H := hδ.trans hδH
  have hk : 0 < k₀ := by positivity
  set η : ℝ → ℝ := fun y => k₀ * arctan y
  have hηm : StrictMono η := fun y y' h => mul_lt_mul_of_pos_left (arctan_strictMono h) hk
  have hη0 : η 0 = 0 := by simp [η]
  have hηH : ∀ y, η y < H := fun y => by
    have := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two y) hk
    rw [show k₀ * (π / 2) = H by rw [hk₀]; field_simp] at this
    exact this
  have hηi : ∀ w ∈ Ico (0 : ℝ) H, ∃ y, 0 ≤ y ∧ η y = w := fun w hw => by
    have h1 : w / k₀ < π / 2 := by
      rw [div_lt_iff₀ hk, show π / 2 * k₀ = H by rw [hk₀]; field_simp]
      exact hw.2
    have h0 : 0 ≤ w / k₀ := div_nonneg hw.1 hk.le
    refine ⟨tan (w / k₀), ?_, ?_⟩
    · exact tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le
    · simp only [η]
      rw [arctan_tan (by linarith [pi_pos]) h1, mul_div_cancel₀ _ hk.ne']
  obtain ⟨yδ, hyδ0, hyδ⟩ := hηi δ ⟨hδ.le, hδH⟩
  have hyδ' : 0 < yδ := hηm.lt_iff_lt.1 (by rw [hη0, hyδ]; exact hδ)
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ y, lo ≤ Λ - η y → y ≤ Y := by
    by_cases h : Λ - lo < 0
    · exact ⟨0, fun y hy => hηm.le_iff_le.1 (by linarith)⟩
    · obtain ⟨Y, -, hY⟩ := hηi (Λ - lo) ⟨by linarith, by linarith⟩
      exact ⟨Y, fun y hy => hηm.le_iff_le.1 (by linarith)⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  set C := yδ / (2 * (n + 1)) with hC_def
  have hC : 0 < C := by positivity
  set M : ℝ := max ((n : ℝ) + 1) (|Y| * exp 1 / C) with hM_def
  have hM : 1 ≤ M := le_trans (by simp) (le_max_left _ _)
  set m := log M + 1
  have hm : 0 < m := by have := log_nonneg hM; positivity
  -- the chart
  set R : ℝ × ℝ → ℝ := fun z => exp (m * z.1 - z.2 ^ 2)
  set G : ℝ × ℝ → ℝ × ℝ := fun z => (φ (R z * bendSlope z.2), Λ - η (R z * C))
  set x : Fin n → ℝ := fun i => log ((i : ℝ) + 1) / m
  have hR : ∀ z, 0 < R z := fun z => exp_pos _
  have hRc : ContDiff ℝ ∞ R := contDiff_exp.comp (by fun_prop)
  have hRw : ∀ u v, R (u, v) * exp (v ^ 2) = exp (m * u) := fun u v => by
    simp only [R]; rw [← exp_add]; ring_nf
  have hbend : ∀ u v, 1 ≤ |v| → ∃ σ : ℝ, (σ = 1 ∧ 0 ≤ v ∨ σ = -1 ∧ v ≤ 0) ∧
      R (u, v) * bendSlope v = σ * exp (m * u) ∧ R (u, v) * C ≤ exp (m * u) * C := by
    intro u v hv
    have h1 : R (u, v) ≤ exp (m * u) := by
      simp only [R]; exact exp_le_exp.2 (by nlinarith)
    rcases le_abs.1 hv with h | h
    · exact ⟨1, .inl ⟨rfl, by linarith⟩, by rw [bendSlope_far.1 h, hRw, one_mul],
        mul_le_mul_of_nonneg_right h1 hC.le⟩
    · refine ⟨-1, .inr ⟨rfl, by linarith⟩, ?_, mul_le_mul_of_nonneg_right h1 hC.le⟩
      rw [bendSlope_far.2 (by linarith), mul_neg, hRw]
      ring
  have hex : ∀ i : Fin n, exp (m * x i) = (i : ℝ) + 1 := fun i => by
    simp only [x]
    rw [mul_div_cancel₀ _ hm.ne', exp_log (by positivity)]
  have hband : ∀ {w : ℝ}, w ≤ (n + 1) * C → Λ - δ < Λ - η w := fun {w} hw => by
    have : (n + 1) * C = yδ / 2 := by rw [hC_def]; field_simp
    linarith [hηm (show w < yδ by linarith)]
  refine ⟨G, x, ?_, ?_, fun z => ?_, fun z => ⟨hφI _, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hφ.comp (hRc.mul (contDiff_bendSlope.comp contDiff_snd))).prodMk
      (contDiff_const.sub (contDiff_const.mul (contDiff_arctan.comp (hRc.mul contDiff_const))))
  · intro z z' h
    have h₁ := hφm.injective (congrArg Prod.fst h :)
    have h₂ :=
      mul_right_cancel₀ hC.ne' (hηm.injective (sub_right_injective (congrArg Prod.snd h :)))
    rw [h₂] at h₁
    have hv := (strictMono_of_deriv_pos deriv_bendSlope_pos).injective
      (mul_left_cancel₀ (hR z').ne' h₁)
    have := exp_injective h₂
    rw [hv] at this
    exact Prod.ext (mul_left_cancel₀ hm.ne' (by linarith)) hv
  · -- the determinant
    have hd : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → ∀ e : ℝ × ℝ, HasDerivAt (fun s : ℝ => w (z + s • e))
        (fderiv ℝ w z e) 0 := fun w hw e => by
      have h : HasFDerivAt w (fderiv ℝ w z) z := (hw.differentiable (by simp) z).hasFDerivAt
      exact h.hasLineDerivAt e
    have hG1 : ContDiff ℝ ∞ fun z => (G z).1 :=
      hφ.comp (hRc.mul (contDiff_bendSlope.comp contDiff_snd))
    have hG2 : ContDiff ℝ ∞ fun z => (G z).2 :=
      contDiff_const.sub (contDiff_const.mul (contDiff_arctan.comp (hRc.mul contDiff_const)))
    have e : ∀ e, fderiv ℝ G z e = (fderiv ℝ (fun z => (G z).1) z e,
        fderiv ℝ (fun z => (G z).2) z e) := fun e => by
      rw [show G = fun z => ((G z).1, (G z).2) from rfl,
        DifferentiableAt.fderiv_prodMk (hG1.differentiable (by simp) z)
          (hG2.differentiable (by simp) z)]
      rfl
    set w := R z * bendSlope z.2
    set y := R z * C
    have hRu : HasDerivAt (fun s : ℝ => R (z + s • (1, 0))) (R z * m) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add z.1).const_mul m).sub_const (z.2 ^ 2)).exp
      simpa [R] using this
    have hRv : HasDerivAt (fun s : ℝ => R (z + s • (0, 1))) (R z * -(2 * z.2)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add z.2).pow 2).const_sub (m * z.1)).exp
      simpa [R] using this
    have hfv : HasDerivAt (fun s : ℝ => bendSlope (z + s • ((0 : ℝ), (1 : ℝ))).2)
        (deriv bendSlope z.2) 0 := by
      have := ((contDiff_bendSlope.differentiable (by simp) z.2).hasDerivAt).comp_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add z.2) (by simp)
      simpa [comp_def] using this
    have hfu : HasDerivAt (fun s : ℝ => bendSlope (z + s • ((1 : ℝ), (0 : ℝ))).2) 0 0 := by
      simpa using hasDerivAt_const (0 : ℝ) (bendSlope z.2)
    have hη : ∀ y, HasDerivAt η (k₀ * (1 / (1 + y ^ 2))) y := fun y =>
      (hasDerivAt_arctan y).const_mul k₀
    have hfst : ∀ e D D', HasDerivAt (fun s : ℝ => R (z + s • e)) D 0 →
        HasDerivAt (fun s : ℝ => bendSlope (z + s • e).2) D' 0 →
        fderiv ℝ (fun z => (G z).1) z e = deriv φ w * (D * bendSlope z.2 + R z * D') ∧
          fderiv ℝ (fun z => (G z).2) z e = -(k₀ * (1 / (1 + y ^ 2)) * (D * C)) := by
      intro e D D' h h'
      refine ⟨(hd _ hG1 e).unique ?_, (hd _ hG2 e).unique ?_⟩
      · have := ((hφ.differentiable (by simp) _).hasDerivAt (x := w)).comp_of_eq (0 : ℝ)
          (h.fun_mul h') (by simp [w])
        simpa [comp_def, G] using this
      · exact ((hη y).comp_of_eq (0 : ℝ) (h.mul_const C) (by simp [y])).const_sub Λ
    obtain ⟨u₁, u₂⟩ := hfst _ _ _ hRu hfu
    obtain ⟨v₁, v₂⟩ := hfst _ _ _ hRv hfv
    rw [e, e, u₁, u₂, v₁, v₂]
    have hpos : 0 < deriv φ w * (k₀ * (1 / (1 + y ^ 2))) * R z ^ 2 * m * C * deriv bendSlope z.2 :=
      by have := hφ' w; have := hR z; have := deriv_bendSlope_pos z.2; positivity
    exact lt_of_lt_of_eq hpos (by ring)
  · have := hηH (R z * C)
    simp only [G]
    linarith
  · have := hη0 ▸ hηm (mul_pos (hR z) hC)
    simp only [G]
    linarith
  · rintro ⟨p₁, p₂⟩ ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩
    obtain ⟨X, -, hX⟩ := intermediate_value_Icc (show -((n : ℝ) + 1) ≤ n + 1 by linarith)
      hφ.continuous.continuousOn (show p₁ ∈ Icc (φ (-(n + 1))) (φ (n + 1)) by
        rw [hφa, hφb]; exact ⟨h₁, h₁'⟩)
    obtain ⟨y, hy0, hy⟩ := hηi (Λ - p₂) ⟨by linarith, by linarith⟩
    have hy' : 0 < y := hy0.lt_of_ne fun e => by rw [← e, hη0] at hy; linarith
    obtain ⟨v, hv⟩ := exists_bendSlope_eq (X * C / y)
    refine ⟨((log (y / C) + v ^ 2) / m, v), Prod.ext ?_ ?_⟩
    all_goals
      have hRz : R ((log (y / C) + v ^ 2) / m, v) = y / C := by
        simp only [R]
        rw [mul_div_cancel₀ _ hm.ne', add_sub_cancel_right, exp_log (by positivity)]
      simp only [G, hRz]
    · rw [hv, show y / C * (X * C / y) = X by field_simp]; exact hX
    · rw [div_mul_cancel₀ _ hC.ne', hy]; ring
  · exact fun i j h => div_lt_div_of_pos_right
      (log_lt_log (by positivity) (by simpa using Fin.val_fin_lt.2 h)) hm
  · intro i
    have h1 : (i : ℝ) + 1 ≤ M := le_trans (by
      have : (i : ℝ) < n := by exact_mod_cast i.isLt
      linarith) (le_max_left _ _)
    have h2 : 0 ≤ log ((i : ℝ) + 1) := log_nonneg (by simp)
    rw [abs_of_nonneg (div_nonneg h2 hm.le), div_lt_one hm]
    linarith [log_le_log (by positivity) h1]
  · intro i v hv
    simp only [G]
    rw [bendSlope_far.2 hv, mul_neg, hRw, hex, hφl]
  · intro i v hv
    simp only [G]
    rw [bendSlope_far.1 hv, hRw, hex, hφr]
  · intro i v hv
    obtain ⟨σ, -, -, h⟩ := hbend (x i) v hv
    refine hband (h.trans ?_)
    rw [hex]
    have : (i : ℝ) < n := by exact_mod_cast i.isLt
    nlinarith
  · intro z k hz hk
    obtain ⟨σ, hσ, he, -⟩ := hbend z.1 z.2 hz
    obtain ⟨i, hi⟩ := hφq k
    refine ⟨i, mul_left_cancel₀ hm.ne' (exp_injective ?_)⟩
    rw [hex]
    simp only [G] at hk
    rw [show R z = R (z.1, z.2) from rfl, he] at hk
    have hp := exp_pos (m * z.1)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rcases hi with hi | hi <;> have := hφm.injective (hk.trans hi.symm) <;>
      rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  · rintro z ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩
    set w := R z * bendSlope z.2
    have hw : |w| ≤ n + 1 := abs_le.2 ⟨hφm.le_iff_le.1 (by rw [hφa]; exact h₁),
      hφm.le_iff_le.1 (by rw [hφb]; exact h₁')⟩
    have hy := hY _ h₂
    have hfar : 1 ≤ |z.2| → exp (m * z.1) = |w| := fun hz => by
      obtain ⟨σ, hσ, he, -⟩ := hbend z.1 z.2 hz
      rw [show w = σ * exp (m * z.1) from he, abs_mul, abs_of_pos (exp_pos _)]
      rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have hnear : 1 ≤ |z.2| → Λ - δ < (G z).2 := fun hz => by
      obtain ⟨σ, -, -, h⟩ := hbend z.1 z.2 hz
      exact hband (h.trans (by rw [hfar hz]; exact mul_le_mul_of_nonneg_right hw hC.le))
    refine ⟨hnear, fun hq' => ?_⟩
    -- between one and `M`
    have hlow : 1 ≤ exp (m * z.1) := by
      by_cases hy' : Λ - δ < (G z).2
      · obtain ⟨k, hk⟩ := hq' hy'
        obtain ⟨i, hi⟩ := hφq k
        have : (i : ℝ) + 1 = |w| := by
          have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hk' : φ w = q k := hk
          rcases hi with hi | hi <;> rw [← hφm.injective (hi.trans hk'.symm)]
          · rw [abs_neg, abs_of_pos hi0]
          · rw [abs_of_pos hi0]
        rcases le_or_gt 1 |z.2| with hz | hz
        · rw [hfar hz, ← this]; simp
        · have hb : |bendSlope z.2| ≤ exp (z.2 ^ 2) := by
            have h0 := smoothTransition.nonneg ((z.2 + 1) / 2)
            have h1 := smoothTransition.le_one ((z.2 + 1) / 2)
            rw [bendSlope, abs_mul, abs_of_pos (exp_pos _)]
            exact mul_le_of_le_one_left (exp_pos _).le (abs_le.2 ⟨by linarith, by linarith⟩)
          have : |w| ≤ exp (m * z.1) := by
            rw [← hRw z.1 z.2, abs_mul, abs_of_pos (hR z)]
            exact mul_le_mul_of_nonneg_left hb (hR z).le
          linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      · have hyδ1 : yδ ≤ R z * C := hηm.le_iff_le.1 (by
          simp only [G] at hy'; linarith [not_lt.1 hy'])
        have hR2 : 2 * ((n : ℝ) + 1) ≤ R z := by
          rw [hC_def, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hyδ1
          nlinarith
        calc (1 : ℝ) ≤ R z := by linarith
          _ ≤ exp (m * z.1) := exp_le_exp.2 (by nlinarith)
    have hhigh : exp (m * z.1) ≤ M := by
      rcases le_or_gt 1 |z.2| with hz | hz
      · exact (hfar hz).trans_le (hw.trans (le_max_left _ _))
      · refine le_trans ?_ (le_max_right _ _)
        rw [← hRw z.1 z.2, le_div_iff₀ hC]
        have : exp (z.2 ^ 2) ≤ exp 1 := exp_le_exp.2 (by nlinarith [abs_lt.1 hz])
        calc R z * exp (z.2 ^ 2) * C = R z * C * exp (z.2 ^ 2) := by ring
          _ ≤ |Y| * exp 1 := mul_le_mul (hy.trans (le_abs_self Y)) this (exp_pos _).le
              (abs_nonneg _)
    have hlo1 : 0 ≤ m * z.1 := one_le_exp_iff.1 hlow
    have hhi1 : m * z.1 ≤ log M := by rw [← log_exp (m * z.1)]; exact log_le_log (exp_pos _) hhigh
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_right hlo1 hm)]
    nlinarith

end Canon

end
