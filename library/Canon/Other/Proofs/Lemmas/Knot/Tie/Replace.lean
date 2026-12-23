import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Replacing a short piece of a knot

A knot is changed on the parameters within `w` of a chosen one, where a new smooth curve takes
over; near the two ends of this window the new curve has to agree with the knot. A smooth family
of replacements that stay embedded keeps the knot type.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Knot

/-- The signed distance from `t₀` to the nearest translate of `t` by an integer. -/
def offset (t₀ t : ℝ) : ℝ := t - t₀ - round (t - t₀)

/-- The offset is the difference to a translate that is closer than half a period. -/
lemma offset_eq {t₀ t : ℝ} (k : ℤ) (h : |t - t₀ - k| < 1 / 2) :
    offset t₀ t = t - t₀ - k := by
  have h0 : round (t - t₀ - k) = 0 :=
    round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 h).1], (abs_lt.1 h).2⟩
  rw [round_sub_intCast, sub_eq_zero] at h0
  rw [offset, h0]

/-- The offset is at most half a period. -/
lemma abs_offset_le (t₀ t : ℝ) : |offset t₀ t| ≤ 1 / 2 := abs_sub_round (t - t₀)

/-- A knot is recovered from the offsets of its parameters. -/
lemma curve_add_offset (K : Knot) (t₀ t : ℝ) : K.curve (t₀ + offset t₀ t) = K.curve t := by
  rw [show t₀ + offset t₀ t = t - (round (t - t₀) : ℝ) * 1 by rw [offset]; ring]
  exact (K.periodic_curve.int_mul _).sub_eq t

/-- The offset does not see whole turns. -/
lemma offset_add_one (t₀ t : ℝ) : offset t₀ (t + 1) = offset t₀ t := by
  rw [offset, offset, show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
  push_cast; ring

/-- The knot with the curve `g` in place of its parameters at offset less than `w` from `t₀`. -/
def replaceFun (K : Knot) (t₀ w : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if |offset t₀ t| < w then g (offset t₀ t) else K.curve t

variable {K : Knot} {t₀ w w' : ℝ}

/-- Near a parameter inside the window the replacement is the new curve. -/
lemma replaceFun_of_mem (hw : w ≤ 1 / 2) {g : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (k : ℤ)
    (h : |t - t₀ - k| < w) : replaceFun K t₀ w g t = g (t - t₀ - k) := by
  rw [replaceFun, offset_eq k (h.trans_le hw), if_pos h]

/-- Away from the inner window the replacement is the knot. -/
lemma replaceFun_of_notMem {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (heq : ∀ s, w' ≤ |s| → |s| ≤ w → g s = K.curve (t₀ + s)) {t : ℝ}
    (h : w' ≤ |offset t₀ t|) : replaceFun K t₀ w g t = K.curve t := by
  rw [replaceFun]
  split_ifs with hlt
  · rw [heq _ h hlt.le, curve_add_offset]
  · rfl

/-- A smooth family of replacements is smooth. -/
theorem contDiff_replaceFun {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ (uncurry g)) (hw' : w' < w) (hw : w ≤ 1 / 2)
    (heq : ∀ u s, w' ≤ |s| → |s| ≤ w → g u s = K.curve (t₀ + s)) :
    ContDiff ℝ ∞ (uncurry fun u => replaceFun K t₀ w (g u)) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set k := round (p.2 - t₀) with hk
  by_cases hp : |p.2 - t₀ - k| < w
  · have hopen : IsOpen {q : ℝ × ℝ | |q.2 - t₀ - k| < w} :=
      isOpen_lt (by fun_prop) continuous_const
    have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 (q.2 - t₀ - k) :=
      hg.comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).sub contDiff_const))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact replaceFun_of_mem hw k hq
  · have hopen : IsOpen {q : ℝ × ℝ | w' < |q.2 - t₀ - k| ∧ |q.2 - t₀ - k| < 1 - w'} :=
      isOpen_Ioo.preimage (f := fun q : ℝ × ℝ => |q.2 - t₀ - k|) (by fun_prop)
    have hh : |p.2 - t₀ - k| ≤ 1 / 2 := abs_sub_round (p.2 - t₀)
    have hmem : w' < |p.2 - t₀ - k| ∧ |p.2 - t₀ - k| < 1 - w' :=
      ⟨hw'.trans_le (not_lt.1 hp), by linarith⟩
    refine (K.contDiff_curve.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    refine replaceFun_of_notMem (heq q.1) ?_
    rcases eq_or_ne (round (q.2 - t₀)) k with e | e
    · rw [offset, e]; exact hq.1.le
    · have h1 : (1 : ℝ) ≤ |(k : ℝ) - round (q.2 - t₀)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm e))
      have h2 : |(k : ℝ) - round (q.2 - t₀)| ≤ |q.2 - t₀ - k| + |offset t₀ q.2| := by
        rw [offset, show (k : ℝ) - round (q.2 - t₀) =
          -(q.2 - t₀ - k) + (q.2 - t₀ - round (q.2 - t₀)) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      linarith [hq.2]

/-- A replacement by a regular injective curve that meets the rest of the knot nowhere is a
knot. -/
theorem exists_replace {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) (hw' : w' < w)
    (hw : w ≤ 1 / 2) (heq : ∀ s, w' ≤ |s| → |s| ≤ w → g s = K.curve (t₀ + s))
    (hd : ∀ s, |s| < w → deriv g s ≠ 0)
    (hinj : ∀ s s', |s| < w → |s'| < w → g s = g s' → s = s')
    (havoid : ∀ s t, |s| < w → g s = K.curve t → |offset t₀ t| < w) :
    ∃ M : Knot, M.curve = replaceFun K t₀ w g := by
  have hsm : ContDiff ℝ ∞ (replaceFun K t₀ w g) :=
    (contDiff_replaceFun (g := fun _ => g) (hg.comp contDiff_snd) hw' hw fun _ => heq).comp
      (f := fun t => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id)
  refine ⟨ofCurve _ hsm (fun t => by simp [replaceFun, offset_add_one, K.periodic_curve t])
    (fun t => ?_) (fun a b hab => ?_), rfl⟩
  · set k := round (t - t₀)
    by_cases ht : |t - t₀ - k| < w
    · have hev : replaceFun K t₀ w g =ᶠ[𝓝 t] fun y => g (y - (t₀ + k)) := by
        filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - t₀ - k|) (by fun_prop)
          continuous_const).mem_nhds ht] with y hy
        rw [replaceFun_of_mem hw k hy, sub_sub]
      rw [hev.deriv_eq, deriv_comp_sub_const (f := g), ← sub_sub]
      exact hd _ ht
    · have hh : |t - t₀ - k| ≤ 1 / 2 := abs_sub_round (t - t₀)
      have hev : replaceFun K t₀ w g =ᶠ[𝓝 t] K.curve := by
        have hopen : IsOpen {y : ℝ | w' < |y - t₀ - k| ∧ |y - t₀ - k| < 1 - w'} :=
          isOpen_Ioo.preimage (f := fun y : ℝ => |y - t₀ - k|) (by fun_prop)
        filter_upwards [hopen.mem_nhds
          ⟨hw'.trans_le (not_lt.1 ht), by linarith [not_lt.1 ht]⟩] with y hy
        refine replaceFun_of_notMem heq ?_
        rcases eq_or_ne (round (y - t₀)) k with e | e
        · rw [offset, e]; exact hy.1.le
        · have h1 : (1 : ℝ) ≤ |(k : ℝ) - round (y - t₀)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm e))
          have h2 : |(k : ℝ) - round (y - t₀)| ≤ |y - t₀ - k| + |offset t₀ y| := by
            rw [offset, show (k : ℝ) - round (y - t₀) =
              -(y - t₀ - k) + (y - t₀ - round (y - t₀)) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          linarith [hy.2]
      rw [hev.deriv_eq]
      exact K.deriv_curve_ne_zero t
  · have key : offset t₀ a = offset t₀ b → (a : UnitAddCircle) = b := fun h => by
      rw [offset, offset] at h
      have : a = b + ((round (a - t₀) - round (b - t₀) : ℤ) : ℝ) := by push_cast; linarith
      rw [this, AddCircle.coe_add, add_eq_left]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨round (a - t₀) - round (b - t₀), by simp⟩
    simp only [replaceFun] at hab
    split_ifs at hab with ha hb hb
    · exact key (hinj _ _ ha hb hab)
    · exact absurd (havoid _ _ ha hab) hb
    · exact absurd (havoid _ _ hb hab.symm) ha
    · exact K.coe_eq_of_curve_eq hab

/-- The ends of a smooth family of replacements over the unit interval have one knot type. -/
theorem type_eq_of_replace_family {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ (uncurry g)) (hw' : w' < w) (hw : w ≤ 1 / 2)
    (heq : ∀ u s, w' ≤ |s| → |s| ≤ w → g u s = K.curve (t₀ + s))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s| < w → deriv (g u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', |s| < w → |s'| < w → g u s = g u s' → s = s')
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s| < w → g u s = K.curve t → |offset t₀ t| < w)
    {M₀ M₁ : Knot} (h₀ : M₀.curve = replaceFun K t₀ w (g 0))
    (h₁ : M₁.curve = replaceFun K t₀ w (g 1)) : M₀.type = M₁.type :=
  Knot.type_eq_of_family (contDiff_replaceFun hg hw' hw heq) (fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    exact exists_replace (hg.comp (contDiff_const.prodMk contDiff_id)) hw' hw (heq u)
      (hd u hu) (hinj u hu) (havoid u hu)) h₀ h₁

end Canon.Knot
