import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Changing a knot inside a window of parameters

A knot can be reparametrised without changing its type. It can also be changed by a vector
function supported in a short interval of parameters, as long as all the intermediate curves
stay regular and simple; the isotopy extension theorem then gives the same type.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

/-- The period one extension of a function of a parameter in `[-1/2, 1/2]`. -/
def periodize (d : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := d (t - round t)

namespace periodize

variable {d : ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℝ}

lemma periodic : Periodic (periodize d) 1 := fun t => by
  simp [periodize, round_add_one]

lemma eq_sub (hb : b < 1 / 2) (hd : ∀ t, b ≤ |t| → d t = 0) {t : ℝ} {n : ℤ}
    (h : |t - n| ≤ 1 / 2) : periodize d t = d (t - n) := by
  have h' := abs_sub_round t
  rcases eq_or_ne (round t) n with e | e
  · rw [periodize, e]
  · have h1 : (1 : ℝ) ≤ |(round t : ℝ) - n| := by
      have : (1 : ℤ) ≤ |round t - n| := Int.one_le_abs (sub_ne_zero.mpr e)
      exact_mod_cast this
    have h2 := abs_sub_le (round t : ℝ) t n
    rw [abs_sub_comm (round t : ℝ) t] at h2
    rw [periodize, hd _ (by linarith), hd _ (by linarith)]

lemma eq_of_abs_le (hb : b < 1 / 2) (hd : ∀ t, b ≤ |t| → d t = 0) {t : ℝ}
    (h : |t| ≤ 1 / 2) : periodize d t = d t := by
  simpa using eq_sub hb hd (n := 0) (by simpa using h)

lemma contDiff (hb : b < 1 / 2) (hs : ContDiff ℝ ∞ d) (hd : ∀ t, b ≤ |t| → d t = 0) :
    ContDiff ℝ ∞ (periodize d) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases h : |t - round t| < 1 / 2
  · have he : periodize d =ᶠ[𝓝 t] fun s => d (s - round t) := by
      have : ∀ᶠ s in 𝓝 t, |s - (round t : ℝ)| < 1 / 2 :=
        ((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const h
      filter_upwards [this] with s hs' using eq_sub hb hd hs'.le
    exact ((hs.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq he
  · have ht : b < |t - round t| := lt_of_lt_of_le hb (le_of_not_gt h)
    have hn : Continuous fun s : ℝ => |s - (round s : ℝ)| := by
      have : Continuous fun s : ℝ => ‖(s : UnitAddCircle)‖ :=
        continuous_norm.comp (AddCircle.continuous_mk' _)
      simpa [UnitAddCircle.norm_eq] using this
    have he : periodize d =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt hn.continuousAt ht] with s hs'
      exact hd _ hs'.le
    exact contDiffAt_const.congr_of_eventuallyEq he

end periodize

namespace Knot

/-- A knot run through another parameter. -/
def reparam (K : Knot) (h : CircleReparam) : Knot :=
  ofCurve (fun t => K.curve (h.toFun t)) (K.contDiff_curve.comp h.smooth)
    (fun t => by simp only [h.map_add_one]; exact K.periodic_curve _)
    (fun t => by
      have := ((K.contDiff_curve.differentiable (by simp) (h.toFun t)).hasDerivAt.scomp t
        (h.differentiable t).hasDerivAt).deriv
      rw [show (fun u => K.curve (h.toFun u)) = K.curve ∘ h.toFun from rfl, this]
      exact smul_ne_zero (h.deriv_pos t).ne' (K.deriv_curve_ne_zero _))
    (fun s t e => by
      obtain ⟨-, k, hk⟩ := K.1.eq_imp _ _ _ _ e
      rw [← h.map_add_int] at hk
      rw [h.strictMono.injective hk]
      simp)

lemma reparam_curve (K : Knot) (h : CircleReparam) (t : ℝ) :
    (K.reparam h).curve t = K.curve (h.toFun t) := rfl

lemma isIsotopic_reparam (K : Knot) (h : CircleReparam) : K.1.IsIsotopic (K.reparam h).1 :=
  type_eq_iff.mp <| type_eq_of_ambientIsotopy .refl h.symm fun t => by
    rw [reparam_curve]
    exact congrArg K.curve (h.toFun_symm t).symm

/-- Adding a vector function supported in the window `|t| < b` gives an isotopic knot, if all
the intermediate curves are regular and simple. -/
theorem exists_isIsotopic_window (K : Knot) {b : ℝ} (hb : b < 1 / 2) {d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : ContDiff ℝ ∞ d) (hd : ∀ t, b ≤ |t| → d t = 0)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ b → deriv K.curve t + u • deriv d t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s| < b → |t| ≤ 1 / 2 →
      K.curve s + u • d s = K.curve t + u • d t → s = t) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧
      ∀ t, |t| ≤ 1 / 2 → K'.curve t = K.curve t + d t := by
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => K.curve t + u • periodize d t with hH
  have hP := periodize.contDiff hb hs hd
  have hHs : ContDiff ℝ ∞ (uncurry H) :=
    (K.contDiff_curve.comp contDiff_snd).add (contDiff_fst.smul (hP.comp contDiff_snd))
  have hper : ∀ u, Periodic (H u) 1 := fun u t => by
    simp only [hH, K.periodic_curve t, periodize.periodic t]
  have hred : ∀ u t, H u (t - round t) = H u t := fun u t => by
    simpa using ((hper u).int_mul (round t)).sub_eq t
  have hmem : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ J : Knot, J.curve = H u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hsm : ContDiff ℝ ∞ (H u) := K.contDiff_curve.add (ContDiff.const_smul u hP)
    have hreg' : ∀ t, |t| ≤ 1 / 2 → deriv (H u) t ≠ 0 := by
      intro t ht
      rcases le_or_gt |t| b with hb' | hb'
      · have he : H u =ᶠ[𝓝 t] fun s => K.curve s + u • d s := by
          have : ∀ᶠ s in 𝓝 t, |s| < 1 / 2 :=
            continuous_abs.continuousAt.eventually_lt_const (hb'.trans_lt hb)
          filter_upwards [this] with s hs'
          simp only [hH, periodize.eq_of_abs_le hb hd hs'.le]
        rw [he.deriv_eq]
        have := ((K.contDiff_curve.differentiable (by simp) t).hasDerivAt.add
          ((hs.differentiable (by simp) t).hasDerivAt.const_smul u)).deriv
        rw [show (fun s => K.curve s + u • d s) = K.curve + u • d from rfl, this]
        exact hreg u hu t hb'
      · have he : H u =ᶠ[𝓝 t] K.curve := by
          have h1 : ∀ᶠ s in 𝓝 t, b < |s| :=
            continuousAt_const.eventually_lt continuous_abs.continuousAt hb'
          have h2 : ∀ᶠ s in 𝓝 t, |s| < 1 - b :=
            continuous_abs.continuousAt.eventually_lt_const (by linarith)
          filter_upwards [h1, h2] with s hs1 hs2
          have : periodize d s = 0 := by
            rcases le_or_gt |s| (1 / 2) with h | h
            · rw [periodize.eq_of_abs_le hb hd h, hd s hs1.le]
            · refine hd _ ?_
              have := abs_sub_abs_le_abs_sub (round s : ℝ) s
              rw [abs_sub_comm (round s : ℝ) s] at this
              rcases eq_or_ne (round s) 0 with e | e
              · simp [e] at this ⊢; linarith
              · have h1 : (1 : ℝ) ≤ |(round s : ℝ)| := by exact_mod_cast Int.one_le_abs e
                linarith
          simp [hH, this]
        rw [he.deriv_eq]
        exact K.deriv_curve_ne_zero t
    have hdper : ∀ t, deriv (H u) t = deriv (H u) (t - round t) := fun t => by
      rw [← deriv_comp_sub_const]
      congr 1
      funext s
      simpa using (((hper u).int_mul (round t)).sub_eq s).symm
    refine ⟨ofCurve (H u) hsm (hper u)
      (fun t => hdper t ▸ hreg' _ (abs_sub_round t)) fun s t e => ?_, rfl⟩
    rw [← hred u s, ← hred u t] at e
    have es := periodize.eq_of_abs_le hb hd (abs_sub_round s)
    have et := periodize.eq_of_abs_le hb hd (abs_sub_round t)
    simp only [hH, es, et] at e
    have key : ((s - round s : ℝ) : UnitAddCircle) = ((t - round t : ℝ) : UnitAddCircle) := by
      by_cases h1 : |s - round s| < b
      · rw [hinj u hu _ _ h1 (abs_sub_round t) e]
      by_cases h2 : |t - round t| < b
      · rw [hinj u hu _ _ h2 (abs_sub_round s) e.symm]
      refine K.coe_eq_of_curve_eq ?_
      simpa [hd _ (le_of_not_gt h1), hd _ (le_of_not_gt h2)] using e
    simpa [AddCircle.coe_sub, show ∀ n : ℤ, ((n : ℝ) : UnitAddCircle) = 0 from
      fun n => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp⟩] using key
  obtain ⟨K', hK'⟩ := hmem 1 right_mem_uIcc
  refine ⟨K', type_eq_iff.mp (type_eq_of_family hHs hmem (a := 0) (b := 1)
    (by funext t; simp [hH]) hK'), fun t ht => ?_⟩
  simp [hK', hH, periodize.eq_of_abs_le hb hd ht]

end Knot

end Canon
