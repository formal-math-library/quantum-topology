import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing the first coordinate above minus one

An increasing change of the first coordinate that fixes every number above `-η` and takes only
values above `-1`, and the fact that an increasing change of a coordinate keeps the knot type.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Real Function

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- For `0 < η < 1` some increasing smooth function fixes `[-η, ∞)`, exceeds `-1` everywhere and
keeps negative numbers negative. -/
theorem exists_squeeze {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ (∀ x, -η ≤ x → g x = x) ∧
      (∀ x, -1 < g x) ∧ ∀ x, x < 0 → g x < 0 := by
  set a := (1 + η) / 2 with ha
  set c := (1 - a) / 2 with hc
  have hc0 : 0 < c := by simp only [c, a]; linarith
  set T : ℝ → ℝ := fun x => smoothTransition ((-η - x) / (a - η)) with hT
  set h : ℝ → ℝ := fun x => -1 + c * exp x with hh
  set g : ℝ → ℝ := fun x => (1 - T x) * x + T x * h x with hg
  have hden : 0 < a - η := by simp only [a]; linarith
  have hTs : ContDiff ℝ ∞ T :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hhs : ContDiff ℝ ∞ h := contDiff_const.add (contDiff_const.mul contDiff_exp)
  have hT0 : ∀ x, 0 ≤ T x := fun x => smoothTransition.nonneg _
  have hT1 : ∀ x, T x ≤ 1 := fun x => smoothTransition.le_one _
  have hTright : ∀ x, -η ≤ x → T x = 0 := fun x hx =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have hTleft : ∀ x, x ≤ -a → T x = 1 := fun x hx => smoothTransition.one_of_one_le <| by
    rw [le_div_iff₀ hden]; linarith
  have hgt : ∀ x, -1 < h x := fun x => by
    simp only [h]; linarith [mul_pos hc0 (exp_pos x)]
  have hle : ∀ x, -a ≤ x → x ≤ 0 → h x < x := fun x hx hx0 => by
    have : c * exp x ≤ c := mul_le_of_le_one_right hc0.le (exp_le_one_iff.2 hx0)
    simp only [h, c] at *
    simp only [a] at *
    linarith
  refine ⟨g, (((contDiff_const.sub hTs).mul contDiff_id).add (hTs.mul hhs)), fun x => ?_,
    fun x hx => by simp [hg, hTright x hx], fun x => ?_, fun x hx => ?_⟩
  · have hdT : HasDerivAt T (deriv T x) x := (hTs.differentiable (by simp) x).hasDerivAt
    have hdh : HasDerivAt h (c * exp x) x := by
      simpa [hh] using ((Real.hasDerivAt_exp x).const_mul c).const_add (-1 : ℝ)
    have hd : HasDerivAt g _ x := ((hdT.const_sub 1).mul (hasDerivAt_id' x)).add (hdT.mul hdh)
    rw [hd.deriv]
    have hkey : 0 ≤ deriv T x * (h x - x) := by
      by_cases hx : -a ≤ x ∧ x ≤ -η
      · refine mul_nonneg_of_nonpos_of_nonpos (Antitone.deriv_nonpos fun p q hpq => ?_) ?_
        · exact smoothTransition.monotone ((div_le_div_iff_of_pos_right hden).2 (by linarith))
        · linarith [hle x hx.1 (by linarith [hx.2])]
      · rw [not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · have : T =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Iio_mem_nhds hx] with y hy using hTleft y hy.le
          rw [this.deriv_eq]; simp
        · have : T =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Ioi_mem_nhds hx] with y hy using hTright y hy.le
          rw [this.deriv_eq]; simp
    have hpos : 0 < (1 - T x) + T x * (c * exp x) := by
      rcases eq_or_lt_of_le (hT0 x) with e | e
      · rw [← e]; norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith [hT1 x])
          (mul_pos e (mul_pos hc0 (exp_pos x)))
    linarith
  · rcases le_total x (-a) with hx | hx
    · simpa [hg, hTleft x hx] using hgt x
    · have h2 : -1 < x := by simp only [a] at hx; linarith
      have h3 := hgt x
      show -1 < (1 - T x) * x + T x * h x
      nlinarith [hT0 x, hT1 x, mul_nonneg (hT0 x) (le_of_lt (sub_pos.2 h3)),
        mul_nonneg (sub_nonneg.2 (hT1 x)) (le_of_lt (sub_pos.2 h2))]
  · have hneg : h x < 0 := by
      have : c * exp x ≤ c := mul_le_of_le_one_right hc0.le (exp_le_one_iff.2 hx.le)
      simp only [h]; simp only [c, a] at *; linarith
    show (1 - T x) * x + T x * h x < 0
    rcases eq_or_lt_of_le (hT0 x) with e | e
    · rw [← e]; linarith
    · nlinarith [mul_neg_of_pos_of_neg e hneg,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hT1 x)) hx.le]

/-- An increasing change of the first coordinate keeps the knot type. -/
theorem exists_firstCoord (K : Knot) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x, 0 < deriv g x) :
    ∃ M : Knot, (M.curve = fun t => !₂[g (K.curve t 0), K.curve t 1, K.curve t 2]) ∧
      K.type = M.type := by
  set G : ℝ → ℝ → ℝ := fun u x => (1 - smoothTransition u) * x + smoothTransition u * g x
  set H : ℝ → ℝ → E := fun u t => !₂[G u (K.curve t 0), K.curve t 1, K.curve t 2] with hH
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun t => K.curve t j := fun j =>
    contDiff_euclidean.1 K.contDiff_curve j
  have hGs : ContDiff ℝ ∞ (uncurry G) :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul (hg.comp contDiff_snd))
  have hHs : ContDiff ℝ ∞ (uncurry H) := contDiff_euclidean.2 fun j => by
    fin_cases j
    · exact hGs.comp (contDiff_fst.prodMk ((hc 0).comp contDiff_snd))
    · exact (hc 1).comp contDiff_snd
    · exact (hc 2).comp contDiff_snd
  have hfam : ∀ u, ∃ M : Knot, M.curve = H u := fun u => by
    set v := smoothTransition u
    have hv0 : 0 ≤ v := smoothTransition.nonneg u
    have hv1 : v ≤ 1 := smoothTransition.le_one u
    have hGd : ∀ x, HasDerivAt (G u) ((1 - v) * 1 + v * deriv g x) x := fun x =>
      ((hasDerivAt_id' x).const_mul _).add
        (((hg.differentiable (by simp)) x).hasDerivAt.const_mul _)
    have hGp : ∀ x, 0 < (1 - v) * 1 + v * deriv g x := fun x => by
      rcases eq_or_lt_of_le hv0 with e | e
      · rw [← e]; norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos e (hd x))
    have hGi : Injective (G u) :=
      (strictMono_of_deriv_pos fun x => by rw [(hGd x).deriv]; exact hGp x).injective
    have hu : ContDiff ℝ ∞ (uncurry H ∘ fun t => (u, t)) :=
      hHs.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨Knot.ofCurve (H u) hu (fun t => by simp [hH, K.periodic_curve t]) (fun t h0 => ?_)
      (fun s t e => ?_), rfl⟩
    · have hk := (K.contDiff_curve.differentiable (by simp) t).hasDerivAt
      have hj : ∀ j : Fin 3, HasDerivAt (fun s => H u s j) ((deriv (H u) t) j) t := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
          ((hHs.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞
            (uncurry H ∘ fun t => (u, t))).differentiable (by simp) t).hasDerivAt
      have hKj : ∀ j : Fin 3, HasDerivAt (fun s => K.curve s j) ((deriv K.curve t) j) t := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hk
      refine K.deriv_curve_ne_zero t ?_
      ext j
      fin_cases j
      · have e := (hj 0).unique
          ((by simpa [hH, Function.comp_def] using (hGd (K.curve t 0)).comp t (hKj 0)) :
            HasDerivAt (fun s => H u s 0) _ t)
        rw [h0] at e
        replace e := e.symm
        simp only [mul_eq_zero, PiLp.zero_apply] at e
        refine e.resolve_left fun h' => ?_
        linarith [hGp (K.curve t 0)]
      · have e := (hj 1).unique ((by simpa [hH] using hKj 1) : HasDerivAt (fun s => H u s 1) _ t)
        rw [h0] at e
        simpa using e.symm
      · have e := (hj 2).unique ((by simpa [hH] using hKj 2) : HasDerivAt (fun s => H u s 2) _ t)
        rw [h0] at e
        simpa using e.symm
    · refine K.coe_eq_of_curve_eq ?_
      ext j
      have ej := fun j : Fin 3 => congrArg (fun p : E => p j) e
      fin_cases j
      · exact hGi (by simpa [hH] using ej 0)
      · simpa [hH] using ej 1
      · simpa [hH] using ej 2
  obtain ⟨M, hM⟩ := hfam 1
  refine ⟨M, by rw [hM]; simp [hH, G, smoothTransition.one],
    Knot.type_eq_of_family (a := 0) (b := 1) hHs (fun u _ => hfam u) ?_ hM⟩
  funext t
  ext j
  fin_cases j <;> simp [hH, G, smoothTransition.zero]

end Canon.Tie
