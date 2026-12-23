import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.LevelDiscCircle
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.InnerSweep
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.StraightMeridian

/-!
# The graph with opposite turns bounds a disc crossed once

At the turn `3/2` along the inner circle the disc inside the torus of the top level meets the chord
of the model knot. Leaned so that it crosses the chord, the disc becomes a horizontal one in
coordinates in which the chord is vertical. So its boundary, framed along the time, is a meridian
of the knot beside every link outside the torus, and so is the graph that turns back once at zero
and once at one half.

## Main definitions

* `Canon.PretzelTwoThree.meridianChart`: coordinates in which the chord is vertical.

## Main results

* `Canon.PretzelTwoThree.exists_isMeridianExtension_union_meridianGraph`
* `Canon.PretzelTwoThree.exists_isMeridianExtension_graphStackClass`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

/-- The chord is on the knot. -/
theorem innerPoint_mem {x : ℝ × ℂ} (hx : ‖x.2‖ < 3 / 5) (hre : x.2.re = 0) (k : ℤ)
    (hk : x.1 = 1 / 2 + chordShift x.2.im + k) : innerPoint x ∈ (modelKnot n).1.image := by
  have h1 : ‖x.2‖ < 1 := hx.trans (by norm_num)
  have hq : (toSphereThree (innerPoint x)).1 2 ^ 2 + (toSphereThree (innerPoint x)).1 3 ^ 2 <
      9 / 25 := by
    rw [side_sq_innerPoint h1]
    nlinarith [norm_nonneg x.2]
  have hn : ‖x.2‖ ^ 2 = x.2.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
  have e : (toSphereThree (innerPoint x)).1 = chordVector x.2.im := by
    rw [← pairVector_pairCoord (toSphereThree (innerPoint x)).1,
      show pairCoord (toSphereThree (innerPoint x)).1 = innerPair x from spacePair_innerPoint h1]
    have hc : cos (2 * π * x.1) = -cos (2 * π * chordShift x.2.im) := by
      rw [hk, show 2 * π * (1 / 2 + chordShift x.2.im + k) =
        2 * π * chordShift x.2.im + π + k * (2 * π) by ring, cos_add_int_mul_two_pi, cos_add_pi]
    have hs : sin (2 * π * x.1) = -sin (2 * π * chordShift x.2.im) := by
      rw [hk, show 2 * π * (1 / 2 + chordShift x.2.im + k) =
        2 * π * chordShift x.2.im + π + k * (2 * π) by ring, sin_add_int_mul_two_pi, sin_add_pi]
    ext i
    fin_cases i <;> simp [pairVector, innerPair, chordVector, unitLoop_eq, Complex.exp_re,
      Complex.exp_im, hn, hc, hs, hre]
  obtain ⟨p, hp, ep⟩ := (mem_sphereImage_modelKnot_iff (n := n) hq).2 (by rw [e]; rfl)
  exact toSphereThree_injective ep ▸ hp

lemma chordShift_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ chordShift s := by
  rw [chordShift, step_of_le (a := 1 / 10) (b := 1 / 5) (t := -s) (by norm_num) (by linarith)]
  linarith [step_nonneg (1 / 10) (1 / 5) s]

/-- Near the inner circle the time runs away from it. -/
lemma straightField_eq_fderiv_innerPoint {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (22 / 100)) (u w : ℝ) :
    straightField n (u, w, θ) = fderiv ℝ innerPoint (innerCoords θ (u, w))
      (0, ((19 / 20 * (cos (π * θ) * π) : ℝ) : ℂ) * unitLoop w) := by
  have hl : HasDerivAt (fun s : ℝ => (u, w, s)) (0, 0, 1) θ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have h1 := (((contDiff_straightPoint (n := n)).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt (f := fun s : ℝ => (u, w, s)) θ hl)
  have hc : HasDerivAt (fun s : ℝ => innerCoords s (u, w))
      (0, ((19 / 20 * (cos (π * θ) * π) : ℝ) : ℂ) * unitLoop w) θ :=
    (hasDerivAt_const θ u).prodMk ((hasDerivAt_knotRadius θ).ofReal_comp.mul_const _)
  have hlt : ‖(innerCoords θ (u, w)).2‖ < 1 := by
    simp [innerCoords, norm_unitLoop]
    exact (abs_knotRadius_le θ).trans_lt (by norm_num)
  have h2 := ((contDiffAt_innerPoint hlt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => innerCoords s (u, w)) θ hc
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
  exact straightPoint_eq_innerPoint hs.1.le hs.2.le (u, w)

/-- A smooth field along a closed curve of the inner coordinates gives a framed knot in space. -/
lemma isSpaceKnot_innerPoint {c v : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hlt : ∀ t, ‖(c t).2‖ < 1) (hper : ∀ t, c (t + 1) = c t ∧ v (t + 1) = v t)
    (hinj : ∀ s t, (c s).2 = (c t).2 → ∀ k : ℤ, (c s).1 = (c t).1 + k → ∃ m : ℤ, t = s + m)
    (hind : ∀ t, LinearIndependent ℝ ![deriv c t, v t]) :
    Skein.IsSpaceKnot (fun t => innerPoint (c t)) fun t => fderiv ℝ innerPoint (c t) (v t) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_innerPoint (hlt t)).comp (f := c) t hc.contDiffAt,
    ((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_innerPoint hx).contDiffWithinAt)
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {x : ℝ × ℂ | ‖x.2‖ < 1})
      le_rfl).comp_contDiff hc hlt).clm_apply hv,
    fun t => ⟨by rw [(hper t).1], by rw [(hper t).1, (hper t).2]⟩, fun s t e => ?_, fun t => ?_⟩
  · obtain ⟨e2, k, e1⟩ := eq_of_innerPoint_eq (hlt s) (hlt t) e
    exact hinj s t e2 k e1
  · rw [show deriv (fun t => innerPoint (c t)) t = fderiv ℝ innerPoint (c t) (deriv c t) from
      (((contDiffAt_innerPoint (hlt t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable (by simp) t).hasDerivAt).deriv, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (hind t) a b (fderiv_innerPoint_eq_zero (hlt t) hab)

/-- The inner coordinates of a point of space: the chord is the third axis. -/
def meridianCoords (q : E) : ℝ × ℂ := (3 / 2 + chordShift (q 2) + q 1, ⟨q 0, q 2⟩)

/-- Coordinates near the inner circle in which the chord is vertical. -/
def meridianChart (q : E) : E := innerPoint (meridianCoords q)

/-- The domain of the coordinates inside the torus of the top level. -/
def meridianDomain : Set E := {q | ‖(meridianCoords q).2‖ < topRadius ∧ |q 1| < 1 / 2}

lemma contDiff_meridianCoords : ContDiff ℝ ∞ meridianCoords := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((contDiff_const.add (contDiff_chordShift.comp (h 2))).add (h 1)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((h 0).prodMk (h 2)))

lemma injective_fderiv_meridianCoords (q : E) : Injective (fderiv ℝ meridianCoords q) := by
  set ρ : ℝ × ℂ → E := fun x => !₂[x.2.re, x.1 - 3 / 2 - chordShift x.2.im, x.2.im]
  have hρ : ContDiff ℝ ∞ ρ := contDiff_euclidean.2 fun i => by
    have := contDiff_chordShift.comp
      (Complex.imCLM.contDiff.comp (contDiff_snd (E := ℝ) (F := ℂ) (n := ∞)))
    fin_cases i
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact (contDiff_fst.sub contDiff_const).sub this
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  have hid : ρ ∘ meridianCoords = id := funext fun v => by
    ext i
    fin_cases i <;> simp [ρ, meridianCoords]
    ring
  have h := fderiv_comp q (hρ.differentiable (by simp) _)
    (contDiff_meridianCoords.differentiable (by simp) q)
  rw [hid, fderiv_id] at h
  intro v w e
  have e' := congrArg (fderiv ℝ ρ (meridianCoords q)) e
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at e'
  exact e'

/-- The circle at the turn `3/2`, framed along the time, is a meridian beside every link outside
the top torus. -/
theorem exists_isMeridianExtension_union_meridianGraph
    {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, topRadius ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν : IsStraightBand n ν (levelCurve (18 / 100) (graphLoop fun _ => (3 / 2 : ℝ))))
    (hd : Disjoint L.image ν.image) :
    ∃ U, (modelKnot n).IsMeridianExtension L U ∧ (L.union ν hd).IsIsotopic U := by
  have hr := topRadius_mem
  set r := topRadius
  set K' : ℝ := 19 / 20 * (cos (π * (18 / 100)) * π)
  have hK' : 0 < K' := by
    have : 0 < cos (π * (18 / 100)) :=
      cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    positivity
  set σ : ℝ → ℝ := smoothTransition
  have hσ : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  have hσ0 : ∀ s, 0 ≤ σ s := smoothTransition.nonneg
  have hσ1 : ∀ s, σ s ≤ 1 := smoothTransition.le_one
  have hang : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hsq := fun t : ℝ => sin_sq_add_cos_sq (2 * π * t)
  -- the family of curves
  set c : ℝ × ℝ → ℝ × ℂ := fun x => (3 / 2 - σ x.1 * (1 / 8) * sin (2 * π * x.2),
    Complex.equivRealProdCLM.symm (((1 - σ x.1) * r + σ x.1 * (1 / 8)) * cos (2 * π * x.2),
      (1 - σ x.1) * r * sin (2 * π * x.2)))
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => sin (2 * π * x.2) := by fun_prop
  have hcs : ContDiff ℝ ∞ fun x : ℝ × ℝ => cos (2 * π * x.2) := by fun_prop
  have hσ' : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 := hσ.comp contDiff_fst
  have hc : ContDiff ℝ ∞ c := (contDiff_const.sub ((hσ'.mul contDiff_const).mul hs)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (((((contDiff_const.sub hσ').mul contDiff_const).add (hσ'.mul contDiff_const)).mul hcs).prodMk
        (((contDiff_const.sub hσ').mul contDiff_const).mul hs)))
  have hρ : ∀ s, 0 < (1 - σ s) * r + σ s * (1 / 8) ∧
      (1 - σ s) * r + σ s * (1 / 8) ≤ r := fun s => by
    constructor <;> nlinarith [hσ0 s, hσ1 s, hr.1, hr.2]
  have hle : ∀ x, ‖(c x).2‖ ≤ r := fun x => by
    refine pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith [hr.1]) two_ne_zero |>.1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    have h1 := pow_le_pow_left₀ (hρ x.1).1.le (hρ x.1).2 2
    have h2 : ((1 - σ x.1) * r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀
      (mul_nonneg (by linarith [hσ1 x.1]) (by linarith [hr.1]))
      (mul_le_of_le_one_left (by linarith [hr.1]) (by linarith [hσ0 x.1])) 2
    nlinarith [hsq x.2, sq_nonneg (sin (2 * π * x.2)), sq_nonneg (cos (2 * π * x.2))]
  have hlt : ∀ x, ‖(c x).2‖ < 1 := fun x => (hle x).trans_lt (by linarith [hr.2])
  have hder : ∀ s t, deriv (fun t => c (s, t)) t = (-(σ s * (1 / 8) * (cos (2 * π * t) * (2 * π))),
      Complex.equivRealProdCLM.symm (((1 - σ s) * r + σ s * (1 / 8)) * (-sin (2 * π * t) * (2 * π)),
        (1 - σ s) * r * (cos (2 * π * t) * (2 * π)))) := fun s t =>
    (((hang t).sin.const_mul (σ s * (1 / 8))).const_sub (3 / 2)).prodMk
      (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
        (((hang t).cos.const_mul ((1 - σ s) * r + σ s * (1 / 8))).prodMk
          ((hang t).sin.const_mul ((1 - σ s) * r)))) |>.deriv
  have hper : ∀ s t, c (s, t + 1) = c (s, t) := fun s t => by
    simp [c, mul_add, cos_add_two_pi, sin_add_two_pi]
  have hinj : ∀ s a b, (c (s, a)).2 = (c (s, b)).2 → ∀ k : ℤ,
      (c (s, a)).1 = (c (s, b)).1 + k → ∃ m : ℤ, b = a + m := fun s a b e k e1 => by
    simp only [c] at e e1
    have e' := Complex.equivRealProdCLM.symm.injective e
    simp only [Prod.mk.injEq] at e'
    have ec := mul_left_cancel₀ (hρ s).1.ne' e'.1
    have hes : sin (2 * π * a) = sin (2 * π * b) := by
      rcases (hσ1 s).lt_or_eq with h | h
      · exact mul_left_cancel₀ (mul_ne_zero (by linarith) (by linarith [hr.1])) e'.2
      · rw [h] at e1
        have hk : k = 0 := by
          have ha := abs_le.1 (abs_sin_le_one (2 * π * a))
          have hb := abs_le.1 (abs_sin_le_one (2 * π * b))
          have a1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ha.2, hb.1]
          have a2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ha.1, hb.2]
          have := Int.cast_lt.1 a1
          have := Int.cast_lt.1 a2
          omega
        rw [hk] at e1
        push_cast at e1
        linarith
    obtain ⟨m, hm⟩ := exists_int_of_cos_sin ec hes
    exact ⟨-m, by push_cast; linarith⟩
  have hoff : ∀ x, innerPoint (c x) ∉ (modelKnot n).1.image := fun x =>
    innerPoint_notMem ((hle x).trans_lt hr.2) fun hre e => by
      simp only [c, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im] at hre e
      have hcz := (mul_eq_zero.1 hre).resolve_left (hρ x.1).1.ne'
      have hsin : sin (2 * π * x.2) = 1 ∨ sin (2 * π * x.2) = -1 :=
        sq_eq_one_iff.1 (by simpa [hcz] using hsq x.2)
      set d := chordShift ((1 - σ x.1) * r)
      have hd0 : 0 < σ x.1 * (1 / 8) + d ∧ σ x.1 * (1 / 8) + d < 1 := by
        have hnn : 0 ≤ (1 - σ x.1) * r := mul_nonneg (by linarith [hσ1 x.1]) (by linarith [hr.1])
        have h1 := chordShift_nonneg hnn
        have h2 := (chordShift_mem ((1 - σ x.1) * r)).2
        refine ⟨?_, by linarith [hσ1 x.1]⟩
        rcases (hσ0 x.1).lt_or_eq with h | h
        · linarith [show 0 < σ x.1 * (1 / 8) by positivity]
        · simp only [d, ← h, sub_zero, one_mul, zero_mul, zero_add]
          rw [chordShift_of_ge hr.1.le]
          norm_num
      have hfl := Int.fract_add_floor (3 / 2 - σ x.1 * (1 / 8) * sin (2 * π * x.2))
      set k : ℤ := ⌊3 / 2 - σ x.1 * (1 / 8) * sin (2 * π * x.2)⌋
      rw [e] at hfl
      rcases hsin with h | h <;> simp only [h, mul_one, mul_neg, chordShift_neg] at hfl <;>
        rcases le_or_gt k 0 with hk | hk
      · linarith [show (k : ℝ) ≤ 0 from mod_cast hk]
      · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ k by omega) with hk | hk
        · rw [← hk] at hfl; push_cast at hfl; linarith
        · linarith [show (2 : ℝ) ≤ k from mod_cast hk]
      · linarith [show (k : ℝ) ≤ 0 from mod_cast hk]
      · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ k by omega) with hk | hk
        · rw [← hk] at hfl; push_cast at hfl; linarith
        · linarith [show (2 : ℝ) ≤ k from mod_cast hk]
  have hmissL : ∀ x, ∀ p ∈ L.image, toSphereThree (innerPoint (c x)) ≠ p.1 := fun x p hp e => by
    have := hL p hp
    rw [← e, side_sq_innerPoint (hlt x)] at this
    exact absurd (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2) (not_le.2 this)
  have hW : ∀ {v d : ℝ × ℝ → ℝ × ℂ}, ContDiff ℝ ∞ v → ContDiff ℝ ∞ d →
      (∀ x, ‖(d x).2‖ < 1) → ContDiff ℝ ∞ fun x => fderiv ℝ innerPoint (d x) (v x) :=
    fun hv hd h => ((ContDiffOn.fderiv_of_isOpen
      (fun _ hx => (contDiffAt_innerPoint hx).contDiffWithinAt)
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {x : ℝ × ℂ | ‖x.2‖ < 1})
      le_rfl).comp_contDiff hd h).clm_apply hv
  have hP : ∀ {d : ℝ × ℝ → ℝ × ℂ}, ContDiff ℝ ∞ d → (∀ x, ‖(d x).2‖ < 1) →
      ContDiff ℝ ∞ fun x => innerPoint (d x) := fun {d} (hd : ContDiff ℝ ∞ d) h =>
    contDiff_iff_contDiffAt.2 fun x =>
      (contDiffAt_innerPoint (h x)).comp (f := d) x hd.contDiffAt
  -- the first stage turns the field, the second moves the curve
  set c₀ : ℝ × ℝ → ℝ × ℂ := fun x => c (0, x.2)
  have hc₀ : ContDiff ℝ ∞ c₀ := hc.comp (contDiff_const.prodMk contDiff_snd)
  set v₀ : ℝ × ℝ → ℝ × ℂ := fun x => (σ x.1, (((1 - σ x.1) * K' : ℝ) : ℂ) * unitLoop x.2)
  have hv₀ : ContDiff ℝ ∞ v₀ := hσ'.prodMk ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.sub hσ').mul contDiff_const)).mul (contDiff_unitLoop.comp contDiff_snd))
  set v : ℝ × ℝ → ℝ × ℂ := fun x => (1 - σ x.1, (σ x.1 : ℂ) * Complex.I)
  have hv : ContDiff ℝ ∞ v := (contDiff_const.sub hσ').prodMk
    ((Complex.ofRealCLM.contDiff.comp hσ').mul contDiff_const)
  have hσz : σ 0 = 0 := smoothTransition.zero_of_nonpos le_rfl
  have hσo : σ 1 = 1 := smoothTransition.one_of_one_le le_rfl
  have hk₀ : ∀ s, Skein.IsSpaceKnot (fun t => innerPoint (c₀ (s, t)))
      fun t => fderiv ℝ innerPoint (c₀ (s, t)) (v₀ (s, t)) := fun s => by
    refine isSpaceKnot_innerPoint (hc₀.comp (contDiff_prodMk_right s))
      (hv₀.comp (contDiff_prodMk_right s)) (fun t => hlt _)
      (fun t => ⟨hper 0 t, by simp [v₀, unitLoop_add, show unitLoop 1 = 1 by simp [unitLoop_eq]]⟩)
      (hinj 0) fun t => LinearIndependent.pair_iff.2 fun a b e => ?_
    rw [show deriv (fun t => c₀ (s, t)) t = deriv (fun t => c (0, t)) t from rfl, hder] at e
    simp only [hσz, v₀, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Complex.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    simp [unitLoop_eq, Complex.exp_re, Complex.exp_im] at e1 e2 e3
    have ha : a * r * (2 * π) = 0 := by
      linear_combination (-sin (2 * π * t)) * e2 + cos (2 * π * t) * e3 -
        a * r * (2 * π) * hsq t
    have ha0 : a = 0 := by
      simpa [pi_ne_zero, (show r ≠ 0 by linarith [hr.1])] using ha
    have hb : b * ((1 - σ s) * K') = 0 := by
      subst ha0
      linear_combination cos (2 * π * t) * e2 + sin (2 * π * t) * e3 -
        b * ((1 - σ s) * K') * hsq t
    refine ⟨ha0, ?_⟩
    rcases e1 with h | h
    · exact h
    · simpa [h, hK'.ne'] using hb
  have hk : ∀ s, Skein.IsSpaceKnot (fun t => innerPoint (c (s, t)))
      fun t => fderiv ℝ innerPoint (c (s, t)) (v (s, t)) := fun s => by
    refine isSpaceKnot_innerPoint (hc.comp (contDiff_prodMk_right s))
      (hv.comp (contDiff_prodMk_right s)) (fun t => hlt _) (fun t => ⟨hper s t, rfl⟩)
      (hinj s) fun t => LinearIndependent.pair_iff.2 fun a b e => ?_
    rw [hder] at e
    simp only [v, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Complex.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    simp at e1 e2 e3
    have hcase : a = 0 := by
      by_contra ha
      have hs0 : sin (2 * π * t) = 0 := by
        rcases e2 with h | h | h
        exacts [absurd h ha, absurd h fun h' => by linarith [(hρ s).1], h]
      have hc2 : cos (2 * π * t) ^ 2 = 1 := by simpa [hs0] using hsq t
      have : a * (cos (2 * π * t) * (2 * π)) *
          (σ s * σ s * (1 / 8) + (1 - σ s) * (1 - σ s) * r) = 0 := by
        linear_combination (1 - σ s) * e3 - σ s * e1
      have hpos : 0 < σ s * σ s * (1 / 8) + (1 - σ s) * (1 - σ s) * r := by
        rcases (hσ0 s).lt_or_eq with h | h
        · have : 0 ≤ (1 - σ s) * (1 - σ s) * r :=
            mul_nonneg (mul_self_nonneg _) (by linarith [hr.1])
          have : 0 < σ s * σ s * (1 / 8) := by positivity
          linarith
        · rw [← h]; simp; linarith [hr.1]
      have hc0 : cos (2 * π * t) ≠ 0 := fun h => by norm_num [h] at hc2
      simp [ha, hc0, pi_ne_zero] at this
      linarith
    subst hcase
    refine ⟨rfl, ?_⟩
    rcases (hσ0 s).lt_or_eq with h | h
    · simpa [h.ne'] using e3
    · simpa [← h] using e1
  obtain ⟨μ₀, hμ₀⟩ := (modelKnot n).exists_isSpaceBand (hk 0) fun t => hoff (0, t)
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand (hk 1) fun t => hoff (1, t)
  have hdμ₀ : Disjoint L.image μ₀.image := hμ₀.disjoint fun t => hmissL (0, t)
  have hdμ₁ : Disjoint L.image μ₁.image := hμ₁.disjoint fun t => hmissL (1, t)
  have hstart : ∀ t, c (0, t) = innerCoords (18 / 100) (3 / 2, t) := fun t => by
    simp only [c, hσz, innerCoords]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;>
      simp [unitLoop_eq, Complex.exp_re, Complex.exp_im, r, topRadius]
  have turn : (L.union ν hd).IsIsotopic (L.union μ₀ hdμ₀) := by
    refine (modelKnot n).isIsotopic_union_of_family (fun x => innerPoint (c₀ x))
      (fun x => fderiv ℝ innerPoint (c₀ x) (v₀ x)) (hP hc₀ fun x => hlt _)
      (hW hv₀ hc₀ fun x => hlt _) (fun s _ => hk₀ s) (fun s _ t => hoff _)
      (fun s _ t => hmissL _) ?_ ?_ hd hdμ₀
    · have e₁ : (fun t => innerPoint (c₀ (0, t))) = fun t => straightPoint n
          (levelCurve (18 / 100) (graphLoop fun _ => (3 / 2 : ℝ)) t) := funext fun t => by
        simp only [c₀, hstart, levelCurve, graphLoop]
        exact (straightPoint_eq_innerPoint (by norm_num) (by norm_num) (3 / 2, t)).symm
      have e₂ : (fun t => fderiv ℝ innerPoint (c₀ (0, t)) (v₀ (0, t))) = fun t => straightField n
          (levelCurve (18 / 100) (graphLoop fun _ => (3 / 2 : ℝ)) t) := funext fun t => by
        simp only [c₀, hstart, levelCurve, graphLoop, v₀, hσz, sub_zero, one_mul]
        exact (straightField_eq_fderiv_innerPoint ⟨by norm_num, by norm_num⟩ _ _).symm
      show (modelKnot n).IsSpaceBand ν (fun t => innerPoint (c₀ (0, t)))
        fun t => fderiv ℝ innerPoint (c₀ (0, t)) (v₀ (0, t))
      rw [e₁, e₂]
      exact hν
    · convert hμ₀ using 2 with t
      simp [v₀, v, c₀, hσz, hσo]
  have move : (L.union μ₀ hdμ₀).IsIsotopic (L.union μ₁ hdμ₁) :=
    (modelKnot n).isIsotopic_union_of_family (fun x => innerPoint (c x))
      (fun x => fderiv ℝ innerPoint (c x) (v x)) (hP hc hlt) (hW hv hc hlt) (fun s _ => hk s)
      (fun s _ t => hoff _) (fun s _ t => hmissL _) hμ₀ hμ₁ hdμ₀ hdμ₁
  -- the chart
  have hdom : ∀ q ∈ meridianDomain, ‖(meridianCoords q).2‖ < 1 := fun q hq => by
    linarith [hq.1, hr.2]
  have hcircle : ∀ z : ℂ, meridianCoords ((0 : E) + Skein.horizontalVec z) =
      (3 / 2 + z.im, (z.re : ℂ)) := fun z => by
    simp [meridianCoords, chordShift_of_abs_le (r := 0) (by norm_num), Complex.ext_iff]
  refine ((modelKnot n).exists_isMeridianExtension_union_chartCircle
    (Φ := meridianChart) (W := meridianDomain) (q₀ := 0) (r := (1 / 8 : ℝ)) (L := L) (μ := μ₁)
    ((isOpen_lt (contDiff_meridianCoords.continuous.snd.norm) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const))
    (fun q hq => ((contDiffAt_innerPoint (hdom q hq)).comp (f := meridianCoords) q
      contDiff_meridianCoords.contDiffAt).contDiffWithinAt)
    (fun p hp q hq e => ?_) (fun q hq => ?_) (by norm_num) (fun z hz => ?_) (fun q hq => ?_)
    (fun p hp q hq e => ?_) ?_ hdμ₁).imp
      fun U h => ⟨h.1, .trans _ _ _ (.trans _ _ _ turn move) h.2⟩
  · obtain ⟨e2, k, e1⟩ := eq_of_innerPoint_eq (hdom p hp) (hdom q hq) e
    simp [meridianCoords, Complex.ext_iff] at e2 e1
    rw [e2.2] at e1
    have a1 : ((-1 : ℤ) : ℝ) < k := by
      push_cast; linarith [(abs_lt.1 hp.2).1, (abs_lt.1 hq.2).2]
    have a2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_lt.1 hp.2).2, (abs_lt.1 hq.2).1]
    have := Int.cast_lt.1 a1
    have := Int.cast_lt.1 a2
    obtain rfl : k = 0 := by omega
    push_cast at e1
    ext i
    fin_cases i
    exacts [e2.1, by show p 1 = q 1; linarith, e2.2]
  · show Injective (fderiv ℝ (innerPoint ∘ meridianCoords) q)
    rw [fderiv_comp q ((contDiffAt_innerPoint (hdom q hq)).differentiableAt (by simp))
      (contDiff_meridianCoords.differentiable (by simp) q)]
    intro a b e
    refine injective_fderiv_meridianCoords q (sub_eq_zero.1
      (fderiv_innerPoint_eq_zero (hdom q hq) ?_))
    rw [map_sub]
    exact sub_eq_zero.2 e
  · refine ⟨?_, ?_⟩
    · rw [hcircle, Complex.norm_real, Real.norm_eq_abs]
      linarith [(Complex.abs_re_le_norm z).trans hz, hr.1]
    · have := (Complex.abs_im_le_norm z).trans hz
      simp only [zero_add, Skein.horizontalVec_apply]
      simp
      linarith
  · rw [sub_zero, Skein.horizontalPart_apply, Complex.ext_iff]
    constructor
    · intro hm
      by_contra h
      refine innerPoint_notMem (hq.1.trans hr.2) (fun hre e => h ⟨?_, ?_⟩) hm
      · simpa [meridianCoords] using hre
      · have hfl := Int.fract_add_floor (meridianCoords q).1
        set k : ℤ := ⌊(meridianCoords q).1⌋
        rw [e] at hfl
        simp [meridianCoords] at hfl ⊢
        have a1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [(abs_lt.1 hq.2).1]
        have a2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.1 hq.2).2]
        have := Int.cast_lt.1 a1
        have := Int.cast_lt.1 a2
        obtain hk : k = 1 := by omega
        rw [hk] at hfl
        push_cast at hfl
        linarith
    · rintro ⟨h0, h1⟩
      simp at h0 h1
      refine innerPoint_mem (hq.1.trans hr.2) (by simp [meridianCoords, h0]) 1 ?_
      simp [meridianCoords, h1]
      ring
  · have := hL p hp
    rw [← e, show meridianChart q = innerPoint (meridianCoords q) from rfl,
      side_sq_innerPoint (hdom q hq)] at this
    nlinarith [norm_nonneg (meridianCoords q).2, hq.1]
  · have hend : ∀ t, meridianCoords
        ((0 : E) + Skein.horizontalVec (((1 / 8 : ℝ) : ℂ) * unitLoop t)) = c (1, -t) := fun t => by
      have hu : unitLoop t = ⟨cos (2 * π * t), sin (2 * π * t)⟩ := Complex.ext
        (by rw [unitLoop_eq, Complex.exp_ofReal_mul_I_re])
        (by rw [unitLoop_eq, Complex.exp_ofReal_mul_I_im])
      rw [hcircle, hu]
      simp only [c, hσo]
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hvert : ∀ t, fderiv ℝ meridianChart
        ((0 : E) + Skein.horizontalVec (((1 / 8 : ℝ) : ℂ) * unitLoop t)) Skein.vertical =
          fderiv ℝ innerPoint (c (1, -t)) (v (1, -t)) := fun t => by
      set q : E := (0 : E) + Skein.horizontalVec (((1 / 8 : ℝ) : ℂ) * unitLoop t)
      have hq2 : q 2 = 0 := by simp [q]
      have hl : HasDerivAt (fun a : ℝ => q + a • Skein.vertical) Skein.vertical 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Skein.vertical).const_add q
      have h1 := (contDiff_meridianCoords.differentiable
        (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (y := q) (by simp)
      have h2 : HasDerivAt (fun a : ℝ => meridianCoords (q + a • Skein.vertical))
          ((0 : ℝ), Complex.I) 0 := by
        have h3 : HasDerivAt (fun a : ℝ => ((3 / 2 + q 1 : ℝ), (q 0 : ℂ) + (a : ℂ) * Complex.I))
            ((0 : ℝ), Complex.I) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (3 / 2 + q 1 : ℝ)).prodMk
            ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (q 0 : ℂ))
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo (a := (-(1 / 10) : ℝ)) (b := 1 / 10)).mem_nhds
          ⟨by norm_num, by norm_num⟩] with a ha
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
          simp [meridianCoords, Skein.vertical, hq2,
            chordShift_of_abs_le (r := a) (abs_le.2 ⟨ha.1.le, ha.2.le⟩)]
      rw [show fderiv ℝ meridianChart q = fderiv ℝ (innerPoint ∘ meridianCoords) q from rfl,
        fderiv_comp q ((contDiffAt_innerPoint (by rw [hend]; exact hlt _)).differentiableAt
          (by simp)) (contDiff_meridianCoords.differentiable (by simp) q),
        ContinuousLinearMap.comp_apply, h1.unique h2, hend]
      simp [v, hσo]
    rw [hμ₁.image_support]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      refine ⟨-t, ?_⟩
      simp only [meridianChart]
      rw [hend, hvert, neg_neg]
    · rintro _ ⟨t, rfl⟩
      refine ⟨-t, ?_⟩
      simp only [meridianChart]
      rw [hend, hvert]

/-- The graph that turns back at zero and on at one half is a meridian beside outer cores. -/
theorem exists_isMeridianExtension_graphStackClass (a b : ℕ) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      IsStraightLink n L (coreStack (stackTime 1) a b) ∧
      graphStackClass n R A 1 (-1) 1 a b =
        SkeinModule.mk (modelKnot n).complementOrientation R A U := by
  obtain ⟨hXt, L, hL⟩ := isStraightSet_stack (n := n) (σ := 1) (.inl rfl) a b
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  have hg : IsGraph (-1 + 1) 0 (0 + 1) fun _ => (3 / 2 : ℝ) :=
    { smooth := contDiff_const
      add_one := fun t => by norm_num
      quarter := by norm_num
      threeQuarters := by norm_num }
  obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n)
    (isStraightKnot_levelCurve hg.isLevelLoop hθ).1 (isStraightKnot_levelCurve hg.isLevelLoop hθ).2
  have hd : Disjoint L.image ν.image := Knot.IsSpaceBand.disjoint hν fun t p hp =>
    hL.ne hXt hθ (notMem_periodShifts_stack (.inl rfl) a b rfl) hp
  obtain ⟨U, hU, hiso⟩ := exists_isMeridianExtension_union_meridianGraph
    (fun p hp => sq_topRadius_lt_of_mem_stack hL hp) hν hd
  exact ⟨L, U, hU, hL, (mk_union_eq_graphStackClass A (.inl rfl) hg hL hν hd).symm.trans
    (SkeinModule.mk_eq_mk_of_isIsotopic hiso)⟩

end Canon.PretzelTwoThree

end
