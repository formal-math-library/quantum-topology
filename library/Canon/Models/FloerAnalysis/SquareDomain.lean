/-
The unit square as a domain in the symmetric square of the plane.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.SquareModel
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The square in the symmetric square of the plane

The lines of imaginary part zero and one and the lines of real part zero and one bound the unit
square.  The unordered pair with sum `1 + i` and product `squareProduct z` is, as a function of `z`
in the closed disc, a Whitney disc between their tori from `{0, 1 + i}` to `{1, i}`, and its
domain is the indicator of the open square.

## Main results

* `FloerAnalysis.PlaneSquare.isDomain_squareClass`: the domain of the class.
* `FloerAnalysis.PlaneSquare.isCrossing_iff`, `isCrossingChart_cornerChart`: the four crossings.
* `FloerAnalysis.PlaneSquare.nonempty_closure_homeomorph`: the closed square is a closed disc.
-/

open Set Topology Metric Complex Filter
open HeegaardFloer HeegaardFloer.SquareModel
open scoped Real

noncomputable section

namespace FloerAnalysis.PlaneSquare

/-- The product of a point and the point opposite to it in the square. -/
def pairProduct (p : ℂ) : ℂ := p * (1 + I - p)

/-- The real part of the product of opposite points. -/
theorem re_pairProduct (p : ℂ) :
    (pairProduct p).re = p.re * (1 - p.re) - p.im * (1 - p.im) := by
  simp [pairProduct]

/-- The imaginary part of the product of opposite points. -/
theorem im_pairProduct (p : ℂ) : (pairProduct p).im = p.re + p.im - 2 * p.re * p.im := by
  simp [pairProduct]; ring

/-- The lower coefficients of the quadratic polynomial of the pair at `z`. -/
def squareCoords (z : ℂ) : Fin 2 → ℂ := ![squareProduct z, -(1 + I)]

/-- The pair with sum `1 + i` and the given product, as a point of the symmetric square. -/
def pairAt (z : ℂ) : SymmetricProductSpace ℂ 2 :=
  SymmetricProductSpace.ofCoefficients id (squareCoords z)

/-- The pair is that of a point and the opposite one when their product is the given one. -/
theorem pairAt_eq {z r : ℂ} (h : pairProduct r = squareProduct z) :
    pairAt z = SymmetricProductSpace.mk ![r, 1 + I - r] := by
  apply SymmetricProductSpace.ext
  have hp : SymmetricProductSpace.monicPolynomial (squareCoords z) =
      (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (1 + I - r)) := by
    simp only [SymmetricProductSpace.monicPolynomial, squareCoords, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← h, pairProduct, Fin.val_zero, Fin.val_one,
      map_mul, map_sub, map_add, map_neg, pow_zero, pow_one]
    ring
  rw [pairAt, SymmetricProductSpace.points_ofCoefficients, hp, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, SymmetricProductSpace.points_mk]
  simp only [Multiset.map_id, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- A point is in the pair exactly when its product with the opposite point is the given one. -/
theorem exists_mk_eq_pairAt_iff {z p : ℂ} :
    (∃ q : Fin 2 → ℂ, SymmetricProductSpace.mk q = pairAt z ∧ ∃ k, q k = p) ↔
      pairProduct p = squareProduct z := by
  constructor
  · rintro ⟨q, hq, k, rfl⟩
    have hm : q k ∈ SymmetricProductSpace.points (pairAt z) :=
      hq ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    rw [pairAt, SymmetricProductSpace.points_ofCoefficients, Multiset.map_id,
      Polynomial.mem_roots'] at hm
    have h0 := hm.2
    simp [Polynomial.IsRoot, SymmetricProductSpace.monicPolynomial, squareCoords,
      Fin.sum_univ_two] at h0
    rw [pairProduct]
    linear_combination -h0
  · intro h
    exact ⟨![p, 1 + I - p], (pairAt_eq h).symm, 0, rfl⟩

/-- The pair is continuous in the point of the disc. -/
theorem continuous_pairAt : Continuous pairAt := by
  have h := SymmetricProductSpace.continuousOn_ofCoefficients (d := 2) isOpen_univ
    (continuousOn_id (s := (univ : Set ℂ)))
  simp only [mem_univ, implies_true, ofPred_true, continuousOn_univ] at h
  refine h.comp (continuous_pi fun k => ?_)
  fin_cases k
  · exact continuous_squareProduct
  · exact continuous_const

/-- The disc of the square in the symmetric square of the plane. -/
def squareMap : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2) :=
  ⟨fun z => pairAt z, continuous_pairAt.comp continuous_subtype_val⟩

/-- The disc is a Whitney disc from `{0, 1 + i}` to `{1, i}`. -/
theorem isWhitneyDisk_squareMap :
    IsWhitneyDisk (torus hLines) (torus vLines) (SymmetricProductSpace.mk ![0, 1 + I])
      (SymmetricProductSpace.mk ![1, I]) squareMap := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · change pairAt z = _
    rw [hz, pairAt_eq (r := 0) (by simp [pairProduct, squareProduct]), sub_zero]
  · change pairAt z = _
    rw [hz, pairAt_eq (r := 1) (by simp [pairProduct, squareProduct]), add_sub_cancel_left]
  · set m : ℝ := (1 + (z : ℂ).im) / 2 with hm
    refine ⟨![(m : ℂ), 1 + I - m], forall_mem_hLines_iff.2 (by simp), (pairAt_eq ?_).symm⟩
    rw [squareProduct_of_re_nonneg hn hre, pairProduct, ← hm]
    push_cast
    ring
  · set m : ℝ := (1 + (z : ℂ).im) / 2 with hm
    refine ⟨![I * m, 1 + I - I * m], forall_mem_vLines_iff.2 (by simp), (pairAt_eq ?_).symm⟩
    rw [squareProduct_of_re_nonpos hn hre, pairProduct, ← hm]
    push_cast
    ring

/-- The class of the square. -/
def squareClass : WhitneyClass (torus hLines) (torus vLines)
    (SymmetricProductSpace.mk ![0, 1 + I]) (SymmetricProductSpace.mk ![1, I]) :=
  Quot.mk _ ⟨squareMap, isWhitneyDisk_squareMap⟩

/-- On the closed disc the extension of the disc is the pair. -/
theorem diskExtension_squareMap {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension squareMap z = pairAt z := by
  rw [diskExtension, dif_pos hz]; rfl

/-- Off the four lines. -/
theorem mem_offCurves_iff {p : ℂ} :
    p ∈ offCurves hLines vLines ↔ (p.im ≠ 0 ∧ p.im ≠ 1) ∧ (p.re ≠ 0 ∧ p.re ≠ 1) := by
  simp [offCurves, curveUnion]

/-- The open unit square. -/
def openSquare : Set ℂ := {p | (0 < p.re ∧ p.re < 1) ∧ 0 < p.im ∧ p.im < 1}

/-- The indicator of the open square. -/
def squareWeight : ℂ → ℤ := openSquare.indicator 1

/-- The image of the closed disc lies between two parabolas. -/
theorem abs_re_squareProduct_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    4 * |(squareProduct z).re| ≤ 4 * ((squareProduct z).im * (1 - (squareProduct z).im)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [normSq_apply] at this
    nlinarith [norm_nonneg z]
  have h2 : 0 ≤ 1 - z.im ^ 2 := by nlinarith
  have hx : |z.re| ≤ √(1 - z.im ^ 2) := Real.abs_le_sqrt (by linarith)
  have hs := Real.mul_self_sqrt h2
  have hnn := Real.sqrt_nonneg (1 - z.im ^ 2)
  simp only [squareProduct, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, add_im, mul_im, zero_add]
  rw [abs_div, abs_mul, abs_of_nonneg hnn, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_right hx hnn]

/-- Off the lines and outside the square the disc does not meet the divisor. -/
theorem pairProduct_ne_of_notMem {p : ℂ} (hp : p ∈ offCurves hLines vLines)
    (hout : p ∉ openSquare) {z : ℂ} (hz : ‖z‖ ≤ 1) : pairProduct p ≠ squareProduct z := by
  intro h
  have hb := abs_re_squareProduct_le hz
  rw [← h, re_pairProduct, im_pairProduct] at hb
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_offCurves_iff.1 hp
  by_cases hu : 0 < p.re * (1 - p.re)
  · have hu' : 0 < p.re ∧ p.re < 1 := by constructor <;> nlinarith
    have hv : p.im * (1 - p.im) < 0 := by
      rcases lt_or_gt_of_ne h1 with h' | h'
      · nlinarith
      rcases lt_or_gt_of_ne h2 with h'' | h''
      · exact absurd ⟨hu', h', h''⟩ hout
      · nlinarith
    nlinarith [le_abs_self (p.re * (1 - p.re) - p.im * (1 - p.im)),
      mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 1 + (2 * p.re - 1) ^ 2) hv]
  · have hu' : p.re * (1 - p.re) < 0 :=
      lt_of_le_of_ne (not_lt.1 hu) (mul_ne_zero h3 (sub_ne_zero.2 h4.symm))
    nlinarith [neg_abs_le (p.re * (1 - p.re) - p.im * (1 - p.im)),
      mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 1 + (2 * p.im - 1) ^ 2) hu']

/-- The point of the disc whose pair contains a point of the square. -/
def preimage (p : ℂ) : ℂ :=
  ((4 * (pairProduct p).re / √(1 - (2 * (pairProduct p).im - 1) ^ 2) : ℝ) : ℂ) +
    ((2 * (pairProduct p).im - 1 : ℝ) : ℂ) * I

/-- A point of the square has exactly one point of the closed disc, an interior one, whose pair
contains it. -/
theorem preimage_spec {p : ℂ} (hp : p ∈ openSquare) :
    ‖preimage p‖ < 1 ∧ squareProduct (preimage p) = pairProduct p ∧
      ∀ z, squareProduct z = pairProduct p → z = preimage p := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hU : 0 < p.re * (1 - p.re) := mul_pos h1 (by linarith)
  have hV : 0 < p.im * (1 - p.im) := mul_pos h3 (by linarith)
  have hA := mul_pos (by positivity : (0 : ℝ) < 1 + (2 * p.re - 1) ^ 2) hV
  have hB := mul_pos (by positivity : (0 : ℝ) < 1 + (2 * p.im - 1) ^ 2) hU
  set a := (pairProduct p).re with ha
  set b := (pairProduct p).im with hb
  have ha' := ha.trans (re_pairProduct p)
  have hb' := hb.trans (im_pairProduct p)
  have hlt : |a| < b * (1 - b) := by
    rw [abs_lt, ha', hb']
    constructor <;> nlinarith
  have hpos : 0 < 1 - (2 * b - 1) ^ 2 := by nlinarith [abs_nonneg a]
  have hs : 0 < √(1 - (2 * b - 1) ^ 2) := Real.sqrt_pos.2 hpos
  have hss := Real.mul_self_sqrt hpos.le
  set s := √(1 - (2 * b - 1) ^ 2) with hsdef
  have hre : (preimage p).re = 4 * a / s := by
    simp [preimage, ← ha, ← hb, ← hsdef]
  have him : (preimage p).im = 2 * b - 1 := by
    simp [preimage, ← ha, ← hb, ← hsdef]
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · have hx : |4 * a / s| < s := by
      rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      nlinarith
    have : normSq (preimage p) < 1 := by
      rw [normSq_apply, hre, him]
      nlinarith [sq_lt_sq' (neg_lt_of_abs_lt hx) (lt_of_abs_lt hx)]
    rw [← Complex.sq_norm] at this
    nlinarith [norm_nonneg (preimage p)]
  · apply Complex.ext
    · simp only [squareProduct, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, him, hre, ← hsdef, ← ha]
      field_simp
    · simp only [squareProduct, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, him, ← hb]
      ring
  · have hre' := congrArg Complex.re hz
    have him' := congrArg Complex.im hz
    simp only [squareProduct, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, ← ha, ← hb] at hre' him'
    have hy : z.im = 2 * b - 1 := by linarith
    rw [hy, ← hsdef] at hre'
    apply Complex.ext
    · rw [hre, eq_div_iff hs.ne']; linarith
    · rw [him, hy]

/-- At a point of the square other than the centre the disc has multiplicity one. -/
theorem hasMultiplicity_of_mem {p : ℂ} (hp : p ∈ openSquare) (hne : 1 + I - 2 * p ≠ 0) :
    HasMultiplicity SymmetricProductSpace.mk p squareMap 1 := by
  obtain ⟨hnorm, hz₀, huniq⟩ := preimage_spec hp
  set z₀ := preimage p with hz₀def
  have hmem₀ : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hnorm.le
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [diskExtension_squareMap hz, exists_mk_eq_pairAt_iff, Finset.mem_singleton]
    exact ⟨fun h => huniq z h.symm, fun h => by rw [h, hz₀]⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  refine ⟨hnorm, fun q hq => ?_, ?_⟩
  · rw [diskExtension_squareMap hmem₀, pairAt_eq hz₀.symm] at hq
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hq.symm
    refine ⟨σ.symm 0, by simp [hσ], fun k hk => ?_⟩
    rw [hσ, Function.comp_apply] at hk
    by_contra hne'
    have : σ k = 1 := by
      rcases Fin.exists_fin_two.1 ⟨σ k, rfl⟩ with h | h
      · exact absurd (by rw [← h, Equiv.symm_apply_apply]) hne'
      · exact h
    rw [this] at hk
    exact hne (by simp at hk; linear_combination hk)
  have hG : HasStrictDerivAt pairProduct (1 + I - 2 * p) p := by
    have h := (hasStrictDerivAt_id p).fun_mul ((hasStrictDerivAt_id p).const_sub (1 + I))
    refine h.congr_deriv ?_
    simp only [id]; ring
  set g := hG.localInverse pairProduct _ p hne with hg
  have hgd : HasDerivAt g (1 + I - 2 * p)⁻¹ (pairProduct p) :=
    (hG.to_localInverse hne).hasDerivAt
  have hgp : g (pairProduct p) = p := (hG.eventually_left_inverse hne).self_of_nhds
  have hsp : HasFDerivAt squareProduct
      ((ofRealCLM.comp ((√(1 - z₀.im ^ 2) / 4) • reCLM +
          (z₀.re / 4 * ((-(2 * z₀.im)) / (2 * √(1 - z₀.im ^ 2)))) • imCLM)) +
        ((I / 2) • ofRealCLM.comp imCLM)) z₀ := by
    have hpos : (0 : ℝ) < 1 - z₀.im ^ 2 := by
      have h := Complex.abs_im_le_norm z₀
      nlinarith [abs_nonneg z₀.im, sq_abs z₀.im]
    have hr := reCLM.hasFDerivAt (x := z₀)
    have hi := imCLM.hasFDerivAt (x := z₀)
    have hq : HasDerivAt (fun y : ℝ => √(1 - y ^ 2)) (-(2 * z₀.im) / (2 * √(1 - z₀.im ^ 2)))
        z₀.im := by
      simpa using ((hasDerivAt_pow 2 z₀.im).const_sub 1).sqrt hpos.ne'
    have h1 := (ofRealCLM.hasFDerivAt).comp z₀
      ((hr.mul (hq.comp_hasFDerivAt z₀ hi)).mul_const (4⁻¹ : ℝ))
    have h2 := ((ofRealCLM.hasFDerivAt).comp z₀ hi).const_mul (I / 2)
    have h3 := (h1.add h2).add_const (I / 2)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
    · simp [squareProduct]
      ring
    · apply ContinuousLinearMap.ext
      intro h
      simp
      ring
  set Lsp := ((ofRealCLM.comp ((√(1 - z₀.im ^ 2) / 4) • reCLM +
      (z₀.re / 4 * ((-(2 * z₀.im)) / (2 * √(1 - z₀.im ^ 2)))) • imCLM)) +
        ((I / 2) • ofRealCLM.comp imCLM)) with hLsp
  refine ⟨g ∘ squareProduct, (1 + I - 2 * p)⁻¹ • Lsp, by simp [hz₀, hgp], ?_, ?_, ?_,
    Or.inl rfl, ?_⟩
  · exact (hgd.continuousAt.comp_of_eq continuous_squareProduct.continuousAt hz₀)
  · have h1 : ∀ᶠ z in 𝓝 z₀, pairProduct (g (squareProduct z)) = squareProduct z :=
      (continuous_squareProduct.continuousAt (x := z₀)).eventually
        (hz₀.symm ▸ hG.eventually_right_inverse hne)
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hnorm)] with z hz hzb
    rw [diskExtension_squareMap (ball_subset_closedBall hzb), exists_mk_eq_pairAt_iff]
    exact hz
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_apply]
    rw [← hz₀] at hgd
    exact hgd.comp_hasFDerivAt z₀ hsp
  · have hs : (0 : ℝ) < √(1 - z₀.im ^ 2) := by
      have h := Complex.abs_im_le_norm z₀
      exact Real.sqrt_pos.2 (by nlinarith [abs_nonneg z₀.im, sq_abs z₀.im])
    set c := (1 + I - 2 * p)⁻¹ with hc
    have hc0 : 0 < c.re * c.re + c.im * c.im := by
      rw [← normSq_apply]; exact normSq_pos.2 (inv_ne_zero hne)
    rw [Int.cast_one, one_mul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI,
      Matrix.det_fin_two]
    generalize z₀.re / 4 * (-(2 * z₀.im) / (2 * √(1 - z₀.im ^ 2))) = B at hLsp
    simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, hLsp]
    simp
    nlinarith [mul_pos hc0 hs]

/-- The square is an open convex set off the lines. -/
theorem openSquare_props :
    IsOpen openSquare ∧ Convex ℝ openSquare ∧ openSquare ⊆ offCurves hLines vLines := by
  have h : openSquare = ({p : ℂ | 0 < p.re} ∩ {p | p.re < 1}) ∩
      ({p : ℂ | 0 < p.im} ∩ {p | p.im < 1}) := rfl
  refine ⟨?_, ?_, fun p hp => mem_offCurves_iff.2
    ⟨⟨hp.2.1.ne', hp.2.2.ne⟩, hp.1.1.ne', hp.1.2.ne⟩⟩
  · rw [h]
    exact ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const))
  · rw [h]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

/-- The class of the square has the indicator of the open square as its domain. -/
theorem isDomain_squareClass : IsDomain hLines vLines squareClass squareWeight := by
  have hcl : ∀ k, IsClosed (hLines k) ∧ IsClosed (vLines k) := fun k => by
    fin_cases k <;> exact ⟨isClosed_eq continuous_im continuous_const,
      isClosed_eq continuous_re continuous_const⟩
  obtain ⟨f, hf⟩ := exists_isDomain squareClass
  have key : ∀ p ∈ offCurves hLines vLines, f p = squareWeight p := by
    intro p hp
    have main : ∀ q ∈ offCurves hLines vLines, ∀ n, HasMultiplicity SymmetricProductSpace.mk q
        squareMap n → f q = n :=
      fun q hq n hn => ((hf q hq n).1 ⟨squareMap, isWhitneyDisk_squareMap, rfl, hn⟩).symm
    by_cases hin : p ∈ openSquare
    · rw [squareWeight, indicator_of_mem hin]
      have hq : (1 / 4 + I / 2 : ℂ) ∈ openSquare := by norm_num [openSquare]
      have hone := main _ (openSquare_props.2.2 hq) 1 (hasMultiplicity_of_mem hq fun h => by
        have := congrArg Complex.re h; norm_num at this)
      rw [hf.eq_of_mem_connectedComponentIn (fun k => (hcl k).1) (fun k => (hcl k).2)
        (openSquare_props.2.2 hq)
        (openSquare_props.2.1.isPreconnected.subset_connectedComponentIn hq
          openSquare_props.2.2 hin)]
      exact hone
    · rw [squareWeight, indicator_of_notMem hin]
      refine main p hp 0 ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩
      rw [diskExtension_squareMap hz, exists_mk_eq_pairAt_iff]
      exact iff_of_false (pairProduct_ne_of_notMem hp hin (mem_closedBall_zero_iff.1 hz))
        (Finset.notMem_empty z)
  intro p hp n
  rw [← key p hp]
  exact hf p hp n

/-- The translation that centres the unit disc at `s`, as a chart. -/
def cornerChart (s : ℂ) : OpenPartialHomeomorph (univ : Set ℂ) ℂ :=
  (Homeomorph.Set.univ ℂ).toOpenPartialHomeomorph.trans
    ((Homeomorph.addRight (-s)).toOpenPartialHomeomorph.trans
      (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball))

/-- The inverse of the chart is the translation. -/
theorem cornerChart_symm (s z : ℂ) :
    (((cornerChart s).symm z : (univ : Set ℂ)) : ℂ) = z + s := by
  simp [cornerChart, Homeomorph.addRight]

/-- The four corners of the square. -/
def IsCorner (s : ℂ) : Prop := (s.im = 0 ∨ s.im = 1) ∧ (s.re = 0 ∨ s.re = 1)

/-- At each corner the translation is a crossing chart. -/
theorem isCrossingChart_cornerChart {s : ℂ} (hs : IsCorner s) :
    Manifold3.IsCrossingChart univ (curveUnion hLines) (curveUnion vLines) s (cornerChart s) := by
  refine ⟨by simp [cornerChart], by rw [cornerChart_symm, zero_add], fun z hz => ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hr := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  have hi := abs_lt.1 ((abs_im_le_norm z).trans_lt hz)
  rw [cornerChart_symm]
  simp only [curveUnion, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_ofPred_eq, add_re, add_im]
  obtain ⟨h1, h2⟩ := hs
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro (h | h) <;> rcases h1 with h1 | h1 <;> linarith
  · rcases h1 with h1 | h1 <;> [left; right] <;> linarith
  · rintro (h | h) <;> rcases h2 with h2 | h2 <;> linarith
  · rcases h2 with h2 | h2 <;> [left; right] <;> linarith

/-- The crossings of the lines are the four corners. -/
theorem isCrossing_iff {s : ℂ} : IsCrossing hLines vLines s ↔ IsCorner s := by
  refine ⟨fun ⟨c, hc, h0, hz⟩ => ?_, fun h => ⟨_, isCrossingChart_cornerChart h⟩⟩
  have h := hz 0 (mem_ball_self one_pos)
  rw [h0] at h
  simpa [curveUnion, IsCorner] using And.intro (h.1.2 rfl) (h.2.2 rfl)

/-- The closed square is the closure of the open one and is a closed disc. -/
theorem nonempty_closure_homeomorph :
    Nonempty (↥(closure openSquare) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hb : Bornology.IsBounded openSquare :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      refine (norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_pos hz.1.1, abs_of_pos hz.2.1]
      linarith [hz.1.2, hz.2.2]
  have hne : (interior openSquare).Nonempty := by
    rw [openSquare_props.1.interior_eq]
    exact ⟨1 / 2 + I / 2, by norm_num [openSquare]⟩
  obtain ⟨h, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall openSquare_props.2.1 hne hb
  exact ⟨(h.image _).trans (Homeomorph.setCongr hcl)⟩

end FloerAnalysis.PlaneSquare
