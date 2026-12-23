/-
The half-twist number of a regular band germ over a surface: vertical points and their signs do
not depend on the fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The half-twist number of a regular band germ

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `g` a band germ
in `M`.  Read in a fibre chart, the band is vertical at a parameter of a core where the twist
function `Skein.Fibred.twistDet` vanishes, and a vertical point has a sign
`Skein.Fibred.twistSign`.  This file shows that neither depends on the fibre chart, and that a
regular band germ has finitely many vertical points on each period of its cores, so that it has a
half-twist number.

The transition between two fibre charts of the same map is a local diffeomorphism of space of the
form `(x, y, z) ↦ (u (x, y), f (x, y, z))`: its derivative maps the vertical direction to itself,
and since both charts carry the standard orientation to the orientation of `M`, the determinant
of the horizontal block and the vertical stretch `∂f/∂z` have the same sign.  Under the
transition the twist function is multiplied by the determinant of the horizontal block, and at a
vertical point the vertical component of the transverse derivative is multiplied by the vertical
stretch.

## Main results

* `Skein.Fibred.IsFibreChart.shadowL_fderiv_transition_vertical`,
  `Skein.Fibred.IsFibreChart.planeDet_mul_fderiv_transition_pos`: the shape of the derivative of
  the transition between two fibre charts.
* `Skein.Fibred.IsFibreChart.twistDet_eq`, `Skein.Fibred.IsFibreChart.twistLift_eq`: the twist
  function and the vertical component through the derivative of the band read in the chart;
  `Skein.Fibred.IsFibreChart.differentiableAt_twistDet`.
* `Skein.Fibred.IsFibreChart.exists_twist_transition`: the twist data in two fibre charts.
* `Skein.Fibred.IsFibreChart.twistDet_eq_zero_of_twistDet_eq_zero`,
  `Skein.Fibred.IsFibreChart.twistSign_eq`, `Skein.Fibred.IsFibreChart.isVerticalAt_iff`:
  vertical points and their signs do not depend on the fibre chart.
* `Skein.Fibred.IsRegularGerm.exists_isHalfTwistNumber_of_isFibred`,
  `Skein.Fibred.IsRegularGerm.exists_isHalfTwistNumber`: a regular band germ has a half-twist
  number.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Linear maps of space which keep the vertical direction -/

/-- The horizontal part of the image of a vector under a linear map of space which maps the
vertical direction to itself: it is the combination of the horizontal parts of the images of the
first two coordinate vectors with the first two coordinates of the vector. -/
theorem shadowL_apply_of_shadowL_vertical_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : shadowL (L (EuclideanSpace.single 2 1)) = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    shadowL (L v) = v 0 • shadowL (L (EuclideanSpace.single 0 1)) +
      v 1 • shadowL (L (EuclideanSpace.single 1 1)) := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, hL, smul_zero, add_zero]

/-- A linear map of space which maps the vertical direction to itself multiplies the determinant
of the horizontal parts of two vectors by the determinant of its horizontal block. -/
theorem planeDet_shadowL_apply_of_shadowL_vertical_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : shadowL (L (EuclideanSpace.single 2 1)) = 0) (v w : EuclideanSpace ℝ (Fin 3)) :
    planeDet (shadowL (L v)) (shadowL (L w)) =
      planeDet (shadowL (L (EuclideanSpace.single 0 1))) (shadowL (L (EuclideanSpace.single 1 1))) *
        planeDet (shadowL v) (shadowL w) := by
  rw [shadowL_apply_of_shadowL_vertical_eq_zero hL v,
    shadowL_apply_of_shadowL_vertical_eq_zero hL w]
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shadowL_apply_zero,
    shadowL_apply_one]
  ring

/-- The determinant of a linear map of space which maps the vertical direction to itself is the
determinant of its horizontal block times its vertical stretch. -/
theorem det_of_shadowL_vertical_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : shadowL (L (EuclideanSpace.single 2 1)) = 0) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
      planeDet (shadowL (L (EuclideanSpace.single 0 1))) (shadowL (L (EuclideanSpace.single 1 1))) *
        L (EuclideanSpace.single 2 1) 2 := by
  have h0 : L (EuclideanSpace.single 2 1) 0 = 0 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hL
    simpa using this
  have h1 : L (EuclideanSpace.single 2 1) 1 = 0 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hL
    simpa using this
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, planeDet, shadowL_apply_zero, shadowL_apply_one, h0, h1]
  ring

/-- If the horizontal parts of two vectors are linearly dependent and the first does not vanish,
the horizontal part of the second is the multiple of the first given by the quotient of inner
products. -/
theorem shadowL_eq_smul_of_planeDet_eq_zero {c n : EuclideanSpace ℝ (Fin 3)}
    (hdet : planeDet (shadowL c) (shadowL n) = 0) (hc : shadowL c ≠ 0) :
    shadowL n = (inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c)) •
      shadowL c := by
  have hpos : inner ℝ (shadowL c) (shadowL c) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  have hin : ∀ u v : EuclideanSpace ℝ (Fin 2), inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    intro u v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  simp only [hin] at hpos ⊢
  simp only [planeDet, shadowL_apply_zero, shadowL_apply_one] at hdet hpos ⊢
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, shadowL_apply_zero, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (-(c 1)) * hdet
  · simp only [Fin.mk_one, shadowL_apply_one, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (c 0) * hdet

/-- A linear map of space which maps the vertical direction to itself, with invertible horizontal
block, does not kill the horizontal part of a vector with nonzero horizontal part. -/
theorem shadowL_apply_ne_zero_of_shadowL_vertical_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : shadowL (L (EuclideanSpace.single 2 1)) = 0)
    (ha : planeDet (shadowL (L (EuclideanSpace.single 0 1)))
      (shadowL (L (EuclideanSpace.single 1 1))) ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : shadowL c ≠ 0) : shadowL (L c) ≠ 0 := by
  intro h0
  have h := planeDet_shadowL_apply_of_shadowL_vertical_eq_zero hL c
    (-(c 1) • EuclideanSpace.single 0 (1 : ℝ) + c 0 • EuclideanSpace.single 1 (1 : ℝ))
  rw [h0] at h
  simp only [planeDet, PiLp.zero_apply, zero_mul, sub_zero, shadowL_apply_zero,
    shadowL_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
  simp only [PiLp.single_apply] at h
  norm_num at h
  rcases h with h | h
  · exact ha (by simpa [planeDet] using h)
  · have h2 : c 0 * c 0 + c 1 * c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by nlinarith [mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
    apply hc
    ext k
    fin_cases k
    · simpa using hc0
    · simpa using hc1

/-- The vertical component of a vector modulo a second vector, where their horizontal parts are
linearly dependent, is multiplied by the vertical stretch under a linear map of space which maps
the vertical direction to itself and has invertible horizontal block. -/
theorem lift_apply_of_shadowL_vertical_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : shadowL (L (EuclideanSpace.single 2 1)) = 0)
    (ha : planeDet (shadowL (L (EuclideanSpace.single 0 1)))
      (shadowL (L (EuclideanSpace.single 1 1))) ≠ 0)
    {c n : EuclideanSpace ℝ (Fin 3)} (hdet : planeDet (shadowL c) (shadowL n) = 0)
    (hc : shadowL c ≠ 0) :
    L n 2 - inner ℝ (shadowL (L n)) (shadowL (L c)) /
        inner ℝ (shadowL (L c)) (shadowL (L c)) * L c 2 =
      L (EuclideanSpace.single 2 1) 2 *
        (n 2 - inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c) * c 2) := by
  set μ : ℝ := inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c) with hμ
  have hn : shadowL n = μ • shadowL c := shadowL_eq_smul_of_planeDet_eq_zero hdet hc
  have hn0 : n 0 = μ * c 0 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hn
    simpa using this
  have hn1 : n 1 = μ * c 1 := by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hn
    simpa using this
  have hw : n = μ • c + (n 2 - μ * c 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext k
    fin_cases k
    · simp [hn0]
    · simp [hn1]
    · simp
  have hLn : L n = μ • L c + (n 2 - μ * c 2) • L (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [hw]
    simp only [map_add, map_smul]
  have hLc : shadowL (L c) ≠ 0 := shadowL_apply_ne_zero_of_shadowL_vertical_eq_zero hL ha hc
  have hsh : shadowL (L n) = μ • shadowL (L c) := by
    rw [hLn, map_add, map_smul, map_smul, hL, smul_zero, add_zero]
  have hμ' : inner ℝ (shadowL (L n)) (shadowL (L c)) /
      inner ℝ (shadowL (L c)) (shadowL (L c)) = μ := by
    rw [hsh, real_inner_smul_left, mul_div_assoc, div_self (inner_self_ne_zero.2 hLc), mul_one]
  rw [hμ', hLn]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The transition between two fibre charts -/

section Transition

variable {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The transition from a fibre chart to a second fibre chart is smooth at the points which the
first chart maps into the image of the second. -/
theorem IsFibreChart.contDiffAt_transition (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q ∈ range ψ') :
    ContDiffAt ℝ ∞ (fun q => fibreInv ψ' (ψ q)) q :=
  contMDiffAt_iff_contDiffAt.1 ((h'.contMDiffAt_fibreInv hq).comp q h.contMDiff.contMDiffAt)

/-- Near a point which the first chart maps into the image of the second, the second chart
composed with the transition is the first chart. -/
theorem IsFibreChart.eventually_apply_transition (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q ∈ range ψ') :
    ∀ᶠ q' in 𝓝 q, ψ' (fibreInv ψ' (ψ q')) = ψ q' := by
  filter_upwards [h.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (h'.isOpen_range.mem_nhds hq)] with q' hq'
  exact h'.apply_fibreInv hq'

/-- The transition between two fibre charts of the same map maps the vertical direction to
itself. -/
theorem IsFibreChart.shadowL_fderiv_transition_vertical (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q ∈ range ψ') :
    shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q (EuclideanSpace.single 2 1)) = 0 := by
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτ
  have hd : HasFDerivAt τ (fderiv ℝ τ q) q :=
    ((h.contDiffAt_transition h' hq).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single 2 (1 : ℝ))
      (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const _
    simpa using h1.const_add q
  have hd' : HasFDerivAt τ (fderiv ℝ τ q) (q + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) := by
    simpa using hd
  have hc1 := hd'.comp_hasDerivAt (0 : ℝ) hline
  have hcomp := shadowL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc1
  have hconst : (⇑shadowL ∘ τ ∘ fun t : ℝ => q + t • EuclideanSpace.single 2 (1 : ℝ)) =ᶠ[𝓝 0]
      fun _ => shadowL (τ q) := by
    have hcont : ContinuousAt (fun t : ℝ => ψ (q + t • EuclideanSpace.single 2 (1 : ℝ))) 0 :=
      h.contMDiff.continuous.continuousAt.comp (by fun_prop)
    have hmem : ψ (q + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) ∈ range ψ' := by simpa using hq
    filter_upwards [hcont.preimage_mem_nhds (h'.isOpen_range.mem_nhds hmem)] with t ht
    have e1 : shadowL (τ (q + t • EuclideanSpace.single 2 (1 : ℝ))) =
        e' (p (ψ (q + t • EuclideanSpace.single 2 (1 : ℝ)))) := (h'.chart_proj_fibreInv ht).symm
    have e2 : shadowL (τ q) = e' (p (ψ q)) := (h'.chart_proj_fibreInv hq).symm
    simp only [Function.comp_apply]
    rw [e1, e2, h.proj, h.proj]
    simp
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (shadowL (τ q))).congr_of_eventuallyEq hconst)

end Transition

section TransitionSign

variable {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The transition between two fibre charts of the same map for the same orientation: the
determinant of its horizontal block and its vertical stretch have the same sign. -/
theorem IsFibreChart.planeDet_mul_fderiv_transition_pos (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {q : EuclideanSpace ℝ (Fin 3)} (hq : ψ q ∈ range ψ') :
    0 < planeDet
          (shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q (EuclideanSpace.single 0 1)))
          (shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q (EuclideanSpace.single 1 1))) *
        fderiv ℝ (fun q => fibreInv ψ' (ψ q)) q (EuclideanSpace.single 2 1) 2 := by
  set τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hτdef
  have hτ : ContDiffAt ℝ ∞ τ q := h.contDiffAt_transition h' hq
  have hpres : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) τ q := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ') (o'' := o)
      (h'.preserves (τ q)) ?_ (h'.contMDiff.mdifferentiable (by simp) (τ q))
      (hτ.differentiableAt (by simp)).mdifferentiableAt
    refine (h.preserves q).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_apply_transition h' hq] with q' hq'
    exact hq'.symm
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hpres
  rwa [det_of_shadowL_vertical_eq_zero (h.shadowL_fderiv_transition_vertical h' hq)] at hpres

end TransitionSign

/-! ### Bands read in a fibre chart -/

section Chart

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- On the image of a fibre chart the height is the third coordinate of the inverse of the
chart. -/
theorem IsFibreChart.chartHeight_eq (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) :
    chartHeight ψ x = fibreInv ψ x 2 := by
  obtain ⟨q, rfl⟩ := hx
  rw [chartHeight, Function.leftInverse_invFun h.injective q, h.fibreInv_apply]

/-- A smooth map of the plane of parameters into `M`, read in a fibre chart, is smooth at the
parameters which it maps into the image of the chart. -/
theorem IsFibreChart.contDiffAt_fibreInv_comp (h : IsFibreChart o p e ψ) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {x : ℝ × ℝ} (hx : b x ∈ range ψ) :
    ContDiffAt ℝ ∞ (fun y => fibreInv ψ (b y)) x :=
  contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hx).comp x hb.contMDiffAt)

/-- The velocity of the shadow, read in the base chart, and of the height along a curve of
parameters of a smooth map of the plane of parameters into `M`: they are the horizontal part and
the third coordinate of the image of the velocity of the curve under the derivative of the map
read in the fibre chart. -/
theorem IsFibreChart.deriv_comp_curve (h : IsFibreChart o p e ψ) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t₀ : ℝ}
    (hγ : HasDerivAt γ v t₀) (hx : b (γ t₀) ∈ range ψ) :
    deriv (fun t => e (p (b (γ t)))) t₀ =
        shadowL (fderiv ℝ (fun y => fibreInv ψ (b y)) (γ t₀) v) ∧
      deriv (fun t => chartHeight ψ (b (γ t))) t₀ =
        fderiv ℝ (fun y => fibreInv ψ (b y)) (γ t₀) v 2 := by
  have hB : HasFDerivAt (fun y => fibreInv ψ (b y))
      (fderiv ℝ (fun y => fibreInv ψ (b y)) (γ t₀)) (γ t₀) :=
    ((h.contDiffAt_fibreInv_comp hb hx).differentiableAt (by simp)).hasFDerivAt
  have hc := hB.comp_hasDerivAt t₀ hγ
  have hev : ∀ᶠ t in 𝓝 t₀, b (γ t) ∈ range ψ :=
    (hb.continuous.continuousAt.comp hγ.continuousAt).preimage_mem_nhds
      (h.isOpen_range.mem_nhds hx)
  constructor
  · have h1 : (fun t => e (p (b (γ t)))) =ᶠ[𝓝 t₀]
        ⇑shadowL ∘ (fun y => fibreInv ψ (b y)) ∘ γ := by
      filter_upwards [hev] with t ht
      exact h.chart_proj_fibreInv ht
    rw [h1.deriv_eq]
    exact (shadowL.hasFDerivAt.comp_hasDerivAt t₀ hc).deriv
  · have h1 : (fun t => chartHeight ψ (b (γ t))) =ᶠ[𝓝 t₀]
        ⇑heightL ∘ (fun y => fibreInv ψ (b y)) ∘ γ := by
      filter_upwards [hev] with t ht
      simp only [Function.comp_apply, heightL_apply]
      exact h.chartHeight_eq ht
    rw [h1.deriv_eq, (heightL.hasFDerivAt.comp_hasDerivAt t₀ hc).deriv, heightL_apply]

variable {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- The twist function in a fibre chart, through the derivative of the band read in the chart. -/
theorem IsFibreChart.twistDet_eq (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hs : g i (s, 0) ∈ range ψ) :
    twistDet p e g i s =
      planeDet (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)))
        (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1))) := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  rw [twistDet, (h.deriv_comp_curve (hg i) h1 hs).1, (h.deriv_comp_curve (hg i) h2 hs).1]

/-- The vertical component of the transverse derivative in a fibre chart, through the derivative
of the band read in the chart. -/
theorem IsFibreChart.twistLift_eq (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hs : g i (s, 0) ∈ range ψ) :
    twistLift p e ψ g i s =
      fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1) 2 -
        inner ℝ (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (0, 1)))
            (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0))) /
          inner ℝ (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0)))
            (shadowL (fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0))) *
          fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) (1, 0) 2 := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  rw [twistLift, (h.deriv_comp_curve (hg i) h1 hs).1, (h.deriv_comp_curve (hg i) h1 hs).2,
    (h.deriv_comp_curve (hg i) h2 hs).1, (h.deriv_comp_curve (hg i) h2 hs).2]

/-- The determinant of the horizontal parts of two fixed directional derivatives of a smooth map
into space, taken along a differentiable curve, is differentiable. -/
theorem differentiableAt_planeDet_shadowL_fderiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Φ : X → EuclideanSpace ℝ (Fin 3)} {γ : ℝ → X} {s₀ : ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ (γ s₀)) (hγ : DifferentiableAt ℝ γ s₀) (w₁ w₂ : X) :
    DifferentiableAt ℝ
      (fun s => planeDet (shadowL (fderiv ℝ Φ (γ s) w₁)) (shadowL (fderiv ℝ Φ (γ s) w₂))) s₀ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (γ s₀) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s => fderiv ℝ Φ (γ s)) s₀ := h1.comp s₀ hγ
  have h3 : ∀ w (k : Fin 2), DifferentiableAt ℝ (fun s => shadowL (fderiv ℝ Φ (γ s) w) k) s₀ := by
    intro w k
    have h4 : DifferentiableAt ℝ (fun s => shadowL (fderiv ℝ Φ (γ s) w)) s₀ :=
      shadowL.differentiableAt.comp s₀ (h2.clm_apply (differentiableAt_const w))
    exact (EuclideanSpace.proj k).differentiableAt.comp s₀ h4
  exact ((h3 w₁ 0).mul (h3 w₂ 1)).sub ((h3 w₁ 1).mul (h3 w₂ 0))

/-- The twist function in a fibre chart is differentiable at the parameters whose core point lies
in the chart. -/
theorem IsFibreChart.differentiableAt_twistDet (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s₀ : ℝ}
    (hs : g i (s₀, 0) ∈ range ψ) : DifferentiableAt ℝ (twistDet p e g i) s₀ := by
  have hγ : DifferentiableAt ℝ (fun s : ℝ => (s, (0 : ℝ))) s₀ :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hK := differentiableAt_planeDet_shadowL_fderiv (γ := fun s : ℝ => (s, (0 : ℝ)))
    (h.contDiffAt_fibreInv_comp (hg i) hs) hγ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  refine hK.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun s : ℝ => g i (s, 0)) s₀ :=
    (hg i).continuous.continuousAt.comp (by fun_prop)
  filter_upwards [hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)] with s hs'
  exact h.twistDet_eq hg i hs'

end Chart

/-! ### The twist function and the vertical component in two fibre charts -/

section TwoCharts

variable {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- The derivative of a smooth map of the plane of parameters read in a second fibre chart is the
derivative of the transition composed with the derivative of the map read in the first chart. -/
theorem IsFibreChart.fderiv_fibreInv_comp_eq (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    {x : ℝ × ℝ} (hx : b x ∈ range ψ) (hx' : b x ∈ range ψ') :
    fderiv ℝ (fun y => fibreInv ψ' (b y)) x =
      (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) (fibreInv ψ (b x))).comp
        (fderiv ℝ (fun y => fibreInv ψ (b y)) x) := by
  have hq : ψ (fibreInv ψ (b x)) ∈ range ψ' := by
    rw [h.apply_fibreInv hx]
    exact hx'
  have hτ : HasFDerivAt (fun q => fibreInv ψ' (ψ q))
      (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) (fibreInv ψ (b x))) (fibreInv ψ (b x)) :=
    ((h.contDiffAt_transition h' hq).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fun y => fibreInv ψ (b y))
      (fderiv ℝ (fun y => fibreInv ψ (b y)) x) x :=
    ((h.contDiffAt_fibreInv_comp hb hx).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hτ.comp x hB
  have hev : (fun y => fibreInv ψ' (b y)) =ᶠ[𝓝 x]
      (fun q => fibreInv ψ' (ψ q)) ∘ fun y => fibreInv ψ (b y) := by
    filter_upwards [hb.continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hx)] with y hy
    simp only [Function.comp_apply]
    rw [h.apply_fibreInv hy]
  rw [hev.fderiv_eq]
  exact hcomp.fderiv

/-- **The twist data in two fibre charts.**  At a parameter whose core point lies in two fibre
charts, the twist function in the second chart is, nearby, the twist function in the first chart
times a differentiable function `a`, and at a vertical point with nonzero horizontal velocity of
the core the vertical component of the transverse derivative in the second chart is that in the
first chart times a number `lam`, where `a` at the parameter and `lam` have the same sign: they
are the determinant of the horizontal block and the vertical stretch of the transition. -/
theorem IsFibreChart.exists_twist_transition (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n)
    {s₀ : ℝ} (hs : g i (s₀, 0) ∈ range ψ) (hs' : g i (s₀, 0) ∈ range ψ') :
    ∃ (a : ℝ → ℝ) (lam : ℝ), DifferentiableAt ℝ a s₀ ∧ 0 < a s₀ * lam ∧
      (∀ᶠ s in 𝓝 s₀, twistDet p e' g i s = a s * twistDet p e g i s) ∧
      (twistDet p e g i s₀ = 0 → deriv (fun s => e (p (g i (s, 0)))) s₀ ≠ 0 →
        twistLift p e' ψ' g i s₀ = lam * twistLift p e ψ g i s₀) := by
  have hq : ∀ s, g i (s, 0) ∈ range ψ → g i (s, 0) ∈ range ψ' →
      ψ (fibreInv ψ (g i (s, 0))) ∈ range ψ' := by
    intro s h1 h2
    rw [h.apply_fibreInv h1]
    exact h2
  have hcont : ContinuousAt (fun s : ℝ => g i (s, 0)) s₀ :=
    (hg i).continuous.continuousAt.comp (by fun_prop)
  have hpos := h.planeDet_mul_fderiv_transition_pos h' (hq s₀ hs hs')
  refine ⟨fun s => planeDet
      (shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) (fibreInv ψ (g i (s, 0)))
        (EuclideanSpace.single 0 1)))
      (shadowL (fderiv ℝ (fun q => fibreInv ψ' (ψ q)) (fibreInv ψ (g i (s, 0)))
        (EuclideanSpace.single 1 1))),
    fderiv ℝ (fun q => fibreInv ψ' (ψ q)) (fibreInv ψ (g i (s₀, 0))) (EuclideanSpace.single 2 1) 2,
    ?_, hpos, ?_, ?_⟩
  · have hγ : DifferentiableAt ℝ (fun s : ℝ => fibreInv ψ (g i (s, 0))) s₀ :=
      DifferentiableAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) s₀
        (g := fun y => fibreInv ψ (g i y))
        ((h.contDiffAt_fibreInv_comp (hg i) hs).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const _))
    exact differentiableAt_planeDet_shadowL_fderiv (γ := fun s : ℝ => fibreInv ψ (g i (s, 0)))
      (h.contDiffAt_transition h' (hq s₀ hs hs')) hγ _ _
  · filter_upwards [hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hs),
      hcont.preimage_mem_nhds (h'.isOpen_range.mem_nhds hs')] with s h1 h2
    rw [h'.twistDet_eq hg i h2, h.twistDet_eq hg i h1, h.fderiv_fibreInv_comp_eq h' (hg i) h1 h2]
    exact planeDet_shadowL_apply_of_shadowL_vertical_eq_zero
      (h.shadowL_fderiv_transition_vertical h' (hq s h1 h2)) _ _
  · intro h0 hne
    have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))
    rw [h'.twistLift_eq hg i hs', h.twistLift_eq hg i hs,
      h.fderiv_fibreInv_comp_eq h' (hg i) hs hs']
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    refine lift_apply_of_shadowL_vertical_eq_zero
      (h.shadowL_fderiv_transition_vertical h' (hq s₀ hs hs')) (left_ne_zero_of_mul hpos.ne') ?_ ?_
    · rw [← h.twistDet_eq hg i hs]
      exact h0
    · rw [← (h.deriv_comp_curve (hg i) h1 hs).1]
      exact hne

end TwoCharts

/-! ### Vertical points and their signs do not depend on the fibre chart -/

section Independence

variable {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- Being a zero of the twist function does not depend on the fibre chart. -/
theorem IsFibreChart.twistDet_eq_zero_of_twistDet_eq_zero (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n)
    {s₀ : ℝ} (hs : g i (s₀, 0) ∈ range ψ) (hs' : g i (s₀, 0) ∈ range ψ')
    (h0 : twistDet p e g i s₀ = 0) : twistDet p e' g i s₀ = 0 := by
  obtain ⟨a, lam, -, -, hev, -⟩ := h.exists_twist_transition h' hg i hs hs'
  have hev' : twistDet p e' g i =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s := hev
  rw [hev'.self_of_nhds]
  change a s₀ * twistDet p e g i s₀ = 0
  rw [h0, mul_zero]

/-- The sign of a vertical point of a band with nonzero horizontal velocity of the core does not
depend on the fibre chart. -/
theorem IsFibreChart.twistSign_eq (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s₀ : ℝ}
    (hs : g i (s₀, 0) ∈ range ψ) (hs' : g i (s₀, 0) ∈ range ψ')
    (h0 : twistDet p e g i s₀ = 0) (hne : deriv (fun s => e (p (g i (s, 0)))) s₀ ≠ 0) :
    twistSign p e' ψ' g i s₀ = twistSign p e ψ g i s₀ := by
  obtain ⟨a, lam, ha, hpos, hev, hlift⟩ := h.exists_twist_transition h' hg i hs hs'
  have hev' : twistDet p e' g i =ᶠ[𝓝 s₀] fun s => a s * twistDet p e g i s := hev
  have hd : deriv (twistDet p e' g i) s₀ = a s₀ * deriv (twistDet p e g i) s₀ := by
    rw [hev'.deriv_eq]
    have hT := h.differentiableAt_twistDet hg i hs
    have hmul : HasDerivAt (fun s => a s * twistDet p e g i s)
        (deriv a s₀ * twistDet p e g i s₀ + a s₀ * deriv (twistDet p e g i) s₀) s₀ :=
      ha.hasDerivAt.mul hT.hasDerivAt
    rw [hmul.deriv, h0, mul_zero, zero_add]
  have hs1 : SignType.sign (a s₀) * SignType.sign lam = 1 := by
    rw [← sign_mul, sign_pos hpos]
  have hz : ((SignType.sign (a s₀) : SignType) : ℤ) * ((SignType.sign lam : SignType) : ℤ) = 1 := by
    rw [← SignType.coe_mul, hs1]
    rfl
  rw [twistSign, twistSign, hlift h0 hne, hd, sign_mul, sign_mul, SignType.coe_mul,
    SignType.coe_mul]
  linear_combination (-((SignType.sign (twistLift p e ψ g i s₀) : SignType) : ℤ) *
    ((SignType.sign (deriv (twistDet p e g i) s₀) : SignType) : ℤ)) * hz

/-- At a parameter whose core point is an interior point of `M` with shadow in the domain of a
fibre chart, the band is vertical exactly if the twist function of this chart vanishes. -/
theorem IsFibreChart.isVerticalAt_iff (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hint : I.IsInteriorPoint (g i (s, 0))) (hsrc : p (g i (s, 0)) ∈ e.source) :
    IsVerticalAt o p g i s ↔ twistDet p e g i s = 0 := by
  refine ⟨?_, fun h0 => ⟨e, ψ, h, hsrc, h0⟩⟩
  rintro ⟨e', ψ', h', hsrc', h0⟩
  exact h'.twistDet_eq_zero_of_twistDet_eq_zero h hg i (h'.mem_range _ hint hsrc')
    (h.mem_range _ hint hsrc) h0

/-- A band whose twist function in some fibre chart does not vanish at a parameter is not
vertical there. -/
theorem IsFibreChart.not_isVerticalAt_of_twistDet_ne_zero (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hint : I.IsInteriorPoint (g i (s, 0))) (hsrc : p (g i (s, 0)) ∈ e.source)
    (h0 : twistDet p e g i s ≠ 0) : ¬ IsVerticalAt o p g i s :=
  fun hv => h0 ((h.isVerticalAt_iff hg i hint hsrc).1 hv)

end Independence

/-! ### The half-twist number -/

/-- Near every parameter of a core of a regular band germ there is no other vertical point. -/
theorem IsRegularGerm.exists_mem_nhds_forall_isVerticalAt_eq {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g)
    (i : Fin n) (s₀ : ℝ) : ∃ N ∈ 𝓝 s₀, ∀ s ∈ N, IsVerticalAt o p g i s → s = s₀ := by
  have hint := hg.1.2.2.2.2
  have hsm := hg.1.1
  obtain ⟨e, ψ, h, hsrc⟩ := hp (g i (s₀, 0)) (hint i s₀)
  have hs : g i (s₀, 0) ∈ range ψ := h.mem_range _ (hint i s₀) hsrc
  have hcont : ContinuousAt (fun s : ℝ => g i (s, 0)) s₀ :=
    (hsm i).continuous.continuousAt.comp (by fun_prop)
  have hS : ∀ᶠ s in 𝓝 s₀, g i (s, 0) ∈ range ψ :=
    hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hvert : ∀ s, g i (s, 0) ∈ range ψ → IsVerticalAt o p g i s → twistDet p e g i s = 0 := by
    rintro s hsψ ⟨e', ψ', h', hsrc', h0⟩
    have hs' : g i (s, 0) ∈ range ψ' := h'.mem_range _ (hint i s) hsrc'
    exact h'.twistDet_eq_zero_of_twistDet_eq_zero h hsm i hs' hsψ h0
  have hT := h.differentiableAt_twistDet hsm i hs
  by_cases h0 : twistDet p e g i s₀ = 0
  · have hd : deriv (twistDet p e g i) s₀ ≠ 0 := hg.2.2 e ψ h i s₀ hsrc h0
    have hne := hT.hasDerivAt.eventually_ne (c := 0) hd
    rw [eventually_nhdsWithin_iff] at hne
    refine ⟨_, hS.and hne, fun s hsN hv => ?_⟩
    by_contra hcon
    exact hsN.2 hcon (hvert s hsN.1 hv)
  · have hne : ∀ᶠ s in 𝓝 s₀, twistDet p e g i s ≠ 0 := hT.continuousAt.eventually_ne h0
    exact ⟨_, hS.and hne, fun s hsN hv => absurd (hvert s hsN.1 hv) hsN.2⟩

/-- A regular band germ over a fibred map has a half-twist number: its vertical points with
parameter in `[0, 1)` are finitely many and the sign of each does not depend on the fibre
chart. -/
theorem IsRegularGerm.exists_isHalfTwistNumber_of_isFibred {o : Manifold.Orientation I M}
    {p : M → F} (hfib : IsFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M}
    (hg : IsRegularGerm o p g) : ∃ h, IsHalfTwistNumber o p g h := by
  have hfin : ∀ i : Fin n, {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ IsVerticalAt o p g i s}.Finite := by
    intro i
    choose N hN hNeq using fun s₀ : ℝ => hg.exists_mem_nhds_forall_isVerticalAt_eq hfib i s₀
    obtain ⟨t, -, ht⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).elim_nhds_subcover N
      fun s _ => hN s
    refine t.finite_toSet.subset fun s hs => ?_
    obtain ⟨x, hx, hsx⟩ := Set.mem_iUnion₂.1 (ht hs.1)
    have hsx' : s = x := hNeq x s hsx hs.2
    rw [hsx']
    exact hx
  have hW : {x : Fin n × ℝ | x.2 ∈ Ico (0 : ℝ) 1 ∧ IsVerticalAt o p g x.1 x.2}.Finite := by
    refine (Set.finite_iUnion fun i : Fin n => (hfin i).image fun s => (i, s)).subset ?_
    rintro ⟨i, s⟩ ⟨hs, hv⟩
    exact Set.mem_iUnion.2 ⟨i, s, ⟨⟨hs.1, hs.2.le⟩, hv⟩, rfl⟩
  choose e ψ hchart hsrc using fun x : Fin n × ℝ =>
    hfib (g x.1 (x.2, 0)) (hg.1.2.2.2.2 x.1 x.2)
  refine ⟨∑ x ∈ hW.toFinset, twistSign p (e x) (ψ x) g x.1 x.2, hW.toFinset,
    fun x => twistSign p (e x) (ψ x) g x.1 x.2, fun x => ?_, ?_, rfl⟩
  · rw [Set.Finite.mem_toFinset]
    rfl
  intro x hx e' ψ' h' hsrc'
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hx.2
  have hint := hg.1.2.2.2.2 x.1 x.2
  have hr := (hchart x).mem_range _ hint (hsrc x)
  have hr' := h'.mem_range _ hint hsrc'
  have hr₁ := h₁.mem_range _ hint hsrc₁
  have h0 : twistDet p (e x) g x.1 x.2 = 0 :=
    h₁.twistDet_eq_zero_of_twistDet_eq_zero (hchart x) hg.1.1 x.1 hr₁ hr h0₁
  have hne : deriv (fun s => e x (p (g x.1 (s, 0)))) x.2 ≠ 0 :=
    hg.2.1.1 (e x) (ψ x) (hchart x) x.1 x.2 (Set.mem_univ _) (hsrc x)
  exact ((hchart x).twistSign_eq h' hg.1.1 x.1 hr hr' h0 hne).symm

/-- A regular band germ over a smoothly fibred map to a surface has a half-twist number. -/
theorem IsRegularGerm.exists_isHalfTwistNumber [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space M] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g) :
    ∃ h, IsHalfTwistNumber o p g h :=
  hg.exists_isHalfTwistNumber_of_isFibred hp.1

end Skein.Fibred
