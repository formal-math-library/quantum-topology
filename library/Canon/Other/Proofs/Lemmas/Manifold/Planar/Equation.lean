import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Curves in the plane of a diagram as zero sets on the sphere

A function `e` of space that grows at infinity gives, with the coordinate `x₁`, a continuous map
of the sphere to the plane whose zeros are those of `e` in the plane `x₁ = 0`. Where the zeros are
a curve in whose plane normal `e` increases, meridians of the curve wind once round the origin
under this map.

## Main definitions

* `Canon.planarMap e`, `Canon.sphereMap e`: the map on space and on the sphere.

## Main results

* `Canon.continuous_sphereMap`
* `Canon.hasLogShift_sphereMap`
-/

noncomputable section

open Set Filter
open scoped Topology Real Manifold ContDiff

namespace Canon

variable {e : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A function of space and the coordinate `x₁` as one bounded function with values in the
plane. -/
def planarMap (e : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (√(1 + e x ^ 2 + x 1 ^ 2))⁻¹ • (⟨-e x, x 1⟩ : ℂ)

open Classical in
/-- The map `planarMap e` on the sphere, with the value `-1` at infinity. -/
def sphereMap (e : EuclideanSpace ℝ (Fin 3) → ℝ) (q : SphereThree) : ℂ :=
  if q = SphereThree.northPole then -1 else planarMap e (ofSphereThree q)

lemma sphereMap_toSphereThree (x : EuclideanSpace ℝ (Fin 3)) :
    sphereMap e (toSphereThree x) = planarMap e x := by
  simp [sphereMap, toSphereThree_ne_northPole, ofSphereThree_toSphereThree]

lemma planarMap_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    planarMap e x = 0 ↔ e x = 0 ∧ x 1 = 0 := by
  have h : 0 < √(1 + e x ^ 2 + x 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp [planarMap, h.ne', Complex.ext_iff]

lemma sphereMap_eq_zero_iff (q : SphereThree) :
    sphereMap e q = 0 ↔ q ∈ toSphereThree '' {x | e x = 0 ∧ x 1 = 0} := by
  rcases eq_or_ne q SphereThree.northPole with rfl | hq
  · refine iff_of_false (by simp [sphereMap]) ?_
    rintro ⟨x, -, hx⟩
    exact toSphereThree_ne_northPole _ hx
  · rw [show q = toSphereThree (ofSphereThree q) from (toSphereThree_ofSphereThree hq).symm,
      sphereMap_toSphereThree, planarMap_eq_zero_iff, toSphereThree_injective.mem_set_image]
    rfl

lemma continuous_planarMap (he : Continuous e) : Continuous (planarMap e) := by
  have hz : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (⟨-e x, x 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (he.neg.prodMk (by fun_prop))
  exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
    √(1 + e x ^ 2 + x 1 ^ 2)).inv₀
      fun x => (Real.sqrt_pos.2 (by positivity)).ne').smul hz

/-- A function bounded below by the square of `x₁` less a constant, and tending to infinity, has
the value `-1` at infinity. -/
lemma tendsto_planarMap {C : ℝ} (hy : ∀ x, x 1 ^ 2 - C ≤ e x)
    (hinf : Tendsto e (cocompact (EuclideanSpace ℝ (Fin 3))) atTop) :
    Tendsto (planarMap e) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (-1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      ((tendsto_const_nhds (x := (4 + 2 * |C| : ℝ))).div_atTop hinf))
  filter_upwards [hinf.eventually_ge_atTop 1] with x hx
  simp only [Function.comp_apply]
  refine Real.le_sqrt_of_sq_le ?_
  set F := e x
  set D := √(1 + F ^ 2 + x 1 ^ 2) with hD
  have hD2 : D ^ 2 = 1 + F ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hFD : F ≤ D := Real.le_sqrt_of_sq_le (by nlinarith)
  have hDpos : 0 < D := by linarith
  have hn : ‖planarMap e x - -1‖ ^ 2 = ((D - F) / D) ^ 2 + (x 1 / D) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [planarMap, ← hD, F]
    field_simp
    ring
  rw [hn, div_pow, div_pow, ← add_div, div_le_div_iff₀ (by positivity) (by linarith)]
  have h1 : (D - F) ^ 2 ≤ 1 + x 1 ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hFD) (show (0 : ℝ) ≤ F by linarith)]
  have h2 : x 1 ^ 2 ≤ F + |C| := by linarith [hy x, le_abs_self C]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ F by linarith), abs_nonneg C,
    mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ F by linarith),
    mul_nonneg (abs_nonneg C) (show (0 : ℝ) ≤ F * (F - 1) by nlinarith)]

/-- Such a function gives a continuous map of the sphere. -/
theorem continuous_sphereMap (he : Continuous e) {C : ℝ} (hy : ∀ x, x 1 ^ 2 - C ≤ e x)
    (hinf : Tendsto e (cocompact (EuclideanSpace ℝ (Fin 3))) atTop) :
    Continuous (sphereMap e) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hoff : ∀ q ≠ SphereThree.northPole, ContinuousAt (sphereMap e) q := fun q hq => by
    refine (((continuous_planarMap he).continuousAt).comp
      (continuousOn_ofSphereThree.continuousAt
        (isOpen_compl_singleton.mem_nhds hq))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hq] with r hr
    exact if_neg hr
  rcases eq_or_ne q SphereThree.northPole with rfl | hq
  · rw [ContinuousAt, show sphereMap e SphereThree.northPole = -1 by simp [sphereMap]]
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 (tendsto_planarMap hy hinf hU)
    refine mem_of_superset ((hK.image continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp) fun r hr => ?_
    rcases eq_or_ne r SphereThree.northPole with rfl | hr'
    · simpa [sphereMap] using mem_of_mem_nhds hU
    · rw [mem_preimage, ← toSphereThree_ofSphereThree hr', sphereMap_toSphereThree]
      exact hKU fun h => hr ⟨_, h, toSphereThree_ofSphereThree hr'⟩
  · exact hoff q hq

/-- At a zero in the plane the differential is `-D` and that of `x₁`. -/
lemma hasFDerivAt_planarMap {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt e D p) (he : e p = 0) (hp : p 1 = 0) :
    HasFDerivAt (planarMap e) ((-D).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I) p := by
  have hy : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hz : HasFDerivAt (fun x => (⟨-e x, x 1⟩ : ℂ)) ((-D).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I) p := by
    refine ((hD.neg.smul_const (1 : ℂ)).fun_add (hy.smul_const Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    apply Complex.ext <;> simp
  have hc := (((hD.pow 2).const_add 1).fun_add (hy.pow 2)).sqrt (by positivity)
  have h := (hc.differentiableAt.inv (Real.sqrt_pos.2 (by positivity)).ne').hasFDerivAt.smul hz
  refine h.congr_fderiv ?_
  ext v
  simp [he, hp]
  exact Or.inr rfl

/-- Let a positively oriented copy of space in the sphere run along a curve in the plane as its
vertical axis, and let the zeros of `sphereMap e` in it lie on the axis. If at some point of the
axis `e` increases in the plane normal of the curve, then the horizontal unit circle winds once
round the origin under this map. -/
theorem hasLogShift_sphereMap {φ : EuclideanSpace ℝ (Fin 3) → SphereThree}
    (hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x)
    (hor : IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) φ)
    (hec : Continuous (sphereMap e)) {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ → ℝ}
    (hs : StrictMono s) (hsc : Continuous s)
    (hline : ∀ z, φ !₂[0, 0, z] = toSphereThree (c (s z)))
    (hzero : ∀ x, sphereMap e (φ x) = 0 → x 0 = 0 ∧ x 1 = 0) (z₀ : ℝ)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hD : HasFDerivAt e D (c (s z₀)))
    (hDy : D !₂[0, 1, 0] = 0) {v : EuclideanSpace ℝ (Fin 3)} (hcv : HasDerivAt c v (s z₀))
    (hflat : ∀ᶠ τ in 𝓝 (s z₀), c τ 1 = 0 ∧ e (c τ) = 0) (hpos : 0 < D (planeFraming v)) :
    HasLogShift (fun t => sphereMap e (φ (horizontalCircle t))) 1 := by
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x => (hloc x).contMDiffAt.continuousAt
  have hproj : ∀ {u : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {γ' : EuclideanSpace ℝ (Fin 3)}
      (i : Fin 3), HasDerivAt γ γ' u → HasDerivAt (fun t => γ t i) (γ' i) u := fun i h =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ h
  set x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, z₀] with hx₀
  set τ := s z₀ with hτ
  have h0 : φ x₀ = toSphereThree (c τ) := hline z₀
  set ψ := ofSphereThree ∘ φ with hψ
  have hψ0 : ψ x₀ = c τ := by rw [hψ, Function.comp_apply, h0, ofSphereThree_toSphereThree]
  have hφd : MDifferentiableAt (𝓡 3) (𝓡 3) φ x₀ :=
    (hloc x₀).contMDiffAt.mdifferentiableAt (by simp)
  have hval : DifferentiableAt ℝ (fun x => (φ x).1) x₀ := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
    exact mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).comp x₀ hφd)
  have hne : φ x₀ ≠ SphereThree.northPole := h0 ▸ toSphereThree_ne_northPole _
  have hψd : DifferentiableAt ℝ ψ x₀ := by
    have h3 : (φ x₀).1 3 ≠ 1 := fun e => hne ((SphereThree.eq_northPole_iff _).2 e)
    exact DifferentiableAt.comp (g := stereographicExtension) (f := fun x => (φ x).1) x₀
      (differentiableAt_stereographicExtension h3) hval
  set A := fderiv ℝ ψ x₀ with hA
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    have he : toSphereThree ∘ ψ =ᶠ[𝓝 x₀] φ := by
      filter_upwards [hφc.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hne)] with x hx
      exact toSphereThree_ofSphereThree hx
    have hpo : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) ψ x₀ :=
      (preservesOrientationAt_toSphereThree (ψ x₀)).of_comp_left
        (PreservesOrientationAt.congr (hor x₀) he)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp)) hψd.mdifferentiableAt
    unfold PreservesOrientationAt at hpo
    rw [show differential (𝓡 3) (𝓡 3) ψ x₀ = A by rw [differential, mfderiv_eq_fderiv]] at hpo
    exact (preservesOrientation_self_iff_det_pos _ _).1 hpo
  set w := A !₂[0, 0, 1] with hw
  have hup : HasDerivAt (fun z : ℝ => (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)))
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) z₀ := by
    have h := (hasDerivAt_id z₀).smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    ext i; fin_cases i <;> simp
  have hcs : HasDerivAt (fun z => c (s z)) w z₀ := by
    refine (hψd.hasFDerivAt.comp_hasDerivAt z₀ hup).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, hψ]
    rw [hline, ofSphereThree_toSphereThree]
  have hflat' : ∀ᶠ z in 𝓝 z₀, c (s z) 1 = 0 ∧ e (c (s z)) = 0 :=
    hsc.continuousAt.eventually hflat
  have hw1 : w 1 = 0 := (hproj 1 hcs).unique ((hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq
    (hflat'.mono fun z hz => hz.1))
  have hv1 : v 1 = 0 := (hproj 1 hcv).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
    (hflat.mono fun z hz => hz.1))
  have hdw : D w = 0 := (hD.comp_hasDerivAt z₀ hcs).unique
    ((hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq (hflat'.mono fun z hz => hz.2))
  have hdv : D v = 0 := (hD.comp_hasDerivAt τ hcv).unique
    ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq (hflat.mono fun z hz => hz.2))
  set p := D !₂[1, 0, 0]
  set q := D !₂[0, 0, 1]
  have hD' : ∀ u, D u = p * u 0 + q * u 2 := fun u => by
    conv_lhs => rw [show u = u 0 • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      u 1 • !₂[0, 1, 0] + u 2 • !₂[0, 0, 1] by ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, hDy, smul_eq_mul, p, q]
    ring
  rw [hD'] at hdw hdv
  rw [hD', show planeFraming v 0 = -v 2 by simp [planeFraming],
    show planeFraming v 2 = v 0 by simp [planeFraming]] at hpos
  set n := v 0 ^ 2 + v 2 ^ 2 with hn
  have hn2 : 0 < n := by
    rcases ne_or_eq (v 0) 0 with h | h
    · positivity
    · have : v 2 ≠ 0 := fun h2 => by simp [h, h2] at hpos
      positivity
  set l := v 0 * w 0 + v 2 * w 2 with hl
  have hl0 : 0 ≤ l := by
    set g : ℝ → ℝ := fun u => v 0 * c u 0 + v 2 * c u 2 with hg
    have hgd : HasDerivAt g n τ := by
      refine (((hproj 0 hcv).const_mul (v 0)).fun_add ((hproj 2 hcv).const_mul (v 2))).congr_deriv ?_
      rw [hn]; ring
    have hcomp : HasDerivAt (fun z => g (s z)) l z₀ :=
      ((hproj 0 hcs).const_mul (v 0)).fun_add ((hproj 2 hcs).const_mul (v 2))
    have hinc : ∀ᶠ u in 𝓝[>] τ, g τ ≤ g u := by
      have hsl := ((hasDerivAt_iff_tendsto_slope.1 hgd).mono_left
        (nhdsWithin_mono τ (s := Ioi τ) fun u (hu : τ < u) => hu.ne')).eventually
          (eventually_gt_nhds hn2)
      filter_upwards [hsl, self_mem_nhdsWithin] with u hu (hu' : τ < u)
      rw [slope_def_field] at hu
      have := (div_pos_iff_of_pos_right (sub_pos.2 hu')).1 hu
      linarith
    have hmaps : Tendsto s (𝓝[>] z₀) (𝓝[>] τ) := tendsto_nhdsWithin_iff.2
      ⟨hsc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z (hz : z₀ < z) => hs hz⟩
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono z₀ (s := Ioi z₀) fun z (hz : z₀ < z) => hz.ne')) ?_
    filter_upwards [self_mem_nhdsWithin, hmaps.eventually hinc] with z (hz : z₀ < z) hzb
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 hzb) (sub_nonneg.2 hz.le)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hdet
  have eA : ∀ i j, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap i j =
        (A (EuclideanSpace.single j 1)) i := fun i j => by
    simp [LinearMap.toMatrix_apply]
  have b0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = !₂[1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have b1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = !₂[0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have b2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = !₂[0, 0, 1] := by
    ext i; fin_cases i <;> simp
  simp only [eA, b0, b1, b2, ← hw, hw1] at hdet
  set a := A !₂[1, 0, 0]
  set b := A !₂[0, 1, 0]
  have him : 0 < -(p * a 0 + q * a 2) * b 1 + a 1 * (p * b 0 + q * b 2) := by
    set X := -(p * a 0 + q * a 2) * b 1 + a 1 * (p * b 0 + q * b 2) with hX
    set B := p * -v 2 + q * v 0
    set Δ := v 0 * (a 1 * b 2 - a 2 * b 1) + v 2 * (a 0 * b 1 - a 1 * b 0)
    have key : n * X = B * Δ := by linear_combination (-(v 0 * a 0 * b 1) - v 2 * a 2 * b 1 +
      v 0 * a 1 * b 0 + v 2 * a 1 * b 2) * hdv
    have hww : B * (n * w 0 - l * v 0) = 0 ∧ B * (n * w 2 - l * v 2) = 0 := by
      constructor
      · linear_combination (-n * v 2) * hdw + (l * v 2) * hdv
      · linear_combination (n * v 0) * hdw + (-(l * v 0)) * hdv
    have hw0 : n * w 0 = l * v 0 := by
      have := hww.1
      simp only [mul_eq_zero, hpos.ne', false_or] at this
      linarith
    have hw2 : n * w 2 = l * v 2 := by
      have := hww.2
      simp only [mul_eq_zero, hpos.ne', false_or] at this
      linarith
    have hlΔ : 0 < l * Δ := by
      refine lt_of_lt_of_eq (mul_pos hn2 hdet) ?_
      linear_combination (a 1 * b 2 - a 2 * b 1) * hw0 + (a 0 * b 1 - a 1 * b 0) * hw2
    exact pos_of_mul_pos_right
      (lt_of_lt_of_eq (mul_pos hpos (pos_of_mul_pos_right hlΔ hl0)) key.symm) hn2.le
  obtain ⟨he0, hc1⟩ := hflat.self_of_nhds
  set L := ((-D).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I).comp A
  have hfd : HasFDerivAt (fun x => sphereMap e (φ x)) L x₀ := by
    refine (HasFDerivAt.comp x₀ (g := planarMap e) ?_ hψd.hasFDerivAt).congr_of_eventuallyEq ?_
    · rw [hψ0]; exact hasFDerivAt_planarMap hD hc1 he0
    · filter_upwards [hφc.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hne)] with x hx
      exact if_neg hx
  have hL := hasLogShift_horizontalCircle (f := fun x => sphereMap e (φ (x + x₀))) (L := L)
    (hec.comp (hφc.comp (by fun_prop)))
    (by
      have := (show HasFDerivAt (fun x => sphereMap e (φ x)) L (0 + x₀) by
        rwa [zero_add]).comp (0 : EuclideanSpace ℝ (Fin 3)) ((hasFDerivAt_id _).add_const x₀)
      simpa [Function.comp_def] using this)
    (by simp [h0, sphereMap_toSphereThree, planarMap_eq_zero_iff, hc1, he0])
    (fun x hx => by simpa [hx₀] using hzero _ hx)
    (by simp [L, hD']; linarith)
  let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
  have h := hasLogShift_of_homotopy
    (F := fun u t => sphereMap e (φ (horizontalCircle t + (1 - clamp u) • x₀)))
    (hec.comp (hφc.comp ((continuous_horizontalCircle.comp continuous_snd).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 - clamp p.1).smul continuous_const))))
    (fun u t => by simp [periodic_horizontalCircle t])
    (fun u t h => by
      have := hzero _ h
      simp [horizontalCircle, hx₀] at this
      simpa [this.1, this.2] using Real.sin_sq_add_cos_sq (2 * π * t))
    (a := 0) (by simpa [clamp] using hL) 1
  simpa [clamp] using h

end Canon

end
