/-
The axis loop of the half-turn manifold and the periods of closed forms along it.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.HalfTurnOrientation
import Canon.Lemmas.Manifold.HalfTurnVolume
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.Manifold.TorusPeriod

/-!
# The axis loop of the half-turn manifold

The half-turn manifold is the quotient of `ℝ³` by the integer translations and the screw motion
`(x, y, z) ↦ (x + 1/2, -y, -z)`.  The segment from the origin to `(1/2, 0, 0)` closes up in the
quotient: it is the axis loop, whose class generates the first homology group modulo torsion.

## Main results

* `Manifold.HalfTurn.axisSimplex`, `Manifold.HalfTurn.axisClass`: the axis loop as a singular
  one-simplex, and its class in the first homology group.
* `Manifold.HalfTurn.windingHom_axisClass`: twice the winding number of a function of modulus
  one along the axis loop is the integral of its logarithmic derivative along the segment from
  the origin to `(1, 0, 0)`.
* `Manifold.HalfTurn.integral_angularForm_frame_zero`: the integral over the manifold of the
  component along the axis of the angular form of a function of modulus one is its winding
  number along the axis loop.
* `Manifold.HalfTurn.axisPhase`: the function induced by `exp (4 π i x)`, whose angular form is
  twice the form `dx`, with winding number one along the axis loop
  (`Manifold.HalfTurn.exists_windingHom_axisPhase`).
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory AlgebraicTopology CategoryTheory

noncomputable section

namespace Manifold

namespace HalfTurn

/-- The screw motion moves the points of the first axis of `ℝ³` by one half. -/
theorem screw_smul_single (x : ℝ) :
    screw (x • EuclideanSpace.single 0 (1 : ℝ)) =
      (x + 1 / 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  rw [screw_apply]
  fin_cases i <;> simp

/-- The first field of the twisted frame of `ℝ³` is the first vector of the standard basis. -/
theorem twist_zero (z : EuclideanSpace ℝ (Fin 3)) :
    twist 0 z = EuclideanSpace.single 0 (1 : ℝ) := by
  ext j
  rw [twist_apply]
  fin_cases j <;> simp [twistMatrix]

/-- The axis loop of the half-turn manifold, as a singular one-simplex: a point `s` of the
standard simplex is sent to the image of `(t / 2, 0, 0)`, for `t` the coordinate of `s` at the
vertex `1`.  The segment from the origin to `(1/2, 0, 0)` closes up because the screw motion
carries its origin to its end. -/
def axisSimplex : C(stdSimplex ℝ (Fin 2), HalfTurn) :=
  ⟨fun s => proj (((s : Fin 2 → ℝ) 1 / 2) • EuclideanSpace.single 0 (1 : ℝ)),
    continuous_proj.comp
      ((((continuous_apply 1).comp continuous_subtype_val).div_const 2).smul continuous_const)⟩

/-- The axis loop starts and ends at the same point. -/
theorem axisSimplex_vertex :
    axisSimplex (stdSimplex.vertex 0) = axisSimplex (stdSimplex.vertex 1) := by
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  show proj (_ • EuclideanSpace.single 0 (1 : ℝ)) = proj (_ • EuclideanSpace.single 0 (1 : ℝ))
  rw [h6, h7, zero_div, ← proj_screw_eq, screw_smul_single, zero_add]

/-- The class of the axis loop in the first homology group of the half-turn manifold. -/
def axisClass : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn) :=
  cycleClass ℤ (singularChainComplexB ℤ HalfTurn) 1
    (singularChainComplexB.ofSimplex ℤ 1 axisSimplex)

/-- **The winding number along the axis loop.**  Let `F` be a continuously differentiable
function of modulus one on the half-turn manifold, with class `α`.  Twice the value of `α` on
the axis loop is the integral of `(1 / 2π) Im (conj F · ∂₀ F)` along the segment from the origin
to `(1, 0, 0)`, which runs twice through the axis loop. -/
theorem windingHom_axisClass {F : HalfTurn → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : IsWindingHom F α) :
    2 * (α axisClass : ℝ) = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..1,
      (starRingEnd ℂ (F (proj (t • EuclideanSpace.single 0 (1 : ℝ)))) *
        fderiv ℝ (F ∘ proj) (t • EuclideanSpace.single 0 (1 : ℝ))
          (EuclideanSpace.single 0 (1 : ℝ))).im := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ,
      g = fun t => (F ∘ proj) (t • EuclideanSpace.single 0 (1 : ℝ)) := ⟨_, rfl⟩
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) t := by
    intro t
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hgc : ContDiff ℝ 1 g := by
    rw [hg]
    exact hF.comp (contDiff_id.smul contDiff_const)
  have hgd : ∀ t, deriv g t = fderiv ℝ (F ∘ proj) (t • EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) := by
    intro t
    have h1 : HasFDerivAt (F ∘ proj) (fderiv ℝ (F ∘ proj)
        (t • EuclideanSpace.single 0 (1 : ℝ))) (t • EuclideanSpace.single 0 (1 : ℝ)) :=
      (hF.differentiable one_ne_zero _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt t (hline t)
    rw [hg]
    exact h2.deriv
  have hg1 : ∀ t, ‖g t‖ = 1 := by
    intro t
    rw [hg]
    exact hα.2.1 _
  obtain ⟨Θ, hΘc, hΘ, hΘi⟩ := exists_angle_of_norm_eq_one hgc hg1
  -- two angle functions of the axis loop: the two halves of the segment
  let θ₁ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => Θ ((s : Fin 2 → ℝ) 1 / 2),
      hΘc.comp (((continuous_apply 1).comp continuous_subtype_val).div_const 2)⟩
  let θ₂ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => Θ ((s : Fin 2 → ℝ) 1 / 2 + 1 / 2),
      hΘc.comp ((((continuous_apply 1).comp continuous_subtype_val).div_const 2).add
        continuous_const)⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have k₁ := hα.2.2 axisSimplex θ₁ axisSimplex_vertex (fun s => by
    have h8 := hΘ ((s : Fin 2 → ℝ) 1 / 2)
    rw [hg] at h8
    exact h8)
  have k₂ := hα.2.2 axisSimplex θ₂ axisSimplex_vertex (fun s => by
    have h8 := hΘ ((s : Fin 2 → ℝ) 1 / 2 + 1 / 2)
    rw [hg] at h8
    show F (proj (((s : Fin 2 → ℝ) 1 / 2) • EuclideanSpace.single 0 (1 : ℝ))) = _
    rw [← proj_screw_eq, screw_smul_single]
    exact h8)
  have e₁ : (α axisClass : ℝ) = Θ (1 / 2) - Θ 0 := by
    refine k₁.trans ?_
    show Θ _ - Θ _ = _
    rw [h6, h7, zero_div]
  have e₂ : (α axisClass : ℝ) = Θ 1 - Θ (1 / 2) := by
    refine k₂.trans ?_
    show Θ _ - Θ _ = _
    rw [h6, h7, zero_div, zero_add]
    norm_num
  have e₃ : 2 * (α axisClass : ℝ) = Θ 1 - Θ 0 := by linarith
  rw [e₃, hΘi 0 1]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  show (starRingEnd ℂ (g t) * deriv g t).im = _
  rw [hgd t, hg]
  rfl

/-- **The axis component of a closed one-form with integral periods.**  Let `F` be a smooth
function of modulus one on the half-turn manifold, with class `α`.  The integral over the
manifold, for the volume of the twisted frame `e`, of the component along `e 0` of the angular
form `(1 / 2π) Im (conj F dF)` is the value of `α` on the axis loop: the manifold has volume
one half, and the lines in the direction `e 0` close up after running twice through the axis
loop. -/
theorem integral_angularForm_frame_zero {F : HalfTurn → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : IsWindingHom F α) :
    ∫ Q, angularForm (𝓡 3) F Q (fun _ => frame 0 Q) ∂frameVolume frame = α axisClass := by
  have hFp : ContDiff ℝ 1 (F ∘ proj) :=
    ((contMDiff_iff_contDiff_comp_proj F).1 hF).of_le (by simp)
  -- the class of the function read on the torus
  let f : C(FlatTorus 3, HalfTurn) := ⟨mk, continuous_mk⟩
  have hα' : IsWindingHom (fun q => F (mk q))
      (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom) := by
    refine ⟨hα.1.comp continuous_mk, fun q => hα.2.1 (mk q), fun σ θ hσ hθ => ?_⟩
    have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
    show ((α ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
    rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
    exact hα.2.2 (f.comp σ) θ (congrArg f hσ) hθ
  have hFp' : ContDiff ℝ 1 ((fun q => F (mk q)) ∘ FlatTorus.proj) := hFp
  have h1 := FlatTorus.integral_logDeriv_coord_mul hFp' hα' 0 (g := fun _ => (1 : ℝ))
    continuous_const (fun _ _ => rfl)
  have h2 := FlatTorus.windingHom_coordSimplex hFp' hα' 0 0
  simp only [zero_add] at h2
  have h3 := windingHom_axisClass hFp hα
  rw [h2.trans h3.symm] at h1
  -- the left-hand side, read on the torus
  have hc : Continuous fun Q => angularForm (𝓡 3) F Q (fun _ => frame 0 Q) :=
    (contMDiff_angularForm_frame isLocalFrameOn_frame hF 0).continuous
  have h5 := integral_comp_mk (fun Q => angularForm (𝓡 3) F Q (fun _ => frame 0 Q))
  rw [FlatTorus.integral_haar_eq_integral_unitBox
    (g := fun q => angularForm (𝓡 3) F (mk q) (fun _ => frame 0 (mk q)))
    (hc.comp continuous_mk).aestronglyMeasurable] at h5
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      angularForm (𝓡 3) F (mk (FlatTorus.proj x)) (fun _ => frame 0 (mk (FlatTorus.proj x))) =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (mk (FlatTorus.proj x))) *
        fderiv ℝ ((fun q => F (mk q)) ∘ FlatTorus.proj) x
          (EuclideanSpace.single 0 (1 : ℝ))).im * 1 := by
    intro x
    have h := angularForm_apply_frame (I := 𝓡 3) (e := frame) F 0 (proj x)
    rw [frameDeriv_frame_proj, twist_zero] at h
    rw [mul_one]
    exact h
  simp only [hpt] at h5
  rw [h1] at h5
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h5
  linarith

/-- The function of modulus one on the half-turn manifold induced by `exp (4 π i x)`, for `x`
the first coordinate of `ℝ³`: it is invariant under the integer translations and under the screw
motion, which moves `x` by one half. -/
def axisPhase (Q : HalfTurn) : ℂ :=
  Complex.exp (4 * π * ((lift Q) 0 : ℝ) * Complex.I)

/-- The function `exp (4 π i x)` does not change when `x` moves by a half integer. -/
theorem exp_four_pi_add (a : ℝ) (m : ℤ) :
    Complex.exp (4 * π * ((a + m / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (4 * π * (a : ℂ) * Complex.I) := by
  have h : (4 * π * ((a + m / 2 : ℝ) : ℂ) * Complex.I : ℂ) =
      4 * π * (a : ℂ) * Complex.I + m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The function `Manifold.HalfTurn.axisPhase`, read on `ℝ³`. -/
theorem axisPhase_proj (z : EuclideanSpace ℝ (Fin 3)) :
    axisPhase (proj z) = Complex.exp (4 * π * (z 0 : ℝ) * Complex.I) := by
  unfold axisPhase
  rcases proj_eq_proj_iff_exists.1 (proj_lift (proj z)) with h | h
  · obtain ⟨n, hn⟩ := h 0
    have h0 : z 0 = lift (proj z) 0 + ((2 * n : ℤ) : ℝ) / 2 := by
      push_cast
      linarith
    rw [h0, exp_four_pi_add]
  · obtain ⟨n, hn⟩ := h.1
    have h0 : z 0 = lift (proj z) 0 + ((2 * n + 1 : ℤ) : ℝ) / 2 := by
      push_cast
      linarith
    rw [h0, exp_four_pi_add]

/-- The function `Manifold.HalfTurn.axisPhase` has modulus one. -/
theorem norm_axisPhase (Q : HalfTurn) : ‖axisPhase Q‖ = 1 := by
  have h : (4 * π * ((lift Q) 0 : ℝ) * Complex.I : ℂ) =
      ((4 * π * (lift Q) 0 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [axisPhase, h, Complex.norm_exp_ofReal_mul_I]

/-- The function `Manifold.HalfTurn.axisPhase` is smooth. -/
theorem contMDiff_axisPhase : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ axisPhase := by
  rw [contMDiff_iff_contDiff_comp_proj]
  have h : (axisPhase ∘ proj : EuclideanSpace ℝ (Fin 3) → ℂ) = fun z =>
      Complex.exp (4 * π * (z 0 : ℝ) * Complex.I) := funext axisPhase_proj
  rw [h]
  have hj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hj)).mul contDiff_const)

/-- The derivative of the function `exp (4 π i x)` on `ℝ³`. -/
theorem fderiv_axisPhase_proj (z v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (axisPhase ∘ proj) z v =
      axisPhase (proj z) * (4 * π * (v 0 : ℝ) * Complex.I) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (4 * π * Complex.I)).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
  have hL : ∀ w : EuclideanSpace ℝ (Fin 3), L w = 4 * π * (w 0 : ℝ) * Complex.I := fun w => by
    show (4 * π * Complex.I : ℂ) * ((w 0 : ℝ) : ℂ) = _
    ring
  have hfun : (axisPhase ∘ proj : EuclideanSpace ℝ (Fin 3) → ℂ) = fun w =>
      Complex.exp (L w) := by
    funext w
    rw [Function.comp_apply, axisPhase_proj, hL]
  have h := (L.hasFDerivAt (x := z)).cexp
  rw [hfun, h.fderiv, axisPhase_proj, ← hL z, ← hL v]
  rfl

/-- **The angular form of `exp (4 π i x)` is twice the form `dx`.**  On the fields of the
twisted frame of the half-turn manifold it takes the value `2` on the first, the direction of
the axis, and `0` on the two others. -/
theorem angularForm_axisPhase_apply_frame (Q : HalfTurn) (i : Fin 3) :
    angularForm (𝓡 3) axisPhase Q (fun _ => frame i Q) = if i = 0 then 2 else 0 := by
  obtain ⟨z, rfl⟩ := proj_surjective Q
  have h1 : starRingEnd ℂ (axisPhase (proj z)) * axisPhase (proj z) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_axisPhase]
    simp
  rw [angularForm_apply_frame, frameDeriv_frame_proj, fderiv_axisPhase_proj, twist_apply_zero,
    ← mul_assoc, h1, one_mul]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  split_ifs
  · have h2 : (4 * π * ((1 : ℝ) : ℂ) * Complex.I : ℂ).im = 4 * π := by simp
    rw [h2]
    field_simp
    ring
  · simp

/-- **The class of `exp (4 π i x)`.**  The function `Manifold.HalfTurn.axisPhase` has a class in
`H¹` of the half-turn manifold: a homomorphism from the first homology group to the integers
which gives its winding numbers along loops. -/
theorem exists_windingHom_axisPhase :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ,
      IsWindingHom axisPhase α := by
  obtain ⟨αc, hαc, -⟩ := exists_windingHom_circle_coe
  have hcont : Continuous axisPhase := contMDiff_axisPhase.continuous
  let f : C(HalfTurn, Circle) :=
    ⟨fun Q => ⟨axisPhase Q, mem_sphere_zero_iff_norm.2 (norm_axisPhase Q)⟩,
      hcont.subtype_mk _⟩
  refine ⟨αc.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom,
    hcont, norm_axisPhase, fun σ θ hσ hθ => ?_⟩
  have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
  show ((αc ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
    (cycleClass ℤ (singularChainComplexB ℤ HalfTurn) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
  exact hαc (f.comp σ) θ (congrArg f hσ) hθ

/-- The class of `exp (4 π i x)` takes the value `1` on the axis loop of the half-turn
manifold, along which `x` runs from `0` to `1 / 2`. -/
theorem windingHom_axisPhase_axisClass
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : IsWindingHom axisPhase α) : α axisClass = 1 := by
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => (s : Fin 2 → ℝ) 1, (continuous_apply 1).comp continuous_subtype_val⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have h := hα.2.2 axisSimplex θ axisSimplex_vertex (fun s => by
    show axisPhase (proj (((s : Fin 2 → ℝ) 1 / 2) • EuclideanSpace.single 0 (1 : ℝ))) =
      Complex.exp (2 * π * ((s : Fin 2 → ℝ) 1 : ℝ) * Complex.I)
    rw [axisPhase_proj]
    congr 1
    simp
    ring)
  have h8 : ((α axisClass : ℤ) : ℝ) = 1 := by
    refine h.trans ?_
    show ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 -
      ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 = 1
    rw [h6, h7, sub_zero]
  exact_mod_cast h8

end HalfTurn

end Manifold
