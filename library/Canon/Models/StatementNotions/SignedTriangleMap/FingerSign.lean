/-
The holomorphic triangles of the finger moves have signs.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Sanity
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.LowerCount
import Canon.Lemmas.StatementNotions.SignedTriangleMap.ImmersedTriangle
import Canon.Models.StatementNotions.SignedTriangleMap.OtherCrossing

/-!
# The signs of the triangles of the finger moves

For the complex structure the meridian, the longitude and its finger have one holomorphic
triangle, which is embedded in the plane.  So every system of orientations gives it a sign.  The
same holds after the exchange of the angles, for the finger of the meridian.

## Main results

* `StatementNotions.exists_hasTriangleSign_finger`: the triangle of the finger of the longitude.
* `StatementNotions.exists_hasTriangleSign_finger'`: that of the finger of the meridian.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves
open FarFloer.ContactIndependence (TriangleOrientation)
open HeegaardFloer.ClassMaslov (turn)
open HeegaardFloer.ModelDisk (exp_pi_div_two_mul_I')

noncomputable section

namespace StatementNotions

section Directions

variable {p : AngleTorus} {w : ℂ} (hs : AngleTorus.proj w ∈ (AngleTorus.chart p).source)

include hs

/-- The direction of the meridian. -/
theorem turn_lowerCircle (h : w.im = π) :
    turn (chartVelocity (AngleTorus.chart p) (lowerCircle 0) (Circle.exp w.re)) =
      exp ((2 * 0 : ℝ) * I) := by
  rw [chartVelocity_eq_deriv (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ) + (π : ℝ) * I) (f' := 1)
    (fun θ => ?_) ?_ (proj_right h ▸ hs)]
  · exact turn_eq_of_eq one_pos (by simp)
  · simpa using (((hasDerivAt_id (0 : ℝ)).const_add w.re).ofReal_comp).add_const ((π : ℂ) * I)
  · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
    rfl

/-- The direction of the longitude. -/
theorem turn_upperCircle (h : w.re = π) :
    turn (chartVelocity (AngleTorus.chart p) (upperCircle 0) (Circle.exp w.im)) =
      exp ((2 * (π / 2) : ℝ) * I) := by
  rw [chartVelocity_eq_deriv (f := fun θ : ℝ => ((π : ℝ) : ℂ) + ((w.im + θ : ℝ) : ℂ) * I)
    (f' := I) (fun θ => ?_) ?_ (proj_lower h ▸ hs)]
  · exact turn_eq_of_eq one_pos (by simp [exp_pi_div_two_mul_I])
  · simpa using ((((hasDerivAt_id (0 : ℝ)).const_add w.im).ofReal_comp).mul_const I).const_add
      (π : ℂ)
  · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
    rfl

/-- The direction of the finger of the longitude. -/
theorem turn_finger (h : w.re = π + Real.cos w.im) :
    turn (chartVelocity (AngleTorus.chart p) (finger 0) (Circle.exp w.im)) =
      exp ((2 * (π / 2 + Real.arctan (Real.sin w.im)) : ℝ) * I) := by
  rw [chartVelocity_eq_deriv (f := fun θ : ℝ => ((π + Real.cos (w.im + θ) : ℝ) : ℂ) +
      ((w.im + θ : ℝ) : ℂ) * I) (f' := ((-Real.sin w.im : ℝ) : ℂ) + I) (fun θ => ?_) ?_
    (proj_upper h ▸ hs)]
  · refine turn_eq_of_eq (r := √(1 + Real.sin w.im ^ 2)) (Real.sqrt_pos.2 (by positivity)) ?_
    have h0 : (0 : ℝ) < √(1 + Real.sin w.im ^ 2) := Real.sqrt_pos.2 (by positivity)
    apply Complex.ext
    · rw [add_re, ofReal_re, I_re, add_zero, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan]
      field_simp
      ring
    · rw [add_im, ofReal_im, I_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_arctan]
      field_simp
      ring
  · have h1 : HasDerivAt (fun θ : ℝ => w.im + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    simpa [Pi.add_def] using (h1.cos.const_add π).ofReal_comp.add (h1.ofReal_comp.mul_const I)
  · rw [AngleTorus.proj_ofReal_add, ← Circle.exp_add]
    show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
    rw [fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re]

omit hs in
/-- A point over the curve `y = π + cos x` is on the finger of the meridian. -/
theorem proj_finger' (h : w.im = π + Real.cos w.re) :
    AngleTorus.proj w = finger' 0 (Circle.exp w.re) := by
  show AngleTorus.mk _ (Circle.exp _) = swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _)
  rw [h, fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
  rfl

/-- The direction of the finger of the meridian. -/
theorem turn_finger' (h : w.im = π + Real.cos w.re) :
    turn (chartVelocity (AngleTorus.chart p) (finger' 0) (Circle.exp w.re)) =
      exp ((2 * -Real.arctan (Real.sin w.re) : ℝ) * I) := by
  rw [chartVelocity_eq_deriv (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ) +
      ((π + Real.cos (w.re + θ) : ℝ) : ℂ) * I) (f' := 1 + ((-Real.sin w.re : ℝ) : ℂ) * I)
    (fun θ => ?_) ?_ (proj_finger' h ▸ hs)]
  · refine turn_eq_of_eq (r := √(1 + Real.sin w.re ^ 2)) (Real.sqrt_pos.2 (by positivity)) ?_
    have h0 : (0 : ℝ) < √(1 + Real.sin w.re ^ 2) := Real.sqrt_pos.2 (by positivity)
    apply Complex.ext
    · rw [add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero, re_ofReal_mul,
        exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arctan]
      field_simp
    · rw [add_im, one_im, im_ofReal_mul, I_im, mul_one, zero_add, im_ofReal_mul,
        exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arctan]
      field_simp
  · have h1 : HasDerivAt (fun θ : ℝ => w.re + θ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    simpa [Pi.add_def] using h1.ofReal_comp.add ((h1.cos.const_add π).ofReal_comp.mul_const I)
  · rw [AngleTorus.proj_ofReal_add, ← Circle.exp_add]
    show swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
    rfl

end Directions

/-- The meridian and the longitude cross once. -/
theorem eq_xCorner {p : SymmetricProductSpace AngleTorus 1}
    (hp : p ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle)) : p = xCorner := by
  obtain ⟨a, ha⟩ := (mem_torus_iff _ _).1 hp.1
  obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 hp.2
  rw [← single_coord p, xCorner, ← ha]
  obtain rfl : a = Circle.exp π := congrArg Prod.fst (ha.trans hb.symm)
  rfl

section Upper

variable {σ : TripleData upperBase} (hσ : σ.third = finger) {hd : 0 < upperBase.genus + 1 - 1}
  (Δ : MultiAnalyticData (AnalyticBridge.tripleOf hd σ.third_isSmoothEmbedding σ.third_disjoint
    σ.transverse_lower σ.transverse_upper σ.no_triple_point σ.isTripleDiagram.third.2.2.2
    σ.third_component))
  {Jab Jbc Jac : upperBase.StructurePath}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} (hfam : IsTriangleFamily (range ∘ upperBase.lower) (range ∘ upperBase.upper)
    (range ∘ σ.third) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T fun _ =>
      complexStructure upperBase.SymProduct)
  {𝒥ab 𝒥bc 𝒥ac : Set upperBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ upperBase.lower))
    (torus (range ∘ upperBase.upper))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) upperBase.SymProduct)}
  {G : Set upperBase.Generator} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (hK : (fun _ => complexStructure upperBase.SymProduct) ∈ 𝒦)

include hσ hab hbc hac hfam hK in
/-- **The triangle of the finger of the longitude has a sign.** -/
theorem exists_hasTriangleSign_finger
    {x : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ upperBase.upper))}
    {y : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third))}
    {v : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third))}
    {ψ : TriangleClass (torus (range ∘ upperBase.lower)) (torus (range ∘ upperBase.upper))
      (torus (range ∘ σ.third)) (x : upperBase.SymProduct) y v}
    {u : C(closedBall (0 : ℂ) 1, upperBase.SymProduct)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ)
      (fun _ => complexStructure upperBase.SymProduct) ψ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o.HasTriangleSign (fun _ => complexStructure upperBase.SymProduct) ψ u ε ∧
        o.triangleSign (fun _ => complexStructure upperBase.SymProduct) ψ u = ε := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨v, hv⟩ := v
  obtain ⟨hw, -, hs, he⟩ := id hu
  have hw' : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) x y v u := hσ ▸ hw
  obtain rfl := eq_xCorner hx
  obtain rfl : v = vCorner := eq_vCorner (hσ ▸ hv)
  obtain rfl := eq_thetaCorner_of_holomorphic hw' ⟨hs, he⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, sr, su, sl⟩ := exists_planeRegion
  have huW := eq_of_holomorphic hR v0 v1 v2 hw' ⟨hs, he⟩
  set p := AngleTorus.proj boxCentre
  set χ := AngleTorus.chart p
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hsrc : ∀ t : ℝ, AngleTorus.proj (Ψ (exp (t * I))) ∈ χ.source := fun t => by
    rw [← sub_add_cancel (Ψ (exp (t * I))) boxCentre, ← chart_symm_boxCentre]
    exact χ.map_target (sub_boxCentre_mem_target (hR.inv_mapsTo (hcirc t)))
  have hFc : Continuous fun t : ℝ => Ψ (exp (t * I)) :=
    hR.inv_continuousOn.comp_continuous (by fun_prop) hcirc
  have hA : ∀ t ∈ Icc (-(π / 2)) (π / 2), (Ψ (exp (t * I))).im = π := fun t ht =>
    sr _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hC : ∀ t ∈ Icc (π / 2) π, (Ψ (exp (t * I))).re = π + Real.cos (Ψ (exp (t * I))).im :=
    fun t ht => su _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
      rw [exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
  have hB : ∀ t ∈ Icc π (3 * π / 2), (Ψ (exp (t * I))).re = π := fun t ht =>
    sl _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])) (by
      rw [exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos]))
  refine exists_hasTriangleSign_of_immersed Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide)
    (by decide) hab hbc hac hfam o hK hu
    (h := fun _ w => AngleTorus.proj (w + boxCentre)) (O := fun _ => χ.target)
    (χ := fun _ _ => χ) (w := fun _ z => Ψ z - boxCentre)
    (fun _ => ⟨χ.open_target, fun _ _ => IsManifold.subset_maximalAtlas (mem_range_self p),
      fun _ hz => hz, fun _ _ w _ => chart_symm_boxCentre w⟩)
    (fun _ => hR.inv_continuousOn.sub continuousOn_const)
    (fun _ z hz => sub_boxCentre_mem_target (hR.inv_mapsTo hz))
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun z => by simp only [sub_add_cancel]; exact huW z)
    (σa := fun t _ => Circle.exp (Ψ (exp (t * I))).re)
    (σb := fun t _ => Circle.exp (Ψ (exp (t * I))).im)
    (σc := fun t _ => Circle.exp (Ψ (exp (t * I))).im) (La := fun _ _ => 0)
    (Lb := fun _ _ => π / 2) (Lc := fun t _ => π / 2 + Real.arctan (Real.sin (Ψ (exp (t * I))).im))
    (fun t ht k => ?_) (fun t ht k => ?_) (fun t ht k => ?_) (fun _ => continuousOn_const)
    (fun _ => (continuous_const.add (Real.continuous_arctan.comp (Real.continuous_sin.comp
      (continuous_im.comp hFc)))).continuousOn)
    (fun _ => continuousOn_const) (fun t ht k => ?_) (fun t ht k => ?_) (fun t ht k => ?_)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) (fun _ => by simp)
  all_goals obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
  · simp only [sub_add_cancel]
    exact (proj_right (hA t ht)).symm
  · simp only [sub_add_cancel]
    exact (congrFun (congrFun hσ (0 : Fin 1)) _).trans (proj_upper (hC t ht)).symm
  · simp only [sub_add_cancel]
    exact (proj_lower (hB t ht)).symm
  · exact turn_lowerCircle (hsrc t) (hA t ht)
  · exact (congrArg (fun c => turn (chartVelocity χ c _)) (congrFun hσ (0 : Fin 1))).trans
      (turn_finger (hsrc t) (hC t ht))
  · exact turn_upperCircle (hsrc t) (hB t ht)
  · simp only [Int.cast_zero, zero_mul, add_zero, sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [exp_pi_mul_I, v2, Int.cast_zero, zero_mul, add_zero, Real.sin_pi_div_two,
      Real.arctan_one, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [exp_pi_div_two_mul_I', v1, Int.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi,
      Real.arctan_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]

end Upper

section Lower

open HeegaardFloer.Conjugation

/-- The inverse chart about a point of the plane is the projection moved by it. -/
theorem chart_symm_proj {c : ℂ} (h1 : c.re ∈ Ioc (-π) π) (h2 : c.im ∈ Ioc (-π) π) (w : ℂ) :
    (AngleTorus.chart (AngleTorus.proj c)).symm w = AngleTorus.proj (w + c) := by
  rw [AngleTorus.chart_symm_eq_proj]
  congr 1
  simp only [AngleTorus.proj, AngleTorus.mk, Circle.arg_exp h1.1 h1.2, Circle.arg_exp h2.1 h2.2]
  exact congrArg (w + ·) (re_add_im c)

/-- A holomorphic triangle of the finger of the meridian, the meridian and the longitude is the
exchanged one of the longitude and its finger. -/
theorem exists_eq_exchanged {x y v : SymmetricProductSpace AngleTorus 1}
    (hy : y ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle))
    (hv : v ∈ torus (range ∘ finger') ∩ torus (range ∘ upperCircle))
    {ψ : TriangleClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
      (torus (range ∘ upperCircle)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ) :
    x = lowerThetaCorner ∧ ∀ {Φ Ψ : ℂ → ℂ},
      FloerAnalysis.IsTriangleRegion curvedTriangle meridianLine leftSides Φ Ψ →
      Ψ (-I) = ⟨π, π⟩ → Ψ I = ⟨π - 1, π⟩ → Ψ (-1) = ⟨π, π / 2⟩ →
        ∀ z, u z = single (AngleTorus.proj (I * (starRingEnd ℂ) (Ψ (triangleFlip z)))) := by
  have H := isConjugateTriangleCurves_swap.symm
  obtain ⟨hA, hB, hC⟩ := H.image_torus_eq
  have hsq : ∀ (z : SymmetricProductSpace AngleTorus 1) (e : Fin 1 → ℂ),
      complexStructure (SymmetricProductSpace AngleTorus 1) z
        (complexStructure (SymmetricProductSpace AngleTorus 1) z e) = -e := fun _ e => by
    refine Eq.trans (b := I • I • e) rfl ?_
    rw [smul_smul, I_mul_I, neg_smul, one_smul]
  have hu₀ := conjTriangle_mem_triangleModuli H.anti hA hB hC rfl rfl rfl
    (K := fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (fun _ _ q e => hsq q e)
    hu
  rw [show conjTriangleFamily H.anti (fun _ => complexStructure
      (SymmetricProductSpace AngleTorus 1)) = fun _ => complexStructure
      (SymmetricProductSpace AngleTorus 1) from
    funext fun _ => conjField_complexStructure H.anti] at hu₀
  obtain ⟨hw, -, hs, he⟩ := hu₀
  rw [eq_xCorner ⟨hA.le (mem_image_of_mem _ hy.2), hB.le (mem_image_of_mem _ hy.1)⟩,
    eq_vCorner ⟨hA.le (mem_image_of_mem _ hv.2), hC.le (mem_image_of_mem _ hv.1)⟩] at hw
  have hθ := eq_thetaCorner_of_holomorphic hw ⟨hs, he⟩
  rw [hθ] at hw
  have hsymm := (symHomeomorph swap.toHomeomorph 1).apply_symm_apply
  refine ⟨(hsymm x).symm.trans ((congrArg _ hθ).trans (symHomeomorph_single _)),
    fun hR v0 v1 v2 z => ?_⟩
  have hz := mem_closedBall_zero_iff.1 z.2
  have hz' : triangleFlip z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (by simpa using hz))
  have h := (conjTriangle_apply (symMap swap.toHomeomorph.symm 1) u ⟨_, hz'⟩ z
    (triangleFlip_triangleFlip hz).symm).symm.trans
      (eq_of_holomorphic hR v0 v1 v2 hw ⟨hs, he⟩ ⟨_, hz'⟩)
  refine (hsymm (u z)).symm.trans ((congrArg _ h).trans ((symHomeomorph_single _).trans ?_))
  refine congrArg single (Prod.ext ?_ ?_)
  · show Circle.exp _ = Circle.exp _
    simp
  · show Circle.exp _ = Circle.exp _
    simp

variable {σ : TripleData lowerBase} (hσ : σ.third = finger') {hd : 0 < lowerBase.genus + 1 - 1}
  (Δ : MultiAnalyticData (AnalyticBridge.tripleOf hd σ.third_isSmoothEmbedding σ.third_disjoint
    σ.transverse_lower σ.transverse_upper σ.no_triple_point σ.isTripleDiagram.third.2.2.2
    σ.third_component))
  {Jab Jbc Jac : lowerBase.StructurePath}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} (hfam : IsTriangleFamily (range ∘ σ.third) (range ∘ lowerBase.lower)
    (range ∘ lowerBase.upper) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T fun _ =>
      complexStructure lowerBase.SymProduct)
  {𝒥ab 𝒥bc 𝒥ac : Set lowerBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ lowerBase.lower))
    (torus (range ∘ lowerBase.upper))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct)}
  {G : Set ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (hK : (fun _ => complexStructure lowerBase.SymProduct) ∈ 𝒦)

include hσ hab hbc hac hfam hK in
/-- **The triangle of the finger of the meridian has a sign.** -/
theorem exists_hasTriangleSign_finger'
    {x : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower))}
    {y : ↥(torus (range ∘ lowerBase.lower) ∩ torus (range ∘ lowerBase.upper))}
    {v : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper))}
    {ψ : TriangleClass (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))
      (torus (range ∘ lowerBase.upper)) (x : lowerBase.SymProduct) y v}
    {u : C(closedBall (0 : ℂ) 1, lowerBase.SymProduct)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ)
      (fun _ => complexStructure lowerBase.SymProduct) ψ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o.HasTriangleSign (fun _ => complexStructure lowerBase.SymProduct) ψ u ε ∧
        o.triangleSign (fun _ => complexStructure lowerBase.SymProduct) ψ u = ε := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨v, hv⟩ := v
  have hu' : ∃ ψ' : TriangleClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
      (torus (range ∘ upperCircle)) x y v, u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ' := by
    obtain ⟨hw, -, hs, he⟩ := id hu
    exact ⟨Quot.mk _ ⟨u, hσ ▸ hw⟩, hσ ▸ hw, rfl, hs, he⟩
  obtain ⟨ψ', hψ'⟩ := hu'
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, sr, su, sl⟩ := exists_planeRegion
  have huW := (exists_eq_exchanged hy (hσ ▸ hv) hψ').2 hR v0 v1 v2
  set W : ℂ → ℂ := fun z => I * (starRingEnd ℂ) (Ψ (triangleFlip z)) with hW
  have hWre : ∀ z, (W z).re = (Ψ (triangleFlip z)).im := fun z => by simp [hW]
  have hWim : ∀ z, (W z).im = (Ψ (triangleFlip z)).re := fun z => by simp [hW]
  set c : ℂ := ⟨2, 3⟩
  set p := AngleTorus.proj c
  set χ := AngleTorus.chart p
  have hflip : MapsTo triangleFlip (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (by simpa using hz))
  have hWc : ContinuousOn W (closedBall 0 1) := by
    refine continuousOn_const.mul (continuous_conj.comp_continuousOn (hR.inv_continuousOn.comp
      (continuousOn_vertexShiftFun.comp continuous_conj.continuousOn fun z hz => ?_) hflip))
    simpa using hz
  have hWt : ∀ z ∈ closedBall (0 : ℂ) 1, W z - c ∈ χ.target := fun z hz => by
    have h := sub_boxCentre_mem_target (hR.inv_mapsTo (hflip hz))
    refine ⟨?_, ?_⟩
    · have := h.2
      simp [boxCentre, c, hWre] at this ⊢
      exact this
    · have := h.1
      simp [boxCentre, c, hWim] at this ⊢
      exact this
  have hχ : ∀ w, χ.symm w = AngleTorus.proj (w + c) := chart_symm_proj
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hsrc : ∀ t : ℝ, AngleTorus.proj (W (exp (t * I))) ∈ χ.source := fun t => by
    rw [← sub_add_cancel (W (exp (t * I))) c, ← hχ]
    exact χ.map_target (hWt _ (hcirc t))
  have hFc : Continuous fun t : ℝ => W (exp (t * I)) :=
    hWc.comp_continuous (by fun_prop) hcirc
  have hn : ∀ z : ℂ, ‖z‖ = 1 → ‖triangleFlip z‖ = 1 := fun z hz =>
    (vertexShiftFun_circle (by simpa using hz)).1
  have hA : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      (W (exp (t * I))).im = π + Real.cos (W (exp (t * I))).re :=
    fun t ht => by
      have h := (vertexShiftFun_arcs (z := (starRingEnd ℂ) (exp (t * I))) (by simp)).1 (by
        rw [conj_re, exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
      rw [hWim, hWre]
      exact su _ (hn _ (norm_exp_ofReal_mul_I t)) h.1 h.2
  have hC : ∀ t ∈ Icc (π / 2) π, (W (exp (t * I))).re = π := fun t ht => by
    have h := (vertexShiftFun_arcs (z := (starRingEnd ℂ) (exp (t * I))) (by simp)).2.1 (by
      rw [conj_re, exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
      rw [conj_im, exp_ofReal_mul_I_im, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
    rw [hWre]
    exact sr _ (hn _ (norm_exp_ofReal_mul_I t)) h
  have hB : ∀ t ∈ Icc π (3 * π / 2), (W (exp (t * I))).im = π := fun t ht => by
    have h := (vertexShiftFun_arcs (z := (starRingEnd ℂ) (exp (t * I))) (by simp)).2.2 (by
      rw [conj_re, exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])) (by
      rw [conj_im, exp_ofReal_mul_I_im, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos]))
    rw [hWim]
    exact sl _ (hn _ (norm_exp_ofReal_mul_I t)) h.1 h.2
  obtain ⟨f0, -, f2⟩ := vertexShiftFun_vertices
  refine exists_hasTriangleSign_of_immersed Δ (i := 2) (j := 0) (l := 1) (by decide) (by decide)
    (by decide) hab hbc hac hfam o hK hu
    (h := fun _ w => AngleTorus.proj (w + c)) (O := fun _ => χ.target)
    (χ := fun _ _ => χ) (w := fun _ z => W z - c)
    (fun _ => ⟨χ.open_target, fun _ _ => IsManifold.subset_maximalAtlas (mem_range_self p),
      fun _ hz => hz, fun _ _ w _ => hχ w⟩)
    (fun _ => hWc.sub continuousOn_const) (fun _ => hWt)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (fun z => by simp only [sub_add_cancel]; exact huW z)
    (σa := fun t _ => Circle.exp (W (exp (t * I))).re)
    (σb := fun t _ => Circle.exp (W (exp (t * I))).re)
    (σc := fun t _ => Circle.exp (W (exp (t * I))).im)
    (La := fun t _ => -Real.arctan (Real.sin (W (exp (t * I))).re))
    (Lb := fun _ _ => 0) (Lc := fun _ _ => π / 2)
    (fun t ht k => ?_) (fun t ht k => ?_) (fun t ht k => ?_)
    (fun _ => (Real.continuous_arctan.comp (Real.continuous_sin.comp
      (continuous_re.comp hFc))).neg.continuousOn) (fun _ => continuousOn_const)
    (fun _ => continuousOn_const) (fun t ht k => ?_) (fun t ht k => ?_) (fun t ht k => ?_)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) (fun _ => by simp)
  all_goals obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
  · simp only [sub_add_cancel]
    exact (congrFun (congrFun hσ (0 : Fin 1)) _).trans (proj_finger' (hA t ht)).symm
  · simp only [sub_add_cancel]
    exact (proj_lower (hC t ht)).symm
  · simp only [sub_add_cancel]
    exact (proj_right (hB t ht)).symm
  · exact (congrArg (fun c => turn (chartVelocity χ c _)) (congrFun hσ (0 : Fin 1))).trans
      (turn_finger' (hsrc t) (hA t ht))
  · exact turn_upperCircle (hsrc t) (hC t ht)
  · exact turn_lowerCircle (hsrc t) (hB t ht)
  · rw [show (W (exp (((-(π / 2) : ℝ) : ℂ) * I))).re = π / 2 by
      rw [hWre, ModelDisk.exp_neg_pi_div_two_mul_I, triangleFlip, map_neg, conj_I, neg_neg, f0, v2]]
    simp only [Int.cast_zero, zero_mul, add_zero, Real.sin_pi_div_two, Real.arctan_one, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · simp only [Int.cast_zero, zero_mul, add_zero, sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · rw [show (W (exp (((π / 2 : ℝ) : ℂ) * I))).re = π by
      rw [hWre, exp_pi_div_two_mul_I', triangleFlip, conj_I, f2, v1]]
    simp only [Int.cast_zero, zero_mul, add_zero, Real.sin_pi, Real.arctan_zero, neg_zero,
      sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]

end Lower

end StatementNotions

end
