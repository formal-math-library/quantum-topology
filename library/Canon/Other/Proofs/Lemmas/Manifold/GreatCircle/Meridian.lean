import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.Oriented

/-!
# A great circle of the three-sphere and its meridians

The circle over the vertical axis, closed through infinity and framed sideways, is a ribbon graph
in the sphere. The angle round it maps the complement to the circle and takes every meridian to
one anticlockwise turn, so the homology class of a meridian is not zero.

## Main results

* `Canon.GreatCircle.isMeridianLoop_meridian`: the horizontal unit circle is a meridian.
* `Canon.GreatCircle.circleClass_turn`: every degree is the value of a class on one turn.
* `Canon.GreatCircle.class_angle_meridian`: every meridian winds once round the great circle.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.GreatCircle

/-- The three-sphere with its standard orientation. -/
abbrev sphereManifold : ClosedOrientedManifold 3 where
  carrier := SphereThree
  orientation := ManifoldOrientation.sphere 3

/-- The great circle through infinity and its pushes sideways. -/
def stripAmbient (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[sin p.2, 0, cos p.2 * sin (2 * π * p.1), -(cos p.2 * cos (2 * π * p.1))]

lemma contDiff_stripAmbient : ContDiff ℝ ∞ stripAmbient := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [stripAmbient] <;> fun_prop

/-- The strip in the sphere along the great circle. -/
def strip (p : ℝ × ℝ) : SphereThree :=
  SphereThree.mk' (stripAmbient p) (by
    simp [stripAmbient]
    nlinarith [sin_sq_add_cos_sq p.2, sin_sq_add_cos_sq (2 * π * p.1)])

lemma contMDiff_strip : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ strip := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact contDiff_stripAmbient.contMDiff.codRestrict_sphere fun p => (strip p).2

/-- The great circle. -/
def point (t : ℝ) : SphereThree := strip (t, 0)

/-- The great circle framed sideways. -/
def band (t : ℝ) : TangentBundle (𝓡 3) SphereThree :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩

lemma band_proj (t : ℝ) : (band t).proj = point t := rfl

lemma contMDiff_band : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ band := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun t : ℝ => (⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ fun t : ℝ => ((t, (0 : ℝ)), ((0, 1) : ℝ × ℝ)))
  exact (contMDiff_strip.contMDiff_tangentMap (m := ∞) (by simp)).comp h1

lemma point_eq_iff (s t : ℝ) : point s = point t ↔ ∃ k : ℤ, t = s + k := by
  refine ⟨fun h => ?_, ?_⟩
  · have e2 := congrArg (fun q : SphereThree => q.1 2) h
    have e3 := congrArg (fun q : SphereThree => q.1 3) h
    simp [point, strip, stripAmbient, SphereThree.mk'] at e2 e3
    have := Real.Angle.cos_sin_inj e3 e2
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
    obtain ⟨k, hk⟩ := this
    refine ⟨-k, ?_⟩
    push_cast
    nlinarith [Real.pi_pos]
  · rintro ⟨k, rfl⟩
    refine Subtype.ext ?_
    ext i
    fin_cases i <;>
      simp [point, strip, stripAmbient, SphereThree.mk', mul_add,
        show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring]

lemma periodic_band : Function.Periodic band 1 := fun t => by
  let T : ℝ × ℝ → ℝ × ℝ := fun p => p + (1, 0)
  have hT : strip ∘ T = strip := funext fun p => Subtype.ext (by
    ext i
    fin_cases i <;> simp [T, strip, stripAmbient, SphereThree.mk', mul_add])
  have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T :=
    (show ContDiff ℝ ∞ T by fun_prop).contMDiff.mdifferentiable (by simp)
  have key := congrFun (tangentMap_comp (contMDiff_strip.mdifferentiable (by simp)) hd)
    (⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
  rw [hT] at key
  refine Eq.trans ?_ key.symm
  show band (t + 1) = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip (tangentMap _ _ T _)
  have hTv : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T
      (⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      (⟨(t + 1, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
    have h : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t, 0) :=
      (hasFDerivAt_id _).add_const _
    refine Bundle.TotalSpace.ext (by simp [T, tangentMap]) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (t, 0) ((0, 1) : ℝ × ℝ) = _
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  rw [hTv]
  rfl

lemma differential_coe_strip (p v : ℝ × ℝ) :
    differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) (strip p)
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip p v) = fderiv ℝ stripAmbient p v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hcomp := mfderiv_comp p
    ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).mdifferentiableAt
      (x := strip p) (by simp))
    ((contMDiff_strip p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {a₀ a₁ a₂ a₃ t : ℝ} (h₀ : HasDerivAt f₀ a₀ t)
    (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) (h₃ : HasDerivAt f₃ a₃ t) :
    HasDerivAt (fun t => (!₂[f₀ t, f₁ t, f₂ t, f₃ t] : EuclideanSpace ℝ (Fin 4)))
      !₂[a₀, a₁, a₂, a₃] t := by
  have : HasDerivAt (fun t => ![f₀ t, f₁ t, f₂ t, f₃ t]) ![a₀, a₁, a₂, a₃] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    this

lemma fderiv_stripAmbient (t : ℝ) :
    fderiv ℝ stripAmbient (t, 0) (1, 0) =
        !₂[0, 0, 2 * π * cos (2 * π * t), 2 * π * sin (2 * π * t)] ∧
      fderiv ℝ stripAmbient (t, 0) (0, 1) = !₂[1, 0, 0, 0] := by
  have hd := contDiff_stripAmbient.differentiable (by simp) (t, (0 : ℝ))
  constructor
  · have h := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
      (hasDerivAt_const t (0 : ℝ)))
    refine h.unique ?_
    have ha := (hasDerivAt_id' t).const_mul (2 * π)
    refine (hasDerivAt_vec4 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ)) ha.sin
      ha.cos.fun_neg).congr_deriv (by ext i; fin_cases i <;> simp <;> ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)
    ext i
    fin_cases i <;> simp [stripAmbient]
  · have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
    refine h.unique ?_
    refine (hasDerivAt_vec4 (hasDerivAt_sin (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      ((hasDerivAt_cos (0 : ℝ)).mul_const (sin (2 * π * t)))
      ((hasDerivAt_cos (0 : ℝ)).mul_const (cos (2 * π * t))).fun_neg).congr_deriv
      (by ext i; fin_cases i <;> simp) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)
    ext i
    fin_cases i <;> simp [stripAmbient]

lemma isFramedLinkBand_band : IsFramedLinkBand (n := 1) fun _ => band where
  smooth _ := contMDiff_band
  periodic _ := periodic_band
  injective i j s t h := ⟨Subsingleton.elim i j, (point_eq_iff s t).1 h⟩
  independent _ t := by
    have hv : (curveVelocity (𝓡 3) point t : EuclideanSpace ℝ (Fin 3)) =
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip (t, 0) (1, 0) := by
      have hi : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) t
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t))
      have h := (((contMDiff_strip (t, (0 : ℝ))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hi).mfderiv
      exact DFunLike.congr_fun h (1 : ℝ)
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) point t, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip (t, 0) (0, 1)]
    rw [hv, LinearIndependent.pair_iff]
    intro a b h
    have := congrArg
      (differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4))
        (strip (t, 0))) h
    rw [map_add, map_smul, map_smul, map_zero, differential_coe_strip, differential_coe_strip,
      (fderiv_stripAmbient t).1, (fderiv_stripAmbient t).2] at this
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) this
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) this
    have e3 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) this
    simp [Real.pi_ne_zero] at e0 e2 e3
    refine ⟨?_, e0⟩
    rcases e2 with ha | hc
    · exact ha
    · rcases e3 with ha | hs
      · exact ha
      · have := sin_sq_add_cos_sq (2 * π * t)
        simp [hc, hs] at this

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (Coupon) in
/-- The great circle with a colour. -/
def graph (U : κ) : EmbeddedRibbonGraph κ Coupon (𝓡 3) SphereThree where
  numLoops := 1
  numEdges := 0
  numCoupons := 0
  numEnds := 0
  loop _ := band
  edge := Fin.elim0
  coupon := Fin.elim0
  loopColour _ := U
  edgeColour := Fin.elim0
  label := Fin.elim0
  endpoint := Equiv.equivOfIsEmpty _ _
  isFramedLinkBand := isFramedLinkBand_band
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge p := p.1.elim0
  injOn_coupon p := p.1.elim0
  loop_ne_edge _ j := j.elim0
  loop_notMem_coupon _ _ c := c.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

/-- The graph covers the great circle: the points with vanishing first two coordinates. -/
lemma mem_image_iff (U : κ) (q : SphereThree) :
    q ∈ (graph Coupon U).image ↔ q.1 0 = 0 ∧ q.1 1 = 0 := by
  constructor
  · rintro (h | h)
    · simp only [mem_iUnion] at h
      obtain ⟨e | e, t, -, rfl⟩ := h
      · show (point t).1 0 = 0 ∧ (point t).1 1 = 0
        simp [point, strip, stripAmbient, SphereThree.mk']
      · exact e.elim0
    · simp only [mem_iUnion] at h
      obtain ⟨c, -⟩ := h
      exact c.elim0
  · rintro ⟨h0, h1⟩
    refine Or.inl (mem_iUnion.2 ⟨.inl (0 : Fin 1),
      Complex.arg (⟨-(q.1 3), q.1 2⟩ : ℂ) / (2 * π), mem_univ _, ?_⟩)
    show point _ = q
    have hs := SphereThree.sq_sum_eq_one q
    rw [h0, h1] at hs
    have hn : ‖(⟨-(q.1 3), q.1 2⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one]
      simp [Complex.normSq_apply]
      linarith
    have hne : (⟨-(q.1 3), q.1 2⟩ : ℂ) ≠ 0 := fun e => by simp [e] at hn
    refine Subtype.ext ?_
    ext i
    simp only [point, strip, SphereThree.mk', stripAmbient]
    rw [show 2 * π * (Complex.arg (⟨-(q.1 3), q.1 2⟩ : ℂ) / (2 * π)) =
        Complex.arg (⟨-(q.1 3), q.1 2⟩ : ℂ) by field_simp]
    fin_cases i <;> simp [h0, h1, Complex.cos_arg hne, Complex.sin_arg, hn]

/-- The first two coordinates of a point of the sphere, as a complex number. -/
def planePart (q : SphereThree) : ℂ := ⟨q.1 0, q.1 1⟩

lemma continuous_planePart : Continuous planePart :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun q : SphereThree => (q.1 0, q.1 1) by fun_prop)

lemma planePart_ne_zero {U : κ} (q : ↥(graph Coupon U).imageᶜ) :
    planePart q.1 ≠ 0 := fun h =>
  q.2 ((mem_image_iff U _).2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩)

/-- The angle round the great circle. -/
def angle (U : κ) : C(↥(graph Coupon U).imageᶜ, Circle) :=
  ⟨fun q => ⟨planePart q.1 / (‖planePart q.1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [planePart_ne_zero q])⟩,
    Continuous.subtype_mk ((continuous_planePart.comp continuous_subtype_val).div₀
      (Complex.continuous_ofReal.comp (continuous_norm.comp
        (continuous_planePart.comp continuous_subtype_val)))
      fun q => by simp [planePart_ne_zero q]) _⟩

/-- The winding number of the first homology of the circle. -/
def winding : singularHomology 1 Circle →+ ℤ :=
  have hp : PathConnectedSpace Circle :=
    Function.Surjective.pathConnectedSpace
      (fun z => ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩) Circle.exp.continuous
  have hb : Function.Bijective (hurewiczHom (1 : Circle)) := by
    rw [hurewiczHom_eq_toHomology]
    exact (Hurewicz.hurewiczIso (1 : Circle)).toLinearEquiv.bijective
  let Φ := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩
  let n : AddSubgroup.zmultiples (2 * π) →+ ℤ :=
    (AddEquiv.ofBijective
      ((zmultiplesHom (AddSubgroup.zmultiples (2 * π))) ⟨2 * π, AddSubgroup.mem_zmultiples _⟩)
      ⟨fun a b h => by
        have := congrArg Subtype.val h
        simpa [Real.pi_ne_zero] using this,
      fun ⟨x, m, hm⟩ => ⟨m, Subtype.ext (by simpa using hm)⟩⟩).symm.toAddMonoidHom
  (n.comp (MonoidHom.toAdditiveLeft
    (MulOpposite.opMulEquiv.symm.toMonoidHom.comp (Abelianization.lift Φ)))).comp
    (AddEquiv.ofBijective _ hb).symm.toAddMonoidHom

lemma winding_turn : winding (loopHomologyClass (ContinuousMap.id Circle)) = 1 := by
  have e : loopHomologyClass (ContinuousMap.id Circle) =
      hurewiczHom (1 : Circle) (abelianizedClass (FundamentalGroup.fromPath ⟦circlePath⟧)) :=
    congrArg (fun g => hurewiczHom (1 : Circle) (abelianizedClass g))
      (congrArg (Quotient.mk _) (Path.ext rfl))
  rw [e]
  simp only [winding, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [show ∀ (f : AbelianizedFundamentalGroup Circle 1 ≃+ singularHomology 1 Circle) a,
    (∀ b, f b = hurewiczHom (1 : Circle) b) → f.symm (hurewiczHom (1 : Circle) a) = a from
      fun f a h => by rw [← h, f.symm_apply_apply]]
  on_goal 2 => exact fun b => rfl
  rw [AddEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  let e : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, Circle.exp_zero⟩
  have hu := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul (e := e)
    (γ := FundamentalGroup.fromPath ⟦circlePath⟧)
  show (((Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e)
      (FundamentalGroup.fromPath ⟦circlePath⟧)).unop.toAdd : ℝ) =
    ((zmultiplesHom (AddSubgroup.zmultiples (2 * π))
      ⟨2 * π, AddSubgroup.mem_zmultiples _⟩ (1 : ℤ)) : ℝ)
  rw [zmultiplesHom_apply, one_zsmul]
  exact (add_zero _).symm.trans (hu.trans monodromy_circlePath)

/-- The homomorphism on the homology of the circle that sends one turn to `g`. -/
def circleClass (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    singularHomology 1 Circle →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (zmultiplesHom _ g).comp winding

lemma circleClass_turn (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    circleClass g (loopHomologyClass (ContinuousMap.id Circle)) = g := by
  simp [circleClass, winding_turn]

/-- The horizontal unit circle, in the complement of the great circle. -/
def meridian (U : κ) : C(Circle, ↥(graph Coupon U).imageᶜ) :=
  ⟨fun w => ⟨toSphereThree !₂[(w : ℂ).re, (w : ℂ).im, 0], fun h => by
      obtain ⟨h0, h1⟩ := (mem_image_iff U _).1 h
      have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (w : ℂ)
        rw [Circle.norm_coe, Complex.normSq_apply] at this
        linarith
      simp [toSphereThree, SphereThree.mk', sqLength] at h0 h1
      have h0' : (w : ℂ).re = 0 := h0.resolve_right (by linarith)
      have h1' : (w : ℂ).im = 0 := h1.resolve_right (by linarith)
      simp [h0', h1'] at hw⟩,
    Continuous.subtype_mk (continuous_toSphereThree.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))) _⟩

/-- The horizontal unit circle is a meridian of the great circle, run upwards over the axis. -/
theorem isMeridianLoop_meridian (U : κ) :
    IsMeridianLoop (ManifoldOrientation.sphere 3) (graph Coupon U).image point univ
      (meridian (Coupon := Coupon) U) := by
  refine ⟨toSphereThree, CircleSurgery.isLocalDiffeomorphAt_toSphereThree, toSphereThree_injective,
    preservesOrientationAt_toSphereThree, fun x => ?_,
    ⟨fun z => arctan z / π, fun a b h => by
      show arctan a / π < arctan b / π
      gcongr, by fun_prop, fun z => ⟨mem_univ _, ?_⟩⟩, fun w => rfl⟩
  · rw [mem_image_iff]
    have := (sqLength_add_one_pos x).ne'
    simp [toSphereThree, SphereThree.mk', this]
  · have hz : (0 : ℝ) < 1 + z ^ 2 := by positivity
    refine Subtype.ext ?_
    simp only [toSphereThree, point, strip, SphereThree.mk', stripAmbient]
    rw [show 2 * π * (arctan z / π) = 2 * arctan z by field_simp, sin_two_mul, cos_two_mul',
      sin_arctan, cos_arctan]
    ext i
    fin_cases i <;> simp [sqLength]
    · field_simp
      rw [Real.sq_sqrt hz.le]
      ring
    · field_simp
      rw [Real.sq_sqrt hz.le]
      ring

/-- A function with a derivative at zero, where it vanishes and near which it has the sign of the
variable, has non-negative derivative there. -/
lemma nonneg_of_hasDerivAt {h : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt h a 0) (h0 : h 0 = 0)
    (hs : ∀ᶠ z in nhds 0, 0 ≤ z * h z) : 0 ≤ a := by
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  refine ge_of_tendsto ht ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with z hz hz0
  rw [slope_def_field, h0, sub_zero, sub_zero, div_eq_mul_inv]
  have : z * h z * (z⁻¹ * z⁻¹) = h z * z⁻¹ := by
    field_simp [show z ≠ 0 from hz0]
  rw [← this]
  exact mul_nonneg hz (mul_self_nonneg _)

/-- The third and fourth coordinates turned back by the angle of the point `b`: the sine of the
angle from `b`. -/
def angleSine (b q : SphereThree) : ℝ := q.1 3 * b.1 2 - q.1 2 * b.1 3

lemma angleSine_point (a x : ℝ) : angleSine (point a) (point x) = sin (2 * π * (x - a)) := by
  simp [angleSine, point, strip, stripAmbient, SphereThree.mk', mul_sub, sin_sub]
  ring

/-- An injective parametrisation of the axis by heights does not stay at infinity. -/
lemma exists_ne_northPole {s : ℝ → ℝ} (hs : StrictMono s) (hc : Continuous s) :
    ∃ z, point (s z) ≠ SphereThree.northPole := by
  by_contra! h
  have key : ∀ z, ∃ k : ℤ, s z = s 0 + k := fun z =>
    (point_eq_iff (s 0) (s z)).1 ((h 0).trans (h z).symm)
  choose k hk using key
  have hk' : Continuous k := Int.isClosedEmbedding_coe_real.continuous_iff.2 (by
    have e : (fun z => (k z : ℝ)) = fun z => s z - s 0 := funext fun z => by rw [hk z]; ring
    show Continuous fun z => (k z : ℝ)
    rw [e]; fun_prop)
  have := PreconnectedSpace.constant (α := ℝ) inferInstance hk' (x := 0) (y := 1)
  have h01 := hs (zero_lt_one' ℝ)
  rw [hk 1, ← this] at h01
  linarith [hk 0]

/-- Every meridian winds once round the great circle. -/
theorem hasLogShift_meridian {U : κ} {γ : C(Circle, ↥(graph Coupon U).imageᶜ)}
    (h : IsMeridianLoop (ManifoldOrientation.sphere 3) (graph Coupon U).image point univ γ) :
    HasLogShift (fun t => planePart (γ (Circle.exp (2 * π * t))).1) 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hγ⟩ := h
  obtain ⟨z₀, hz₀⟩ := exists_ne_northPole hs hsc
  let c : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, z₀]
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x =>
    (hloc x).contMDiffAt.continuousAt
  have hne : φ c ≠ SphereThree.northPole := by
    show φ !₂[0, 0, z₀] ≠ _
    rw [(hsa z₀).2]
    exact hz₀
  -- the map read in space near the point `c`
  let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun x => (φ x).1
  have hq : DifferentiableAt ℝ q c :=
    (((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).contMDiffAt.comp c
      (hloc c).contMDiffAt).mdifferentiableAt (by simp)).differentiableAt
  have hqi : ∀ i, DifferentiableAt ℝ (fun x => q x i) c := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).differentiableAt.comp c hq
  have h3 : 1 - q c 3 ≠ 0 := sub_ne_zero.2 fun e =>
    hne ((SphereThree.eq_northPole_iff _).2 e.symm)
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ofSphereThree (φ x)
  have hψ : DifferentiableAt ℝ ψ c := by
    refine differentiableAt_euclidean.2 fun i => ?_
    have h13 : DifferentiableAt ℝ (fun x => 1 - q x 3) c :=
      (differentiableAt_const (1 : ℝ)).fun_sub (hqi 3)
    have hk : ∀ k : Fin 4, DifferentiableAt ℝ (fun x => q x k * (1 - q x 3)⁻¹) c := fun k =>
      (hqi k).fun_mul (h13.fun_inv h3)
    fin_cases i <;> simp [ψ, ofSphereThree, div_eq_mul_inv] <;>
      first | exact hk 0 | exact hk 1 | exact hk 2
  set A := fderiv ℝ ψ c with hAdef
  have hnear : φ =ᶠ[nhds c] toSphereThree ∘ ψ := by
    filter_upwards [hcont.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with x hx
    exact (toSphereThree_ofSphereThree hx).symm
  have hφc : toSphereThree (ψ c) = φ c := toSphereThree_ofSphereThree hne
  -- the orientation gives the sign of the determinant
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    refine (preservesOrientation_self_iff_det_pos _ _).1
      (PreservesOrientation.of_comp_left (o := euclideanOrientation 3)
        (show PreservesOrientation
          (differential (𝓡 3) (𝓡 3) toSphereThree (ψ c)).toLinearMap (euclideanOrientation 3) _
          from preservesOrientationAt_toSphereThree (ψ c)) ?_)
    rw [hφc]
    have hd : differential (𝓡 3) (𝓡 3) φ c =
        (differential (𝓡 3) (𝓡 3) toSphereThree (ψ c)).comp A := by
      show mfderiv (𝓡 3) (𝓡 3) φ c = _
      rw [hnear.mfderiv_eq, mfderiv_comp c
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
        hψ.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    have := hor c
    rw [hd] at this
    exact this
  -- the axis goes upwards along the great circle
  have hline : HasDerivAt (fun z : ℝ => ψ !₂[0, 0, z₀ + z]) (A !₂[0, 0, 1]) 0 := by
    have h1 : HasDerivAt (fun z : ℝ => c + z • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))).const_add c
    have e : ∀ z : ℝ, c + z • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, z₀ + z] :=
      fun z => by ext i; fin_cases i <;> simp [c]
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := ψ) (l' := A)
      (by simpa using hψ.hasFDerivAt) h1
    simpa only [Function.comp_def, e] using this
  have haxis : ∀ z, (φ !₂[0, 0, z₀ + z]).1 0 = 0 ∧ (φ !₂[0, 0, z₀ + z]).1 1 = 0 := fun z => by
    rw [(hsa _).2]
    simp [point, strip, stripAmbient, SphereThree.mk']
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun z : ℝ => ψ !₂[0, 0, z₀ + z] i) ((A !₂[0, 0, 1]) i) 0 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hA0 : (A !₂[0, 0, 1]) 0 = 0 := (hcomp 0).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [ψ, ofSphereThree, (haxis z).1]))
  have hA1 : (A !₂[0, 0, 1]) 1 = 0 := (hcomp 1).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [ψ, ofSphereThree, (haxis z).2]))
  set w := ψ c 2 with hw
  have hA2 : 0 ≤ (A !₂[0, 0, 1]) 2 := by
    have hb2 : (φ c).1 2 = 2 * w / (w ^ 2 + 1) ∧ (φ c).1 3 = (w ^ 2 - 1) / (w ^ 2 + 1) := by
      have h01 := haxis 0
      rw [add_zero] at h01
      rw [← hφc]
      simp [toSphereThree, SphereThree.mk', sqLength, w, ψ, ofSphereThree, c, h01.1, h01.2]
    let R : ℝ → ℝ := fun x =>
      (x ^ 2 - 1) / (x ^ 2 + 1) * (φ c).1 2 - 2 * x / (x ^ 2 + 1) * (φ c).1 3
    have hp : w ^ 2 + 1 ≠ 0 := by positivity
    have hR : HasDerivAt R (2 / (w ^ 2 + 1)) w := by
      have hx := ((hasDerivAt_id' w).fun_pow 2)
      refine (((hx.sub_const 1).fun_div (hx.add_const 1) hp).mul_const ((φ c).1 2)).fun_sub
        (((hasDerivAt_id' w).const_mul 2).fun_div (hx.add_const 1) hp |>.mul_const ((φ c).1 3))
        |>.congr_deriv ?_
      rw [hb2.1, hb2.2]
      field_simp
      ring
    have hmain : HasDerivAt (fun z : ℝ => sin (2 * π * (s (z₀ + z) - s z₀)))
        (2 / (w ^ 2 + 1) * (A !₂[0, 0, 1]) 2) 0 := by
      have h2 : HasDerivAt (fun z : ℝ => R (ψ !₂[0, 0, z₀ + z] 2))
          (2 / (w ^ 2 + 1) * (A !₂[0, 0, 1]) 2) 0 := by
        exact HasDerivAt.comp (0 : ℝ) (h₂ := R) (h := fun z : ℝ => ψ !₂[0, 0, z₀ + z] 2)
          (by simpa [w, c] using hR) (hcomp 2)
      have hev : ∀ᶠ z : ℝ in nhds 0, φ !₂[0, 0, z₀ + z] ≠ SphereThree.northPole := by
        refine ContinuousAt.eventually_ne ?_ (by simpa [c] using hne)
        exact (hcont.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop))).continuousAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      show sin _ = R _
      have e := toSphereThree_ofSphereThree hz
      have hpt : angleSine (φ c) (φ !₂[0, 0, z₀ + z]) = sin (2 * π * (s (z₀ + z) - s z₀)) := by
        rw [(hsa (z₀ + z)).2, show φ c = point (s z₀) from (hsa z₀).2, angleSine_point]
      rw [← hpt, angleSine]
      conv_lhs => rw [← e]
      simp [toSphereThree, SphereThree.mk', sqLength, R, ψ, ofSphereThree, (haxis z).1,
        (haxis z).2]
    have h2 := nonneg_of_hasDerivAt hmain (by simp) ?_
    · exact nonneg_of_mul_nonneg_right h2 (by positivity)
    · have hcs : Continuous fun z : ℝ => s (z₀ + z) - s z₀ := by fun_prop
      filter_upwards [hcs.continuousAt.eventually
        (Metric.ball_mem_nhds (s (z₀ + 0) - s z₀) (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
      rw [add_zero, sub_self, dist_zero_right, Real.norm_eq_abs, abs_lt] at hz
      rcases le_total 0 z with hz0 | hz0
      · refine mul_nonneg hz0 (sin_nonneg_of_nonneg_of_le_pi ?_ (by nlinarith [pi_pos]))
        have : s z₀ ≤ s (z₀ + z) := hs.monotone (by linarith)
        nlinarith [pi_pos]
      · refine mul_nonneg_of_nonpos_of_nonpos hz0
          (sin_nonpos_of_nonpos_of_neg_pi_le ?_ (by nlinarith [pi_pos]))
        have : s (z₀ + z) ≤ s z₀ := hs.monotone (by linarith)
        nlinarith [pi_pos]
  have key : 0 < (A !₂[1, 0, 0]) 0 * (A !₂[0, 1, 0]) 1 -
      (A !₂[1, 0, 0]) 1 * (A !₂[0, 1, 0]) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three] at hdet
    have e : ∀ i j, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap i j =
          (A (EuclideanSpace.single j 1)) i := fun i j => by
      simp [LinearMap.toMatrix_apply]
    have b0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = !₂[1, 0, 0] := by
      ext i; fin_cases i <;> simp
    have b1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = !₂[0, 1, 0] := by
      ext i; fin_cases i <;> simp
    have b2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = !₂[0, 0, 1] := by
      ext i; fin_cases i <;> simp
    simp only [e, b0, b1, b2, hA0, hA1, mul_zero, zero_mul, sub_zero, add_zero] at hdet
    nlinarith
  -- the circle at the height of `c` winds once, and is homotopic to the meridian
  let horiz : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).prod (EuclideanSpace.proj 1))
  have hψ0 : horiz (ψ c) = 0 := by
    have h01 := haxis 0
    rw [add_zero] at h01
    refine Complex.ext ?_ ?_ <;> simp [horiz, ψ, ofSphereThree, c, h01.1, h01.2]
  set m := 2 / (sqLength (ψ c) + 1) with hm
  have hm0 : 0 < m := div_pos two_pos (sqLength_add_one_pos _)
  have hf : HasFDerivAt (fun x => planePart (φ (c + x))) (m • horiz.comp A) 0 := by
    have hg : DifferentiableAt ℝ (fun x => 2 / (sqLength (ψ x) + 1)) c := by
      have hi : ∀ i, DifferentiableAt ℝ (fun x => ψ x i) c := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).differentiableAt.comp c hψ
      have hn : DifferentiableAt ℝ (fun x => sqLength (ψ x) + 1) c :=
        ((((hi 0).fun_pow 2).fun_add ((hi 1).fun_pow 2)).fun_add ((hi 2).fun_pow 2)).fun_add
          (differentiableAt_const (1 : ℝ))
      exact (differentiableAt_const (2 : ℝ)).fun_mul (hn.fun_inv (sqLength_add_one_pos _).ne')
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _)
    have h1 := hg.hasFDerivAt.smul (horiz.hasFDerivAt.comp c hψ.hasFDerivAt)
    rw [Function.comp_apply, hψ0] at h1
    have h2 : HasFDerivAt (fun x => planePart (φ x)) (m • horiz.comp A) c := by
      refine (h1.congr_fderiv (by ext v; simp [m, A])).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with x hx
      show planePart (φ x) = (2 / (sqLength (ψ x) + 1)) • horiz (ψ x)
      rw [hx]
      refine Complex.ext ?_ ?_
      · rw [Complex.smul_re, smul_eq_mul]
        simp [planePart, toSphereThree, SphereThree.mk', horiz]
        ring
      · rw [Complex.smul_im, smul_eq_mul]
        simp [planePart, toSphereThree, SphereThree.mk', horiz]
        ring
    have h3 := (show HasFDerivAt (fun x => planePart (φ x)) (m • horiz.comp A) (c + 0) by
      rwa [add_zero]).comp (0 : EuclideanSpace ℝ (Fin 3)) ((hasFDerivAt_id 0).const_add c)
    simpa [Function.comp_def] using h3
  have hshift := hasLogShift_horizontalCircle (f := fun x => planePart (φ (c + x)))
    (continuous_planePart.comp (hcont.comp (continuous_const.add continuous_id))) hf
    (by
      have h01 := haxis 0
      rw [add_zero] at h01
      refine Complex.ext ?_ ?_ <;> simp [planePart, c, h01.1, h01.2])
    (fun x hx => by
      have := (hK (c + x)).1 ((mem_image_iff U _).2 ⟨congrArg Complex.re hx,
        congrArg Complex.im hx⟩)
      simpa [c] using this)
    (by simp [horiz]; nlinarith [mul_pos hm0 hm0])
  have hhc : ∀ (a t : ℝ), a • c + horizontalCircle t =
      (!₂[cos (2 * π * t), sin (2 * π * t), a * z₀] : EuclideanSpace ℝ (Fin 3)) := fun a t => by
    ext i; fin_cases i <;> simp [c, horizontalCircle]
  have hfin := hasLogShift_of_homotopy
    (F := fun u t => planePart (φ ((1 - u) • c + horizontalCircle t)))
    (continuous_planePart.comp (hcont.comp (((continuous_const.sub continuous_fst).smul
      continuous_const).add (continuous_horizontalCircle.comp continuous_snd))))
    (fun u t => by simp only [periodic_horizontalCircle t])
    (fun u t e => by
      have := (hK _).1 ((mem_image_iff U _).2 ⟨congrArg Complex.re e, congrArg Complex.im e⟩)
      rw [hhc] at this
      simp at this
      have h' := sin_sq_add_cos_sq (2 * π * t)
      simp [this.1, this.2] at h')
    (a := 0) (k := 1) (by simpa using hshift) 1
  convert hfin using 2 with t
  rw [hhc, hγ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

/-- So the angle round the great circle takes every meridian to one anticlockwise turn. -/
theorem class_angle_meridian {U : κ} {γ : C(Circle, ↥(graph Coupon U).imageᶜ)}
    (h : IsMeridianLoop (ManifoldOrientation.sphere 3) (graph Coupon U).image point univ γ) :
    singularHomologyMap 1 (angle U) (loopHomologyClass γ) =
      loopHomologyClass (ContinuousMap.id Circle) := by
  rw [singularHomologyMap_loopHomologyClass, loopHomologyClass_eq_map ((angle U).comp γ)]
  obtain ⟨θ, hθc, hθ, hθ1⟩ := hasLogShift_meridian h
  let u : Path (X := ℝ) (θ 0).im (θ 0).im :=
    { toFun := fun t => (θ t).im - 2 * π * t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        have := hθ1 0
        rw [zero_add] at this
        simp [this] }
  have key : ∀ w, (angle U).comp γ w = w * Circle.exp (u.circleCurve w) := fun w => by
    obtain ⟨t, rfl⟩ : ∃ t : unitInterval, Circle.exp (2 * π * t) = w := by
      refine ⟨⟨Int.fract (Complex.arg (w : ℂ) / (2 * π)), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
      show Circle.exp (2 * π * Int.fract _) = w
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub, Circle.exp_arg,
        show 2 * π * (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℝ) =
          (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℤ) * (2 * π) by ring, Circle.exp_int_mul_two_pi,
        div_one]
    rw [u.circleCurve_exp]
    refine Subtype.ext ?_
    show planePart _ / (‖planePart _‖ : ℂ) = _
    have he := hθ (t : ℝ)
    simp only at he
    rw [← he, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, Circle.coe_mul,
      Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [u]
  let H : ContinuousMap.Homotopy ((angle U).comp γ) (ContinuousMap.id Circle) :=
    { toFun := fun p => p.2 * Circle.exp ((1 - (p.1 : ℝ)) * u.circleCurve p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by simp [key w]
      map_one_left := fun w => by simp }
  rw [Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩, ← loopHomologyClass_eq_map]

end Canon.GreatCircle

end
