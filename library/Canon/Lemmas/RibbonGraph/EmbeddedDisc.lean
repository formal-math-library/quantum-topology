/-
The boundary of an embedded disc that the great circle of the 3-sphere crosses once.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Discs crossed once by the great circle

Let a map `β` of space into the 3-sphere send the flat unit disc `{(x, y, 0) : x² + y² ≤ 1}` to
a disc that meets the great circle `x 2 = x 3 = 0` only at `β 0`, and let `β` preserve
orientation at the origin.  If the great circle crosses the disc from below to above, the
boundary of the disc winds once around the great circle in the positive sense; if it crosses
from above to below, once in the negative sense.

* `Sphere3.groupEquivOfEq_of_disc_pos`, `Sphere3.groupEquivOfEq_of_disc_neg`: the integer of the
  boundary of a disc of the 3-sphere that meets the great circle only at its centre, from the
  sign of a determinant of the derivative at the centre.
* `RibbonGraphB.frameDet_pos_of_preservesAt`: a map of space into the 3-sphere that preserves
  orientation at a point has a positive frame determinant in `ℝ⁴` there.
* `RibbonGraphB.groupEquivOfEq_of_embeddedDisc`: the integer of the boundary of an embedded
  disc crossed once by the great circle is the sign of the crossing.
-/

open Set Metric Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace Sphere3

variable {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The retraction of the plane onto the closed unit disc along the rays from the origin. -/
def clampDisc (w : ℂ) : ℂ := ((1 : ℝ) / max 1 ‖w‖) • w

theorem continuous_clampDisc : Continuous clampDisc :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (lt_max_of_lt_left one_pos).ne')).smul continuous_id

theorem clampDisc_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : clampDisc w = w := by
  rw [clampDisc, max_eq_left hw, div_self one_ne_zero, one_smul]

theorem norm_clampDisc_le (w : ℂ) : ‖clampDisc w‖ ≤ 1 := by
  rw [clampDisc, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (le_max_of_le_left
    zero_le_one)), div_mul_eq_mul_div, one_mul, div_le_iff₀ (lt_max_of_lt_left one_pos), one_mul]
  exact le_max_right _ _

/-- The data of the index lemma for a disc of the 3-sphere: the last two coordinates of a map of
the closed unit disc that meets the great circle only at the origin, extended to the plane. -/
theorem disc_lastCoords {F : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : ContinuousOn F (closedBall 0 1)) (h0 : F 0 ∈ greatCircle)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → F w ∉ greatCircle)
    {D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hD : HasFDerivAt (fun w => (F w : EuclideanSpace ℝ (Fin 4))) D 0) :
    Continuous (fun w : ℂ => (⟨(F (clampDisc w)).1 2, (F (clampDisc w)).1 3⟩ : ℂ)) ∧
      (⟨(F (clampDisc 0)).1 2, (F (clampDisc 0)).1 3⟩ : ℂ) = 0 ∧
      (∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 →
        (⟨(F (clampDisc w)).1 2, (F (clampDisc w)).1 3⟩ : ℂ) ≠ 0) ∧
      HasFDerivAt (fun w : ℂ => (⟨(F (clampDisc w)).1 2, (F (clampDisc w)).1 3⟩ : ℂ))
        (((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
          ((EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4)))).comp D) 0 := by
  set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))) with hL
  have hLapp : ∀ y : EuclideanSpace ℝ (Fin 4), L y = ⟨y 2, y 3⟩ := fun y => rfl
  have hFc : Continuous fun w : ℂ => F (clampDisc w) :=
    hc.comp_continuous continuous_clampDisc fun w =>
      mem_closedBall_zero_iff.2 (norm_clampDisc_le w)
  have h00 : clampDisc 0 = 0 := clampDisc_of_norm_le (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact L.continuous.comp (continuous_subtype_val.comp hFc)
  · rw [h00]
    obtain ⟨h2, h3⟩ := h0
    rw [h2, h3]
    rfl
  · intro w hw hw1 h
    rw [clampDisc_of_norm_le hw1] at h
    refine hne w hw hw1 ⟨?_, ?_⟩
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  · have h1 : HasFDerivAt (fun w : ℂ => L (F w : EuclideanSpace ℝ (Fin 4))) (L.comp D) 0 :=
      L.hasFDerivAt.comp (0 : ℂ) hD
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [clampDisc_of_norm_le (mem_ball_zero_iff.1 hw).le]
    rfl

/-- **The boundary of a disc crossed by the great circle, positive case.**  Let `F` map the
closed unit disc of the plane into the 3-sphere, continuously, meeting the great circle
`x 2 = x 3 = 0` only at the image of the origin, and let `F`, as a map into `ℝ⁴`, be
differentiable at the origin with a derivative whose last two coordinates have a positive
determinant.  Then the image of the unit circle winds once around the great circle: in the
fundamental group of the complement, identified with the integers, its class is `1`. -/
theorem groupEquivOfEq_of_disc_pos (hA : A = greatCircle)
    {F : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : ContinuousOn F (closedBall 0 1)) (h0 : F 0 ∈ A)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → F w ∉ A)
    {D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hD : HasFDerivAt (fun w => (F w : EuclideanSpace ℝ (Fin 4))) D 0)
    (hdet : 0 < (D 1) 2 * (D Complex.I) 3 - (D 1) 3 * (D Complex.I) 2)
    (μ : C(Circle, ↥Aᶜ))
    (hμ : ∀ z : Circle, ((μ z : ↥Aᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = F z) :
    groupEquivOfEq hA (μ 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) = Multiplicative.ofAdd 1 := by
  subst hA
  obtain ⟨hc', h0', hne', hD'⟩ := disc_lastCoords hc h0 hne hD
  refine groupEquivOfEq_of_hasFDerivAt_pos rfl hc' h0' hne' hD' hdet _ fun s => ?_
  have hz : (Circle.exp (2 * Real.pi * s) : ℂ) = Complex.exp (2 * Real.pi * s * Complex.I) := by
    rw [Circle.coe_exp]
    push_cast
    rfl
  have hn : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ ≤ 1 := by
    rw [← hz]
    exact (Circle.norm_coe _).le
  rw [clampDisc_of_norm_le hn, ← hz, ← hμ]
  rfl

/-- **The boundary of a disc crossed by the great circle, negative case**: as
`Sphere3.groupEquivOfEq_of_disc_pos`, with a negative determinant; the class of the image of the
unit circle is then `-1`. -/
theorem groupEquivOfEq_of_disc_neg (hA : A = greatCircle)
    {F : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : ContinuousOn F (closedBall 0 1)) (h0 : F 0 ∈ A)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → F w ∉ A)
    {D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hD : HasFDerivAt (fun w => (F w : EuclideanSpace ℝ (Fin 4))) D 0)
    (hdet : (D 1) 2 * (D Complex.I) 3 - (D 1) 3 * (D Complex.I) 2 < 0)
    (μ : C(Circle, ↥Aᶜ))
    (hμ : ∀ z : Circle, ((μ z : ↥Aᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = F z) :
    groupEquivOfEq hA (μ 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
        Multiplicative.ofAdd (-1) := by
  subst hA
  obtain ⟨hc', h0', hne', hD'⟩ := disc_lastCoords hc h0 hne hD
  refine groupEquivOfEq_of_hasFDerivAt_neg rfl hc' h0' hne' hD' hdet _ fun s => ?_
  have hz : (Circle.exp (2 * Real.pi * s) : ℂ) = Complex.exp (2 * Real.pi * s * Complex.I) := by
    rw [Circle.coe_exp]
    push_cast
    rfl
  have hn : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ ≤ 1 := by
    rw [← hz]
    exact (Circle.norm_coe _).le
  rw [clampDisc_of_norm_le hn, ← hz, ← hμ]
  rfl

end Sphere3

namespace RibbonGraphB

/-- The linear identification of `ℝ × ℂ` with space that sends `(t, x + i y)` to `(x, y, t)`. -/
def discCoords : (ℝ × ℂ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.2.re, x.2.im, x.1)
      invFun := fun p => (p.2.2, ⟨p.1, p.2.1⟩)
      map_add' := fun x y => rfl
      map_smul' := fun c x => by simp
      left_inv := fun x => rfl
      right_inv := fun p => rfl }

theorem discCoords_apply (x : ℝ × ℂ) : discCoords x = (x.2.re, x.2.im, x.1) :=
  rfl

/-- The identification `RibbonGraphB.discCoords` carries the standard orientation of `ℝ × ℂ` to
the standard orientation of space. -/
theorem preservesAt_discCoords (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) discCoords x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_space Manifold3.realComplexBasis
    (Basis.ofEquivFun spaceCoord) Manifold3.stdOrientationRealComplex_eq rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) discCoords x
      (Manifold3.realComplexBasis i)) = fun i => discCoords (Manifold3.realComplexBasis i) := by
    funext i
    rw [mfderiv_eq_fderiv, discCoords.fderiv]
    rfl
  have h' := det_spaceBasis fun i => discCoords (Manifold3.realComplexBasis i)
  rw [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two] at h'
  have h1 : (0 : ℝ) < det3 (discCoords ((1 : ℝ), (0 : ℂ))) (discCoords ((0 : ℝ), (1 : ℂ)))
      (discCoords ((0 : ℝ), Complex.I)) := by
    simp [discCoords_apply, det3]
  refine lt_of_lt_of_eq h1 ?_
  exact h'.symm.trans (congrArg (Basis.ofEquivFun spaceCoord).det hfun.symm)

/-- **The frame of an orientation-preserving map into the 3-sphere.**  If a map `β` of space
into the 3-sphere preserves orientation at `q`, the determinant in `ℝ⁴` of the point `β q` and
of the derivatives of `β` at `q` in the directions `(0, 0, 1)`, `(1, 0, 0)`, `(0, 1, 0)` is
positive. -/
theorem frameDet_pos_of_preservesAt {β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {q : ℝ × ℝ × ℝ} (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β q)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) β q) :
    0 < (Matrix.of fun (a b : Fin 4) =>
      (![(β q : EuclideanSpace ℝ (Fin 4)),
        fderiv ℝ (fun y => (β y : EuclideanSpace ℝ (Fin 4))) q (0, 0, 1),
        fderiv ℝ (fun y => (β y : EuclideanSpace ℝ (Fin 4))) q (1, 0, 0),
        fderiv ℝ (fun y => (β y : EuclideanSpace ℝ (Fin 4))) q (0, 1, 0)] a) b).det := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set x₀ : ℝ × ℂ := discCoords.symm q with hx₀
  have hq : discCoords x₀ = q := discCoords.apply_symm_apply q
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β (discCoords x₀) := hq.symm ▸ hd
  have ho' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) β (discCoords x₀) := hq.symm ▸ ho
  have hℓ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) discCoords x₀ :=
    discCoords.differentiableAt.mdifferentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ discCoords) x₀ := hd'.comp x₀ hℓ
  have hpres := (Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff hf).1
    (ho'.comp (preservesAt_discCoords x₀) hd' hℓ)
  -- the derivative of the composite in `ℝ⁴`
  have hG : DifferentiableAt ℝ (fun y => (β y : EuclideanSpace ℝ (Fin 4))) (discCoords x₀) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ β)
        (discCoords x₀) :=
      (((contMDiff_coe_sphere (m := 1)) (β (discCoords x₀))).mdifferentiableAt one_ne_zero).comp
        _ hd'
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hcomp : ∀ v : ℝ × ℂ,
      fderiv ℝ (fun y => ((β ∘ discCoords) y : EuclideanSpace ℝ (Fin 4))) x₀ v =
        fderiv ℝ (fun y => (β y : EuclideanSpace ℝ (Fin 4))) (discCoords x₀) (discCoords v) := by
    intro v
    have h2 := fderiv_comp x₀ hG discCoords.differentiableAt
    rw [discCoords.fderiv] at h2
    exact DFunLike.congr_fun h2 v
  rw [hcomp, hcomp, hcomp] at hpres
  have e1 : discCoords ((1 : ℝ), (0 : ℂ)) = (0, 0, 1) := by simp [discCoords_apply]
  have e2 : discCoords ((0 : ℝ), (1 : ℂ)) = (1, 0, 0) := by simp [discCoords_apply]
  have e3 : discCoords ((0 : ℝ), Complex.I) = (0, 1, 0) := by simp [discCoords_apply]
  rw [e1, e2, e3] at hpres
  have e4 : (β ∘ discCoords) x₀ = β (discCoords x₀) := rfl
  rw [e4, hq] at hpres
  exact hpres

/-- **The boundary of an embedded disc crossed once by the great circle.**  Let `β` be a map of
space into the 3-sphere, continuous on the flat disc `{(x, y, 0) : x² + y² ≤ 1}`, whose image of
this disc meets the great circle `x 2 = x 3 = 0` only at `β 0`, and let `β` be differentiable
and preserve orientation at the origin.  Let the image under the derivative of `β` at the origin
of a vector `a` with a positive third coordinate be `κ` times the velocity `(-x 1, x 0, 0, 0)`
of the great circle at the point `x = β 0`, and let `e = ± 1` be the sign of `κ`.  Then the
image of the boundary of the disc winds `e` times around the great circle: in the fundamental
group of the complement, identified with the integers, its class is `e`. -/
theorem groupEquivOfEq_of_embeddedDisc {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : A = Sphere3.greatCircle) {β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : ContinuousOn β {q | q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ q.2.2 = 0})
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) β 0)
    (h0 : β 0 ∈ A)
    (hne : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → β (x, y, 0) ∈ A → x = 0 ∧ y = 0)
    {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2) {κ : ℝ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hκ : 0 < (e : ℝ) * κ)
    (hτ : fderiv ℝ (fun q => (β q : EuclideanSpace ℝ (Fin 4))) 0 a =
      κ • (!₂[-(β 0).1 1, (β 0).1 0, 0, 0] : EuclideanSpace ℝ (Fin 4)))
    (μ : C(Circle, ↥Aᶜ))
    (hμ : ∀ z : Circle, ((μ z : ↥Aᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Sphere3.groupEquivOfEq hA (μ 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) = Multiplicative.ofAdd e := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  subst hA
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => (β q : EuclideanSpace ℝ (Fin 4))
    with hGdef
  have hG : DifferentiableAt ℝ G 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ β)
        0 :=
      (((contMDiff_coe_sphere (m := 1)) (β 0)).mdifferentiableAt one_ne_zero).comp _ hd
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  -- the flat disc as a map of the plane
  set j : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.prod (Complex.imCLM.prod 0) with hjdef
  have hj : ∀ w : ℂ, j w = (w.re, w.im, 0) := fun w => rfl
  have hsq : ∀ w : ℂ, ‖w‖ ≤ 1 → w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    intro w hw
    have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← h1]
    exact pow_le_one₀ (norm_nonneg w) hw
  have hFc : ContinuousOn (fun w : ℂ => β (j w)) (closedBall 0 1) :=
    hc.comp j.continuous.continuousOn fun w hw => ⟨hsq w (mem_closedBall_zero_iff.1 hw), rfl⟩
  have hFD : HasFDerivAt (fun w : ℂ => (β (j w) : EuclideanSpace ℝ (Fin 4)))
      ((fderiv ℝ G 0).comp j) 0 := by
    have h1 : HasFDerivAt G (fderiv ℝ G 0) (j 0) := by
      rw [map_zero]
      exact hG.hasFDerivAt
    exact HasFDerivAt.comp (g := G) (0 : ℂ) h1 j.hasFDerivAt
  have hF0 : β (j 0) ∈ Sphere3.greatCircle := by
    rw [map_zero]
    exact h0
  have hFne : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → β (j w) ∉ Sphere3.greatCircle := by
    intro w hw hw1 hmem
    obtain ⟨h1, h2⟩ := hne w.re w.im (hsq w hw1) hmem
    exact hw (Complex.ext h1 h2)
  -- the frame at the origin
  have hframe := frameDet_pos_of_preservesAt hd ho
  rw [Knot.Tube.det_rows] at hframe
  set U : EuclideanSpace ℝ (Fin 4) := fderiv ℝ G 0 (1, 0, 0) with hU
  set V : EuclideanSpace ℝ (Fin 4) := fderiv ℝ G 0 (0, 1, 0) with hV
  set W : EuclideanSpace ℝ (Fin 4) := fderiv ℝ G 0 (0, 0, 1) with hW
  have hlin : fderiv ℝ G 0 a = a.1 • U + a.2.1 • V + a.2.2 • W := by
    rw [hU, hV, hW, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  have hx2 : (β 0).1 2 = 0 := h0.1
  have hx3 : (β 0).1 3 = 0 := h0.2
  have hx : (β 0).1 0 ^ 2 + (β 0).1 1 ^ 2 = 1 := by
    have h1 := Sphere3.norm_sq_eq (β 0).1
    rw [norm_eq_of_mem_sphere (β 0), hx2, hx3] at h1
    linarith
  have E : ∀ i : Fin 4, a.1 * U i + a.2.1 * V i + a.2.2 * W i =
      κ * (!₂[-(β 0).1 1, (β 0).1 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) i := by
    intro i
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) (hlin.symm.trans hτ)
    simpa using h1
  have E0 := E 0
  have E1 := E 1
  have E2 := E 2
  have E3 := E 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at E0 E1 E2 E3
  rw [hx2, hx3] at hframe
  have key : a.2.2 * ((β 0).1 0 * (W 1 * (U 2 * V 3 - U 3 * V 2) -
        W 2 * (U 1 * V 3 - U 3 * V 1) + W 3 * (U 1 * V 2 - U 2 * V 1)) -
      (β 0).1 1 * (W 0 * (U 2 * V 3 - U 3 * V 2) - W 2 * (U 0 * V 3 - U 3 * V 0) +
        W 3 * (U 0 * V 2 - U 2 * V 0))) = κ * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-(β 0).1 1 * (U 2 * V 3 - U 3 * V 2)) * E0 +
      ((β 0).1 0 * (U 2 * V 3 - U 3 * V 2)) * E1 +
      (-(β 0).1 0 * (U 1 * V 3 - U 3 * V 1) + (β 0).1 1 * (U 0 * V 3 - U 3 * V 0)) * E2 +
      ((β 0).1 0 * (U 1 * V 2 - U 2 * V 1) - (β 0).1 1 * (U 0 * V 2 - U 2 * V 0)) * E3 +
      κ * (U 2 * V 3 - U 3 * V 2) * hx
  have hpos : 0 < κ * (U 2 * V 3 - U 3 * V 2) := by
    rw [← key]
    refine mul_pos ha ?_
    simpa using hframe
  have hD1 : ((fderiv ℝ G 0).comp j) 1 = U := by
    show fderiv ℝ G 0 (j 1) = U
    rw [hj]
    simp [hU]
  have hDI : ((fderiv ℝ G 0).comp j) Complex.I = V := by
    show fderiv ℝ G 0 (j Complex.I) = V
    rw [hj]
    simp [hV]
  rcases he with rfl | rfl
  · have hκ' : 0 < κ := by simpa using hκ
    exact Sphere3.groupEquivOfEq_of_disc_pos rfl hFc hF0 hFne hFD
      (by rw [hD1, hDI]; exact (mul_pos_iff_of_pos_left hκ').1 hpos) μ hμ
  · have hκ' : κ < 0 := by
      have : 0 < -κ := by simpa using hκ
      linarith
    exact Sphere3.groupEquivOfEq_of_disc_neg rfl hFc hF0 hFne hFD
      (by rw [hD1, hDI]; nlinarith) μ hμ

end RibbonGraphB

end
