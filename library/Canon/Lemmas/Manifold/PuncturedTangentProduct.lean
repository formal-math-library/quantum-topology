/-
The bundle of nonzero tangent vectors of a manifold with a global chart.
-/
import Canon.Manifold.PuncturedTangentBundle
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonzero tangent vectors in a global chart

For a manifold all of whose preferred charts are one and the same chart, defined on the whole
manifold, the tangent bundle is the product of the manifold with the model vector space, and the
bundle of nonzero tangent vectors is the product of the manifold with the punctured model vector
space.  The model space itself and the group of units of a complete normed ring, such as the
punctured plane `ℂˣ`, are of this kind.  This file gives the continuity of the vector part, the
constant vector fields, and, over the model `ℂ`, the direction of a nonzero tangent vector as a
map to the unit circle.  The foot point and the direction form a homotopy equivalence onto the
product of the surface with the circle; for the plane the direction alone is injective on
fundamental groups, and for the punctured plane `ℂˣ` there are loops of nonzero tangent vectors
whose foot point winds once around the origin.  The velocity of a simple closed curve turns an
odd number of times, and that of a round circle once.

## Main definitions and results

* `Manifold.HasGlobalChart H M`: all preferred charts of `M` agree and are defined everywhere.
* `Manifold.trivializationAt_apply_of_hasGlobalChart`: the trivialisations of the tangent bundle
  send `(x, w)` to `(x, w)`.
* `Manifold.contMDiff_circleAffine`, `Manifold.mfderiv_circleAffine`,
  `Manifold.mfderiv_circleAffine_ne_zero`: the round circle `z ↦ c + a z` of the plane is smooth,
  with velocity `a z i` at `z`, and regular for `a ≠ 0`.
* `Manifold.contMDiff_units_of_contDiff`, `Manifold.mfderiv_units_of_hasDerivAt`: smoothness and
  velocity of a curve in the punctured plane `ℂˣ`, read in its coordinate.
* `Circle.odd_degree_unitDirection_of_hasDerivAt`: the rotation number of a simple closed regular
  curve of the plane is odd.
* `Manifold.PuncturedTangentBundle.continuous_vector`, `continuous_mk`: the vector part is
  continuous, and a nonzero tangent vector depends continuously on its foot point and vector part.
* `Manifold.PuncturedTangentBundle.constSection I M w hw`: the constant nonvanishing vector field.
* `Manifold.PuncturedTangentBundle.map_proj_surjective`: the projection to the manifold is onto on
  fundamental groups.
* `Manifold.PuncturedTangentBundle.direction I M`: the unit vector `w / ‖w‖` of a nonzero tangent
  vector `(x, w)`, for the model `ℂ`.
* `Manifold.PuncturedTangentBundle.projDirectionHomotopyEquiv`: the foot point and the direction
  form a homotopy equivalence from the bundle of nonzero tangent vectors to `M × Circle`.
* `Manifold.PuncturedTangentBundle.eq_one_of_map_proj_of_map_direction`: a class of loops of
  nonzero tangent vectors is trivial if its foot points and its directions form trivial classes.
* `Manifold.PuncturedTangentBundle.pathConnectedSpace`: over a path-connected surface with a
  global chart in the plane, the bundle of nonzero tangent vectors is path-connected.
* `Manifold.PuncturedTangentBundle.odd_degree_direction_comp_tangentLift`,
  `windingSign_direction_of_representsLoop_tangentLift`: along the tangent lift of a simple closed
  curve of a surface with a global chart, the direction turns an odd number of times.
* `Manifold.PuncturedTangentBundle.map_direction_injective`: for the plane, the direction map is
  injective on fundamental groups.
* `Manifold.PuncturedTangentBundle.degree_direction_comp_tangentLift_circleAffine`: the velocity
  of a round circle of the plane turns once.
* `Manifold.PuncturedTangentBundle.exists_windingSign_unitsDirection_map_proj`: for the punctured
  plane, some loop of nonzero tangent vectors projects to a loop of odd winding number.
* `Manifold.PuncturedTangentBundle.eq_one_or_eq_windingSign_unitsDirection`: the punctured plane
  has two homomorphisms from its fundamental group to `{1, -1}`.
* `Manifold.PuncturedTangentBundle.connectedSpace_units_complex`: the punctured plane is
  connected.
* `Manifold.PuncturedTangentBundle.degree_direction_comp_tangentLift_unitsCircleThrough`: the
  velocity of a circle of the punctured plane around the origin turns once.
* `FundamentalGroup.map_bijective_of_homotopyEquiv`: a homotopy equivalence induces a bijection
  of fundamental groups.
-/

open scoped Manifold ContDiff

noncomputable section

/-! ### Manifolds with a global chart -/

section GlobalChart

open Bundle Set

namespace Manifold

/-- A manifold has a global chart when all its preferred charts are one and the same chart, defined
on the whole manifold. -/
class HasGlobalChart (H : Type*) (M : Type*) [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] : Prop where
  /-- The preferred charts at any two points agree. -/
  chartAt_eq : ∀ x y : M, chartAt H x = chartAt H y
  /-- The preferred chart is defined on the whole manifold. -/
  chartAt_source : ∀ x : M, (chartAt H x).source = univ

/-- A model space, charted by the identity, has a global chart. -/
instance (H : Type*) [TopologicalSpace H] : HasGlobalChart H H where
  chartAt_eq _ _ := rfl
  chartAt_source _ := rfl

/-- The units of a complete normed ring, charted by the inclusion into the ring, have a global
chart. -/
instance (R : Type*) [NormedRing R] [CompleteSpace R] : HasGlobalChart R Rˣ where
  chartAt_eq _ _ := rfl
  chartAt_source _ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [HasGlobalChart H M]

variable (I) in
/-- On a manifold with a global chart, the derivative of the change of coordinates between the
preferred charts at any two points is the identity. -/
theorem tangentCoordChange_of_hasGlobalChart (x x₀ : M) (v : E) :
    tangentCoordChange I x x₀ x v = v := by
  have h1 : tangentCoordChange I x x₀ x v = tangentCoordChange I x x x v := by
    rw [tangentCoordChange_def, tangentCoordChange_def]
    simp only [extChartAt, HasGlobalChart.chartAt_eq x₀ x]
  rw [h1]
  exact tangentCoordChange_self (mem_extChartAt_source (I := I) x)

/-- On a manifold with a global chart, each trivialisation of the tangent bundle sends a tangent
vector `(x, w)` to the pair `(x, w)`. -/
theorem trivializationAt_apply_of_hasGlobalChart (x₀ : M) (v : TangentBundle I M) :
    trivializationAt E (TangentSpace I) x₀ v = (v.1, v.2) := by
  rw [TangentBundle.trivializationAt_apply]
  have h1 : fderivWithin ℝ ((chartAt H x₀).extend I ∘ ((chartAt H v.1).extend I).symm) (range I)
      ((chartAt H v.1).extend I v.1) (v.2 : E) = tangentCoordChange I v.1 v.1 v.1 (v.2 : E) := by
    rw [tangentCoordChange_def]
    simp only [extChartAt, HasGlobalChart.chartAt_eq x₀ v.1]
  have h2 : tangentCoordChange I v.1 v.1 v.1 (v.2 : E) = (v.2 : E) :=
    tangentCoordChange_self (mem_extChartAt_source (I := I) v.1)
  exact Prod.ext rfl (h1.trans h2)

/-- On a manifold with a global chart, the foot point and the vector part of a tangent vector
depend continuously on it. -/
theorem continuous_tangentBundle_toProd :
    Continuous fun v : TangentBundle I M => ((v.1, v.2) : M × E) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h1 : ∀ u : TangentBundle I M, trivializationAt E (TangentSpace I) v.1 u = (u.1, u.2) :=
    trivializationAt_apply_of_hasGlobalChart v.1
  have h2 : (trivializationAt E (TangentSpace I) v.1).source = univ := by
    rw [TangentBundle.trivializationAt_source, HasGlobalChart.chartAt_source, preimage_univ]
  have h3 := (trivializationAt E (TangentSpace I) v.1).continuousOn_toFun
  rw [h2, continuousOn_univ] at h3
  exact (h3.congr h1).continuousAt

/-- On a manifold with a global chart, the tangent vector `(x, w)` depends continuously on the
pair `(x, w)`. -/
theorem continuous_tangentBundle_mk :
    Continuous fun p : M × E => (⟨p.1, p.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have h1 : ∀ u : TangentBundle I M, trivializationAt E (TangentSpace I) q.1 u = (u.1, u.2) :=
    trivializationAt_apply_of_hasGlobalChart q.1
  have h2 : (trivializationAt E (TangentSpace I) q.1).target = univ := by
    rw [TangentBundle.trivializationAt_target, HasGlobalChart.chartAt_source, univ_prod_univ]
  have h3 := (trivializationAt E (TangentSpace I) q.1).continuousOn_invFun
  rw [h2, continuousOn_univ] at h3
  refine (h3.congr fun p => ?_).continuousAt
  have h4 : p ∈ (trivializationAt E (TangentSpace I) q.1).target := by rw [h2]; trivial
  have h5 := (trivializationAt E (TangentSpace I) q.1).right_inv h4
  have h6 := h1 ((trivializationAt E (TangentSpace I) q.1).toPartialEquiv.symm p)
  have h56 := h6.symm.trans h5
  have h7 := congrArg Prod.fst h56
  have h8 := congrArg Prod.snd h56
  simp only at h7 h8
  change (trivializationAt E (TangentSpace I) q.1).toPartialEquiv.symm p = _
  generalize (trivializationAt E (TangentSpace I) q.1).toPartialEquiv.symm p = w at h7 h8
  obtain ⟨w1, w2⟩ := w
  obtain ⟨p1, p2⟩ := p
  simp only at h7 h8
  subst h7
  subst h8
  rfl

end Manifold

end GlobalChart

/-! ### Curves in the plane and in the punctured plane -/

namespace Manifold

/-- The derivative of `t ↦ c + a * (z * exp (i t))` at `t = 0` is `a * z * i`. -/
theorem hasDerivAt_circleAffine (c a : ℂ) (z : Circle) :
    HasDerivAt (fun t : ℝ => c + a * ((z * Circle.exp t : Circle) : ℂ))
      (a * (z : ℂ) * Complex.I) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have h3 := h2.cexp
    simpa using h3
  have h4 := ((h1.const_mul (z : ℂ)).const_mul a).const_add c
  have h5 : (fun t : ℝ => c + a * ((z * Circle.exp t : Circle) : ℂ)) =
      fun t : ℝ => c + a * ((z : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    funext t
    rw [Circle.coe_mul, Circle.coe_exp]
  rw [h5]
  have h6 : a * (z : ℂ) * Complex.I = a * ((z : ℂ) * Complex.I) := by ring
  rw [h6]
  exact h4

/-- The velocity of the round circle `z ↦ c + a z` of the complex plane at the point `z` of the
unit circle is `a z i`. -/
theorem mfderiv_circleAffine (c a : ℂ) (z : Circle) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => c + a * ((z * Circle.exp t : Circle) : ℂ)) 0 (1 : ℝ) =
      a * (z : ℂ) * Complex.I := by
  have h := (hasDerivAt_circleAffine c a z).hasFDerivAt.hasMFDerivAt.mfderiv
  rw [h]
  exact one_smul ℝ (a * (z : ℂ) * Complex.I)

/-- The periodic curve `t ↦ c + a exp (i t)` of the complex plane is smooth. -/
theorem contMDiff_circleAffine (c a : ℂ) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun t : ℝ => c + a * (Circle.exp t : ℂ) := by
  rw [contMDiff_iff_contDiff]
  have h5 : (fun t : ℝ => c + a * (Circle.exp t : ℂ)) =
      fun t : ℝ => c + a * Complex.exp ((t : ℂ) * Complex.I) := by
    funext t
    rw [Circle.coe_exp]
  rw [h5]
  have h6 : ContDiff ℝ n fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  exact contDiff_const.add (contDiff_const.mul ((h6.mul contDiff_const).cexp))

/-- The derivative of `t ↦ c + a * exp (i t)` at `s` is `a * exp (i s) * i`. -/
theorem hasDerivAt_circleAffine_exp (c a : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => c + a * (Circle.exp t : ℂ))
      (a * (Circle.exp s : ℂ) * Complex.I) s := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    exact h2.cexp
  have h4 := (h1.const_mul a).const_add c
  have h5 : (fun t : ℝ => c + a * (Circle.exp t : ℂ)) =
      fun t : ℝ => c + a * Complex.exp ((t : ℂ) * Complex.I) := by
    funext t
    rw [Circle.coe_exp]
  rw [h5, Circle.coe_exp, mul_assoc]
  exact h4

/-- The round circle `t ↦ c + a exp (i t)` with `a ≠ 0` is regular: its differential vanishes
nowhere. -/
theorem mfderiv_circleAffine_ne_zero (c : ℂ) {a : ℂ} (ha : a ≠ 0) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => c + a * (Circle.exp t : ℂ)) s ≠ 0 := by
  rw [(hasDerivAt_circleAffine_exp c a s).hasFDerivAt.hasMFDerivAt.mfderiv]
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact mul_ne_zero (mul_ne_zero ha (Circle.coe_ne_zero _)) Complex.I_ne_zero h1

/-- A curve in the punctured plane is smooth when its coordinate is. -/
theorem contMDiff_units_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℂˣ}
    (h : ContDiff ℝ n fun t => (f t : ℂ)) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n f :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_iff_contDiff.2 h)

/-- The velocity of a differentiable curve in the punctured plane is the derivative of its
coordinate. -/
theorem mfderiv_units_of_hasDerivAt {f : ℝ → ℂˣ} {f' : ℂ} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f t) (h : HasDerivAt (fun t => (f t : ℂ)) f' t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f t (1 : ℝ) = f' := by
  rw [hf.mfderiv]
  have h1 : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) t f = fun s => (f s : ℂ) := rfl
  have h2 : Set.range 𝓘(ℝ, ℝ) = Set.univ := by simp
  have h3 : extChartAt 𝓘(ℝ, ℝ) t t = t := rfl
  rw [h1, h2, h3, fderivWithin_univ, h.hasFDerivAt.fderiv]
  exact one_smul ℝ f'

end Manifold

namespace Circle

/-- Multiplication by a constant of the circle has degree `1`. -/
theorem degree_eq_one_of_eq_mul_const {f : C(Circle, Circle)} (c : Circle)
    (hf : ∀ z, f z = z * c) : degree f = 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c
  refine degree_eq_of_lift (F := fun t => t + a) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · rw [hf, Circle.exp_add]
  · simp only [zero_add, Int.cast_one, one_mul]
    ring

/-- The rotation number of a simple closed regular curve of the plane is odd.  Here the curve
is an injective map `g` from the circle to the plane whose periodic parametrisation
`t ↦ g (exp (i t))` has the continuous nowhere vanishing derivative `V`; the statement is that
the direction `V / ‖V‖` of the velocity, a self-map of the circle, has odd degree.  The secant
map `z ↦ g (-z) - g z` between opposite points of the circle commutes with the antipodal map,
so its direction has odd degree, and the directions of the secants from `g z` to
`g (z exp (i λ π))`, for `λ` from `1` down to `0`, deform it into the direction of the
velocity. -/
theorem odd_degree_unitDirection_of_hasDerivAt {g : Circle → ℂ} (hg : Function.Injective g)
    (V : C(Circle, ℂ)) (hV : ∀ z, V z ≠ 0)
    (hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => g (Circle.exp t)) (V (Circle.exp s)) s) :
    Odd (Circle.degree (Circle.unitDirection V hV)) := by
  -- the averaged velocity
  let K : unitInterval × Circle → ℂ := fun p =>
    ∫ u in (0:ℝ)..1, V (p.2 * Circle.exp (u * ((p.1 : ℝ) * Real.pi)))
  have hKc : Continuous K := by
    have : Continuous (Function.uncurry fun (p : unitInterval × Circle) (u : ℝ) =>
        V (p.2 * Circle.exp (u * ((p.1 : ℝ) * Real.pi)))) := by
      refine V.continuous.comp ?_
      refine (continuous_snd.comp continuous_fst).mul (Circle.exp.continuous.comp ?_)
      exact continuous_snd.mul
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_const)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1
  -- the secant formula
  have hsec : ∀ (a : ℝ) (s : ℝ), a • ∫ u in (0:ℝ)..1, V (Circle.exp s * Circle.exp (u * a)) =
      g (Circle.exp (s + a)) - g (Circle.exp s) := by
    intro a s
    have h1 : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun u : ℝ => g (Circle.exp (s + u * a)))
        (a • V (Circle.exp s * Circle.exp (u * a))) u := by
      intro u _
      have h2 : HasDerivAt (fun u : ℝ => s + u * a) a u := by
        simpa using ((hasDerivAt_id u).mul_const a).const_add s
      have h3 := (hd (s + u * a)).scomp u h2
      rw [Circle.exp_add] at h3
      exact h3
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_smul] at h4
    simpa using h4
  have hK0 : ∀ z, K (0, z) = V z := by
    intro z
    simp [K]
  have hK : ∀ (t : unitInterval) (s : ℝ), ((t : ℝ) * Real.pi) • K (t, Circle.exp s) =
      g (Circle.exp (s + (t : ℝ) * Real.pi)) - g (Circle.exp s) := fun t s => hsec _ s
  have hne : ∀ p, K p ≠ 0 := by
    rintro ⟨t, z⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have : t = 0 := Subtype.ext h0.symm
      rw [this, hK0]
      exact hV _
    · intro hz
      have h1 := hK t s
      rw [hz, smul_zero] at h1
      have h2 := hg (sub_eq_zero.1 h1.symm)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have h3 : (t : ℝ) * Real.pi = m * (2 * Real.pi) := by linarith
      have hpi := Real.pi_pos
      have h4 : (0 : ℝ) < m := by
        by_contra hneg
        have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (by positivity)
        have : 0 < (t : ℝ) * Real.pi := by positivity
        linarith
      have h5 : (1 : ℝ) ≤ m := by
        have h7 : (0 : ℤ) < m := by exact_mod_cast h4
        have h8 : (1 : ℤ) ≤ m := by omega
        exact_mod_cast h8
      have h6 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith
  have hanti : ∀ z, K (1, -z) = -K (1, z) := by
    intro z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have hexp : Circle.exp (s + Real.pi) = -Circle.exp s := by
      rw [Circle.exp_add]
      have h1 : Circle.exp Real.pi = -1 := by
        apply Circle.ext
        simp [Circle.coe_exp]
      rw [h1, mul_neg, mul_one]
    have h1 := hK 1 s
    have h2 := hK 1 (s + Real.pi)
    simp only [Set.Icc.coe_one, one_mul] at h1 h2
    rw [hexp] at h1 h2
    rw [add_assoc, ← two_mul, Circle.exp_add_two_pi] at h2
    have h3 : Real.pi • (K (1, -Circle.exp s) + K (1, Circle.exp s)) = 0 := by
      rw [smul_add, h1, h2]
      ring
    rcases smul_eq_zero.1 h3 with h | h
    · exact absurd h Real.pi_ne_zero
    · exact eq_neg_of_add_eq_zero_left h
  let h₁ : C(Circle, ℂ) := ⟨fun z => K (1, z), hKc.comp (by fun_prop)⟩
  have hom := Circle.unitDirection_homotopic ⟨K, hKc⟩ hne V h₁ hV (fun z => hne (1, z)) hK0
    (fun z => rfl)
  rw [Circle.degree_eq_of_homotopic hom]
  refine Circle.odd_degree_of_antipodal _ fun z => ?_
  apply Circle.ext
  rw [Circle.coe_neg, Circle.coe_unitDirection, Circle.coe_unitDirection]
  show K (1, -z) / ((‖K (1, -z)‖ : ℝ) : ℂ) = -(K (1, z) / ((‖K (1, z)‖ : ℝ) : ℂ))
  rw [hanti, norm_neg, neg_div]

end Circle

namespace FundamentalGroup

/-- The isomorphism of fundamental groups given by a homotopy equivalence is the induced map. -/
theorem mulEquivOfHomotopyEquiv_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (g : FundamentalGroup X x) :
    mulEquivOfHomotopyEquiv e x g = FundamentalGroup.map e.toFun x g := by
  induction g using Quotient.inductionOn with
  | _ γ => rfl

/-- A homotopy equivalence induces a bijection of fundamental groups. -/
theorem map_bijective_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  have h : ⇑(FundamentalGroup.map e.toFun x) = ⇑(mulEquivOfHomotopyEquiv e x) := by
    funext g
    exact (mulEquivOfHomotopyEquiv_apply e x g).symm
  rw [h]
  exact (mulEquivOfHomotopyEquiv e x).bijective

/-- A free loop through the base point is represented by an element of the fundamental group. -/
theorem exists_representsLoop_of_eq {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : C(Circle, X))
    (h : γ 1 = x₀) : ∃ g : FundamentalGroup X x₀, RepresentsLoop g γ := by
  subst h
  exact ⟨circleClass γ, representsLoop_circleClass γ⟩

end FundamentalGroup

namespace Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [HasGlobalChart H M]

omit [IsManifold I 1 M] [HasGlobalChart H M] in
/-- The vector part of a nonzero tangent vector, as a vector of the model vector space. -/
def vector (v : PuncturedTangentBundle I M) : E := v.1.2

omit [IsManifold I 1 M] [HasGlobalChart H M] in
/-- The vector part of a nonzero tangent vector is nonzero. -/
theorem vector_ne_zero (v : PuncturedTangentBundle I M) : vector v ≠ 0 := v.2

/-- On a manifold with a global chart, the vector part of a nonzero tangent vector depends
continuously on it. -/
theorem continuous_vector : Continuous (vector : PuncturedTangentBundle I M → E) :=
  (continuous_snd.comp continuous_tangentBundle_toProd).comp continuous_subtype_val

/-- On a manifold with a global chart, a nonzero tangent vector depends continuously on its foot
point and its vector part. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → M} {w : X → E}
    (hf : Continuous f) (hw : Continuous w) (h0 : ∀ x, w x ≠ 0) :
    Continuous fun x => (⟨⟨f x, w x⟩, h0 x⟩ : PuncturedTangentBundle I M) :=
  (continuous_tangentBundle_mk.comp (hf.prodMk hw)).subtype_mk _

variable (I M) in
/-- The constant nonvanishing vector field `w` on a manifold with a global chart, as a section of
the bundle of nonzero tangent vectors. -/
def constSection (w : E) (hw : w ≠ 0) : C(M, PuncturedTangentBundle I M) :=
  ⟨fun x => ⟨⟨x, w⟩, hw⟩, continuous_mk continuous_id continuous_const fun _ => hw⟩

/-- The constant vector field is a section of the projection. -/
theorem proj_comp_constSection (w : E) (hw : w ≠ 0) :
    (proj (I := I) (M := M)).comp (constSection I M w hw) = ContinuousMap.id M :=
  rfl

/-- On a manifold with a global chart, the projection of the bundle of nonzero tangent vectors is
onto on fundamental groups. -/
theorem map_proj_surjective (v₀ : PuncturedTangentBundle I M) :
    Function.Surjective (FundamentalGroup.map (proj (I := I) (M := M)) v₀) :=
  FundamentalGroup.map_surjective_of_comp_eq_id proj (constSection I M v₀.1.2 v₀.2)
    (proj_comp_constSection _ _) (proj v₀)

end Manifold.PuncturedTangentBundle

namespace Manifold.PuncturedTangentBundle

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ ℂ H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [HasGlobalChart H M]

variable (I M) in
/-- The direction of a nonzero tangent vector `(x, w)` of a surface with a global chart in the
complex plane: the point `w / ‖w‖` of the unit circle. -/
def direction : C(PuncturedTangentBundle I M, Circle) :=
  Circle.unitDirection ⟨vector, continuous_vector⟩ vector_ne_zero

/-- The direction of `(x, w)` is `w / ‖w‖`. -/
theorem coe_direction (v : PuncturedTangentBundle I M) :
    (direction I M v : ℂ) = vector v / ‖vector v‖ :=
  rfl

/-- The direction of the opposite vector is the opposite direction. -/
theorem direction_neg {x : M} {w : ℂ} (hw : w ≠ 0) (hw' : -w ≠ 0) :
    direction I M ⟨⟨x, -w⟩, hw'⟩ = -direction I M ⟨⟨x, w⟩, hw⟩ := by
  apply Circle.ext
  rw [Circle.coe_neg, coe_direction, coe_direction]
  show -w / ((‖-w‖ : ℝ) : ℂ) = -(w / ((‖w‖ : ℝ) : ℂ))
  rw [norm_neg, neg_div]

/-! ### Deformation onto the unit vectors -/

variable (I M) in
/-- The unit vectors of a surface with a global chart in the complex plane: the pair `(x, z)` of
a point and a unit complex number is sent to the tangent vector `z` at `x`. -/
def unitVector : C(M × Circle, PuncturedTangentBundle I M) :=
  ⟨fun p => ⟨⟨p.1, (p.2 : ℂ)⟩, Circle.coe_ne_zero p.2⟩,
    continuous_mk continuous_fst (continuous_subtype_val.comp continuous_snd) _⟩

variable (I M) in
/-- The foot point and the direction of a nonzero tangent vector. -/
def projDirection : C(PuncturedTangentBundle I M, M × Circle) :=
  ⟨fun v => (proj v, direction I M v), proj.continuous.prodMk (direction I M).continuous⟩

/-- The unit vector `z` at `x` has foot point `x` and direction `z`. -/
theorem projDirection_unitVector (p : M × Circle) :
    projDirection I M (unitVector I M p) = p := by
  refine Prod.ext rfl (Circle.ext ?_)
  show (direction I M (unitVector I M p) : ℂ) = p.2
  rw [coe_direction]
  show (p.2 : ℂ) / ((‖(p.2 : ℂ)‖ : ℝ) : ℂ) = p.2
  rw [Circle.norm_coe]
  simp

/-- The positive factor by which the vector part is rescaled along the deformation of the
nonzero tangent vectors onto the unit vectors. -/
theorem rescale_pos (t : unitInterval) {w : ℂ} (hw : w ≠ 0) :
    0 < (t : ℝ) + (1 - (t : ℝ)) / ‖w‖ := by
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h2 := t.2.1
  have h3 := t.2.2
  rcases eq_or_lt_of_le h2 with h | h
  · rw [← h]
    simp only [zero_add, sub_zero]
    positivity
  · have : 0 ≤ (1 - (t : ℝ)) / ‖w‖ := div_nonneg (by linarith) h1.le
    linarith

/-- The vector part `(t + (1 - t) / ‖w‖) w` at time `t` of the deformation of the nonzero vector
`w` onto the unit vector `w / ‖w‖` is nonzero. -/
theorem rescale_ne_zero (t : unitInterval) {w : ℂ} (hw : w ≠ 0) :
    (((t : ℝ) + (1 - (t : ℝ)) / ‖w‖ : ℝ) : ℂ) * w ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (rescale_pos t hw).ne') hw

variable (I M) in
/-- The deformation of the nonzero tangent vectors onto the unit vectors: at time `t` the vector
`(x, w)` is moved to `(x, (t + (1 - t) / ‖w‖) w)`. -/
def rescaleDeformation :
    C(unitInterval × PuncturedTangentBundle I M, PuncturedTangentBundle I M) where
  toFun p := ⟨⟨proj p.2,
    (((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖vector p.2‖ : ℝ) : ℂ) * vector p.2⟩,
    rescale_ne_zero p.1 (vector_ne_zero p.2)⟩
  continuous_toFun := by
    refine continuous_mk ?_ ?_ _
    · exact proj.continuous.comp continuous_snd
    · have h1 : Continuous fun p : unitInterval × PuncturedTangentBundle I M =>
          vector p.2 := continuous_vector.comp continuous_snd
      have h2 : Continuous fun p : unitInterval × PuncturedTangentBundle I M =>
          (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      refine (Complex.continuous_ofReal.comp ?_).mul h1
      exact h2.add ((continuous_const.sub h2).div h1.norm
        fun p => (norm_pos_iff.2 (vector_ne_zero p.2)).ne')

variable (I M) in
/-- The deformation onto the unit vectors, as a homotopy from the retraction to the identity. -/
def rescaleHomotopy : ContinuousMap.Homotopy ((unitVector I M).comp (projDirection I M))
    (ContinuousMap.id (PuncturedTangentBundle I M)) where
  toContinuousMap := rescaleDeformation I M
  map_zero_left v := by
    apply Subtype.ext
    show (⟨proj v, (((0 : ℝ) + (1 - (0 : ℝ)) / ‖vector v‖ : ℝ) : ℂ) * vector v⟩ :
      TangentBundle I M) = ⟨proj v, ((direction I M v : Circle) : ℂ)⟩
    rw [coe_direction]
    congr 1
    simp
    field_simp
  map_one_left v := by
    apply Subtype.ext
    have h2 : (((1 : ℝ) + (1 - (1 : ℝ)) / ‖vector v‖ : ℝ) : ℂ) * vector v = vector v := by simp
    exact congrArg (fun b : ℂ => (⟨proj v, b⟩ : TangentBundle I M)) h2

variable (I M) in
/-- On a surface with a global chart in the complex plane, the bundle of nonzero tangent vectors
is homotopy equivalent to the product of the surface with the circle, by the foot point and the
direction; a homotopy inverse sends `(x, z)` to the unit vector `z` at `x`. -/
def projDirectionHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (PuncturedTangentBundle I M) (M × Circle) where
  toFun := projDirection I M
  invFun := unitVector I M
  left_inv := ⟨rescaleHomotopy I M⟩
  right_inv := by
    have h : (projDirection I M).comp (unitVector I M) = ContinuousMap.id (M × Circle) := by
      ext1 p
      exact projDirection_unitVector p
    rw [h]

/-- On a surface with a global chart in the complex plane, the pair of the foot point and the
direction is injective on fundamental groups. -/
theorem map_projDirection_injective (v₀ : PuncturedTangentBundle I M) :
    Function.Injective (FundamentalGroup.map (projDirection I M) v₀) :=
  (FundamentalGroup.map_bijective_of_homotopyEquiv (projDirectionHomotopyEquiv I M) v₀).1

/-- On a surface with a global chart in the complex plane, a class of loops of nonzero tangent
vectors is trivial as soon as its foot points and its directions form trivial classes. -/
theorem eq_one_of_map_proj_of_map_direction {v₀ : PuncturedTangentBundle I M}
    {g : FundamentalGroup (PuncturedTangentBundle I M) v₀}
    (h1 : FundamentalGroup.map proj v₀ g = 1)
    (h2 : FundamentalGroup.map (direction I M) v₀ g = 1) : g = 1 := by
  have h3 : ∀ g : FundamentalGroup (PuncturedTangentBundle I M) v₀,
      FundamentalGroup.prodMulEquiv (proj v₀) (direction I M v₀)
        (FundamentalGroup.map (projDirection I M) v₀ g) =
      (FundamentalGroup.map proj v₀ g, FundamentalGroup.map (direction I M) v₀ g) := by
    intro g
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  have h4 : FundamentalGroup.prodMulEquiv (proj v₀) (direction I M v₀)
      (FundamentalGroup.map (projDirection I M) v₀ g) =
      FundamentalGroup.prodMulEquiv (proj v₀) (direction I M v₀)
        (FundamentalGroup.map (projDirection I M) v₀ 1) := by
    rw [h3, h3, h1, h2, map_one, map_one]
  exact map_projDirection_injective v₀
    ((FundamentalGroup.prodMulEquiv (proj v₀) (direction I M v₀)).injective h4)

/-- On a path-connected surface with a global chart in the complex plane, the bundle of nonzero
tangent vectors is path-connected: the punctured plane of the vectors at a point is. -/
theorem pathConnectedSpace [PathConnectedSpace M] :
    PathConnectedSpace (PuncturedTangentBundle I M) := by
  have h1 : PathConnectedSpace ({0}ᶜ : Set ℂ) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0)
  let f : M × ({0}ᶜ : Set ℂ) → PuncturedTangentBundle I M := fun p => ⟨⟨p.1, (p.2 : ℂ)⟩, p.2.2⟩
  have hf : Continuous f :=
    continuous_mk continuous_fst (continuous_subtype_val.comp continuous_snd) _
  exact Function.Surjective.pathConnectedSpace (fun v => ⟨(v.1.1, ⟨v.1.2, v.2⟩), rfl⟩) hf

/-! ### Simple closed curves -/

omit [IsManifold I 1 M] in
/-- On a manifold with a global chart, the coordinate of a differentiable curve has the velocity
of the curve as its derivative. -/
theorem hasDerivAt_extChartAt_comp {f : ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f s) (x₀ : M) :
    HasDerivAt (fun t => extChartAt I x₀ (f t)) (mfderiv 𝓘(ℝ, ℝ) I f s (1 : ℝ)) s := by
  have h1 := hf.hasMFDerivAt.2
  have h2 : writtenInExtChartAt 𝓘(ℝ, ℝ) I s f = fun t => extChartAt I x₀ (f t) := by
    funext t
    simp only [writtenInExtChartAt, extChartAt, HasGlobalChart.chartAt_eq (f s) x₀]
    rfl
  have h3 : Set.range 𝓘(ℝ, ℝ) = Set.univ := by simp
  have h4 : extChartAt 𝓘(ℝ, ℝ) s s = s := rfl
  rw [h2, h3, h4] at h1
  set L : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ) I f s with hL
  have h5 : HasFDerivAt (fun t => extChartAt I x₀ (f t)) L s := hasFDerivWithinAt_univ.1 h1
  exact h5.hasDerivAt

/-- The rotation number of a simple closed curve of a surface with a global chart in the complex
plane is odd. -/
theorem odd_degree_direction_comp_tangentLift (γ : Circle → M) (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    Odd (Circle.degree ((direction I M).comp (tangentLift γ hγ hreg))) := by
  have hsrc : ∀ x : M, x ∈ (extChartAt I (γ 1)).source := fun x => by
    rw [extChartAt_source, HasGlobalChart.chartAt_source]
    trivial
  refine Circle.odd_degree_unitDirection_of_hasDerivAt
    (g := fun z => extChartAt I (γ 1) (γ z))
    (fun a b hab => hinj ((extChartAt I (γ 1)).injOn (hsrc _) (hsrc _) hab))
    ((⟨vector, continuous_vector⟩ : C(PuncturedTangentBundle I M, ℂ)).comp
      (tangentLift γ hγ hreg)) (fun z => vector_ne_zero _) fun s => ?_
  have h1 := hasDerivAt_extChartAt_comp (I := I) (f := fun t : ℝ => γ (Circle.exp t)) (s := s)
    (hγ.mdifferentiableAt (by simp)) (γ 1)
  have h2 : vector (tangentLift γ hγ hreg (Circle.exp s)) =
      mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) s (1 : ℝ) :=
    mfderiv_circle_mul_exp γ (hγ.of_le (by simp)) s
  have h3 : HasDerivAt (fun t : ℝ => extChartAt I (γ 1) (γ (Circle.exp t)))
      (vector (tangentLift γ hγ hreg (Circle.exp s))) s := by
    rw [h2]
    exact h1
  exact h3

/-- On a surface with a global chart in the complex plane, the mod 2 winding number of the
direction of nonzero tangent vectors is `-1` on every element that represents the tangent lift of
a simple closed curve. -/
theorem windingSign_direction_of_representsLoop_tangentLift {v₀ : PuncturedTangentBundle I M}
    {γ : Circle → M} (hinj : Function.Injective γ)
    {hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t)}
    {hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0}
    {g : FundamentalGroup (PuncturedTangentBundle I M) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) :
    FundamentalGroup.windingSign (direction I M) v₀ g = -1 := by
  rw [FundamentalGroup.windingSign_of_representsLoop _ hg]
  exact (odd_degree_direction_comp_tangentLift γ hinj hγ hreg).neg_one_zpow

/-! ### The plane -/

/-- The direction map of the plane is injective on fundamental groups: the plane is simply
connected, so a class of loops of nonzero tangent vectors is determined by its directions. -/
theorem map_direction_injective (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) :
    Function.Injective (FundamentalGroup.map (direction 𝓘(ℝ, ℂ) ℂ) v₀) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => eq_one_of_map_proj_of_map_direction ?_ hg
  generalize FundamentalGroup.map proj v₀ g = a
  induction a using Quotient.inductionOn with
  | _ γ => exact Quotient.sound (SimplyConnectedSpace.paths_homotopic γ (Path.refl _))

/-- The tangent lift of the round circle `z ↦ c + a z` of the plane has the vector `a z i` at
the point `z` of the circle. -/
theorem vector_tangentLift_circleAffine (c : ℂ) {a : ℂ} (ha : a ≠ 0) (z : Circle) :
    vector (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => c + a * (z : ℂ))
      (contMDiff_circleAffine c a) (mfderiv_circleAffine_ne_zero c ha) z) =
      a * (z : ℂ) * Complex.I :=
  mfderiv_circleAffine c a z

/-- The direction of the velocity of the round circle `z ↦ c + a z` winds once around the
circle: the rotation number of a round circle is `1`. -/
theorem degree_direction_comp_tangentLift_circleAffine (c : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Circle.degree ((direction 𝓘(ℝ, ℂ) ℂ).comp
      (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => c + a * (z : ℂ))
        (contMDiff_circleAffine c a) (mfderiv_circleAffine_ne_zero c ha))) = 1 := by
  refine Circle.degree_eq_one_of_eq_mul_const
    (direction 𝓘(ℝ, ℂ) ℂ (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => c + a * (z : ℂ))
      (contMDiff_circleAffine c a) (mfderiv_circleAffine_ne_zero c ha) 1)) fun z => ?_
  apply Circle.ext
  rw [Circle.coe_mul]
  show (direction 𝓘(ℝ, ℂ) ℂ _ : ℂ) = (z : ℂ) * (direction 𝓘(ℝ, ℂ) ℂ _ : ℂ)
  rw [coe_direction, coe_direction, vector_tangentLift_circleAffine c ha,
    vector_tangentLift_circleAffine c ha]
  simp only [norm_mul, Circle.norm_coe, Complex.norm_I, mul_one, Circle.coe_one]
  ring

/-! ### The punctured plane -/

/-- The direction `u / ‖u‖` of a nonzero complex number, as a map from the punctured plane to
the unit circle. -/
def unitsDirection : C(ℂˣ, Circle) :=
  Circle.unitDirection ⟨fun u => (u : ℂ), Units.continuous_val⟩ fun u => u.ne_zero

/-- The punctured plane `ℂˣ` is connected. -/
theorem connectedSpace_units_complex : ConnectedSpace ℂˣ := by
  have h1 : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
  have h2 : ConnectedSpace {z : ℂ // z ≠ 0} := isConnected_iff_connectedSpace.1 h1
  exact (unitsHomeomorphNeZero (G₀ := ℂ)).symm.surjective.connectedSpace
    (unitsHomeomorphNeZero (G₀ := ℂ)).symm.continuous

/-- The unit circle, as a loop in the punctured plane. -/
def unitsCircle : C(Circle, ℂˣ) :=
  ⟨fun z => Circle.toUnits z, Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val⟩

/-- The direction of a point of the unit circle is the point itself. -/
theorem unitsDirection_unitsCircle (z : Circle) : unitsDirection (unitsCircle z) = z := by
  apply Circle.ext
  show (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) = z
  rw [Circle.norm_coe]
  simp

/-- The class of the unit circle in the fundamental group of the punctured plane has mod 2
winding number `-1` around the origin. -/
theorem windingSign_unitsDirection_circleClass :
    FundamentalGroup.windingSign unitsDirection (unitsCircle 1)
      (FundamentalGroup.circleClass unitsCircle) = -1 := by
  rw [FundamentalGroup.windingSign_of_representsLoop unitsDirection
    (FundamentalGroup.representsLoop_circleClass unitsCircle)]
  have h : unitsDirection.comp unitsCircle = ContinuousMap.id Circle := by
    ext z
    exact congrArg _ (unitsDirection_unitsCircle z)
  rw [h, Circle.degree_id]
  rfl

/-- The nonzero tangent vector `1` at the point `1` of the punctured plane. -/
def unitsBase : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ :=
  ⟨⟨unitsCircle 1, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩

/-- The circle with centre the origin through the nonzero complex number `u`, as the loop
`z ↦ u z` in the punctured plane. -/
def unitsCircleThrough (u : ℂˣ) : C(Circle, ℂˣ) :=
  ⟨fun z => u * unitsCircle z, continuous_const.mul unitsCircle.continuous⟩

/-- The circle through `u` passes through `u` at the point `1`. -/
theorem unitsCircleThrough_one (u : ℂˣ) : unitsCircleThrough u 1 = u := by
  show u * Circle.toUnits 1 = u
  rw [map_one, mul_one]

/-- The direction of the point `u z` of the circle through `u` is `z` times the direction of
`u`. -/
theorem unitsDirection_unitsCircleThrough (u : ℂˣ) (z : Circle) :
    unitsDirection (unitsCircleThrough u z) = z * unitsDirection u := by
  apply Circle.ext
  rw [Circle.coe_mul]
  show (u : ℂ) * (z : ℂ) / ((‖(u : ℂ) * (z : ℂ)‖ : ℝ) : ℂ) =
    (z : ℂ) * ((u : ℂ) / ((‖(u : ℂ)‖ : ℝ) : ℂ))
  rw [norm_mul, Circle.norm_coe, mul_one]
  ring

/-- The deformation of the punctured plane onto the unit circle: at time `t` the point `u` is
moved to `(t + (1 - t) / ‖u‖) u`. -/
def unitsDeformation : C(unitInterval × ℂˣ, ℂˣ) where
  toFun p := Units.mk0 ((((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ : ℝ) : ℂ) * (p.2 : ℂ))
    (rescale_ne_zero p.1 p.2.ne_zero)
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    have h1 : Continuous fun p : unitInterval × ℂˣ => (p.2 : ℂ) :=
      Units.continuous_val.comp continuous_snd
    have h2 : Continuous fun p : unitInterval × ℂˣ => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine (Complex.continuous_ofReal.comp ?_).mul h1
    exact h2.add ((continuous_const.sub h2).div h1.norm
      fun p => (norm_pos_iff.2 p.2.ne_zero).ne')

/-- The deformation of the punctured plane onto the unit circle, as a homotopy from the
retraction `u ↦ u / ‖u‖` to the identity. -/
def unitsHomotopy : ContinuousMap.Homotopy (unitsCircle.comp unitsDirection)
    (ContinuousMap.id ℂˣ) where
  toContinuousMap := unitsDeformation
  map_zero_left u := by
    apply Units.ext
    show (((0 : ℝ) + (1 - (0 : ℝ)) / ‖(u : ℂ)‖ : ℝ) : ℂ) * (u : ℂ) =
      (u : ℂ) / ((‖(u : ℂ)‖ : ℝ) : ℂ)
    simp
    field_simp
  map_one_left u := by
    apply Units.ext
    show (((1 : ℝ) + (1 - (1 : ℝ)) / ‖(u : ℂ)‖ : ℝ) : ℂ) * (u : ℂ) = u
    simp

/-- The direction map from the punctured plane to the unit circle is a homotopy equivalence,
with the inclusion of the unit circle as a homotopy inverse. -/
def unitsDirectionHomotopyEquiv : ContinuousMap.HomotopyEquiv ℂˣ Circle where
  toFun := unitsDirection
  invFun := unitsCircle
  left_inv := ⟨unitsHomotopy⟩
  right_inv := by
    have h : unitsDirection.comp unitsCircle = ContinuousMap.id Circle := by
      ext1 z
      exact unitsDirection_unitsCircle z
    rw [h]

/-- The direction map of the punctured plane is injective on fundamental groups. -/
theorem map_unitsDirection_injective (u : ℂˣ) :
    Function.Injective (FundamentalGroup.map unitsDirection u) :=
  (FundamentalGroup.map_bijective_of_homotopyEquiv unitsDirectionHomotopyEquiv u).1

/-- The fundamental group of the punctured plane at `u` has an element of winding number `1`
around the origin: the class of the circle through `u`. -/
theorem exists_fundamentalGroupEquiv_map_unitsDirection (u : ℂˣ) :
    ∃ c : FundamentalGroup ℂˣ u, Circle.fundamentalGroupEquiv (unitsDirection u)
      (FundamentalGroup.map unitsDirection u c) = Multiplicative.ofAdd 1 := by
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_representsLoop_of_eq (unitsCircleThrough u)
    (unitsCircleThrough_one u)
  refine ⟨c, ?_⟩
  rw [(Circle.representsLoop_iff _ _).1 (hc.map unitsDirection),
    Circle.degree_eq_one_of_eq_mul_const (unitsDirection u) (unitsDirection_unitsCircleThrough u)]

/-- Some element of the fundamental group of the punctured plane has mod 2 winding number `-1`
around the origin. -/
theorem exists_windingSign_unitsDirection_eq_neg_one (u : ℂˣ) :
    ∃ c : FundamentalGroup ℂˣ u, FundamentalGroup.windingSign unitsDirection u c = -1 := by
  obtain ⟨c, hc⟩ := exists_fundamentalGroupEquiv_map_unitsDirection u
  refine ⟨c, ?_⟩
  rw [FundamentalGroup.windingSign_apply, hc]
  rfl

/-- The punctured plane has two mod 2 classes: a homomorphism from its fundamental group to
`{1, -1}` is trivial or is the mod 2 winding number around the origin. -/
theorem eq_one_or_eq_windingSign_unitsDirection {u : ℂˣ} (α : FundamentalGroup ℂˣ u →* ℤˣ) :
    α = 1 ∨ α = FundamentalGroup.windingSign unitsDirection u := by
  obtain ⟨c, hc⟩ := exists_fundamentalGroupEquiv_map_unitsDirection u
  have key : ∀ γ : FundamentalGroup ℂˣ u, γ = c ^ Multiplicative.toAdd
      (Circle.fundamentalGroupEquiv (unitsDirection u)
        (FundamentalGroup.map unitsDirection u γ)) := by
    intro γ
    apply map_unitsDirection_injective u
    apply (Circle.fundamentalGroupEquiv (unitsDirection u)).injective
    rw [map_zpow, map_zpow, hc, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rcases Int.units_eq_one_or (α c) with h | h
  · refine Or.inl (MonoidHom.ext fun γ => ?_)
    rw [key γ, map_zpow, h, one_zpow, MonoidHom.one_apply]
  · refine Or.inr (MonoidHom.ext fun γ => ?_)
    rw [FundamentalGroup.windingSign_apply]
    conv_lhs => rw [key γ]
    rw [map_zpow, h]

/-- In the bundle of nonzero tangent vectors of the punctured plane there is a loop whose
projection winds an odd number of times around the origin. -/
theorem exists_windingSign_unitsDirection_map_proj :
    ∃ g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) unitsBase,
      FundamentalGroup.windingSign unitsDirection (proj unitsBase)
        (FundamentalGroup.map proj unitsBase g) = -1 := by
  obtain ⟨g, hg⟩ := map_proj_surjective unitsBase (FundamentalGroup.circleClass unitsCircle)
  exact ⟨g, by rw [hg]; exact windingSign_unitsDirection_circleClass⟩

/-- The circles of the punctured plane around the origin are simple closed curves. -/
theorem unitsCircleThrough_injective (u : ℂˣ) : Function.Injective (unitsCircleThrough u) := by
  intro a b hab
  have h1 : u * Circle.toUnits a = u * Circle.toUnits b := hab
  exact Circle.ext (congrArg (fun w : ℂˣ => (w : ℂ)) (mul_left_cancel h1))

/-- The derivative of the coordinate of `t ↦ u exp (i t)` at `s` is `u exp (i s) i`. -/
theorem hasDerivAt_unitsCircleThrough (u : ℂˣ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ((unitsCircleThrough u (Circle.exp t) : ℂˣ) : ℂ))
      ((u : ℂ) * (Circle.exp s : ℂ) * Complex.I) s := by
  have h := hasDerivAt_circleAffine_exp 0 (u : ℂ) s
  have h1 : (fun t : ℝ => ((unitsCircleThrough u (Circle.exp t) : ℂˣ) : ℂ)) =
      fun t : ℝ => 0 + (u : ℂ) * (Circle.exp t : ℂ) := by
    funext t
    rw [zero_add]
    rfl
  rw [h1]
  exact h

/-- The periodic curve `t ↦ u exp (i t)` of the punctured plane is smooth. -/
theorem contMDiff_unitsCircleThrough (u : ℂˣ) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun t : ℝ => unitsCircleThrough u (Circle.exp t) := by
  apply contMDiff_units_of_contDiff
  have h1 : (fun t : ℝ => ((unitsCircleThrough u (Circle.exp t) : ℂˣ) : ℂ)) =
      fun t : ℝ => 0 + (u : ℂ) * (Circle.exp t : ℂ) := by
    funext t
    rw [zero_add]
    rfl
  rw [h1]
  exact contMDiff_iff_contDiff.1 (contMDiff_circleAffine 0 (u : ℂ))

/-- The velocity at time `s` of the circle `t ↦ u exp (i t)` of the punctured plane is
`u exp (i s) i`. -/
theorem mfderiv_unitsCircleThrough (u : ℂˣ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => unitsCircleThrough u (Circle.exp t)) s (1 : ℝ) =
      (u : ℂ) * (Circle.exp s : ℂ) * Complex.I :=
  mfderiv_units_of_hasDerivAt
    (((contMDiff_unitsCircleThrough u (n := 1)).mdifferentiable one_ne_zero) s)
    (hasDerivAt_unitsCircleThrough u s)

/-- The circles of the punctured plane around the origin are regular curves. -/
theorem mfderiv_unitsCircleThrough_ne_zero (u : ℂˣ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => unitsCircleThrough u (Circle.exp t)) s ≠ 0 := by
  intro h
  have h1 := mfderiv_unitsCircleThrough u s
  rw [h] at h1
  exact mul_ne_zero (mul_ne_zero u.ne_zero (Circle.coe_ne_zero _)) Complex.I_ne_zero h1.symm

/-- The tangent lift of the circle `z ↦ u z` of the punctured plane has the vector `u z i` at
the point `z` of the circle. -/
theorem vector_tangentLift_unitsCircleThrough (u : ℂˣ) (z : Circle) :
    vector (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) z) =
      (u : ℂ) * (z : ℂ) * Complex.I := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  exact (mfderiv_circle_mul_exp (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u)
    (contMDiff_unitsCircleThrough u) s).trans (mfderiv_unitsCircleThrough u s)

/-- The direction of the velocity of the circle `z ↦ u z` of the punctured plane winds once
around the circle. -/
theorem degree_direction_comp_tangentLift_unitsCircleThrough (u : ℂˣ) :
    Circle.degree ((direction 𝓘(ℝ, ℂ) ℂˣ).comp
      (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u)
        (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u))) = 1 := by
  refine Circle.degree_eq_one_of_eq_mul_const
    (direction 𝓘(ℝ, ℂ) ℂˣ (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) 1)) fun z => ?_
  apply Circle.ext
  rw [Circle.coe_mul]
  show (direction 𝓘(ℝ, ℂ) ℂˣ _ : ℂ) = (z : ℂ) * (direction 𝓘(ℝ, ℂ) ℂˣ _ : ℂ)
  rw [coe_direction, coe_direction, vector_tangentLift_unitsCircleThrough u,
    vector_tangentLift_unitsCircleThrough u]
  simp only [norm_mul, Circle.norm_coe, Complex.norm_I, mul_one, Circle.coe_one]
  ring

end Manifold.PuncturedTangentBundle
