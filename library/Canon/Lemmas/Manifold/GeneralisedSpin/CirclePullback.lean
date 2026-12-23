/-
Pull-backs of generalised spin structures by the double cover of the circle and by reflections.
-/
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.CircleSpinCount
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Pull-backs along the double cover of the circle, and along reflections

A frame of the circle can be slid to the unit tangent vector, so a pull-back of generalised spin
structures by a map of the circle that acts on points as `z ↦ z ^ n` raises the value on the
tangent loop to the power `n`.  The double cover `z ↦ z ^ 2` preserves orientation, so it is such
a map, with `n = 2`.  A map that reverses orientation at the base point of some frame pulls
nothing back.

## Main statements

* `Manifold.GeneralisedSpinStructure.apply_circleClass_of_isPullback`: the value of a pull-back
  by a map of degree `n` of the circle.
* `Manifold.preserves_circleDouble`: the double cover preserves orientation.
* `Manifold.GeneralisedSpinStructure.not_isPullback_of_preservesAt_neg`: a map that reverses
  orientation at a frame pulls nothing back.
* `Manifold.GeneralisedSpinStructure.not_isPullback_reflection`: a reflection of Euclidean space
  pulls nothing back.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

/-- The double cover `z ↦ z ^ 2` of the unit circle of the plane. -/
def circleDouble (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  circlePoint (circleOfPoint x ^ 2)

/-- The double cover in terms of complex numbers of absolute value one. -/
theorem circleDouble_circlePoint (z : Circle) :
    circleDouble (circlePoint z) = circlePoint (z ^ 2) := by
  rw [circleDouble, circleOfPoint_circlePoint]

/-- The double cover of the circle sends `(a, b)` to `(a ^ 2 - b ^ 2, 2 a b)`, so it is smooth. -/
theorem contMDiff_circleDouble : ContMDiff (𝓡 1) (𝓡 1) ∞ circleDouble := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => !₂[v 0 * v 0 - v 1 * v 1, v 0 * v 1 + v 1 * v 0]
  have hP : ContDiff ℝ ∞ P := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · exact ((contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2)).sub
        ((contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2))
    · exact ((contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2)).add
        ((contDiff_piLp_apply 2).mul (contDiff_piLp_apply 2))
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x => P (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).1) :=
    hP.contMDiff.comp contMDiff_coe_sphere
  have he : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      P x.1 = (circleDouble x).1 := fun x => by
    rw [circleDouble, pow_two]
    ext i
    fin_cases i <;> rfl
  have hmem : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      P x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => he x ▸ (circleDouble x).2
  have hfun : circleDouble = fun x => ⟨P x.1, hmem x⟩ :=
    funext fun x => Subtype.ext (he x).symm
  rw [hfun]
  exact ContMDiff.codRestrict_sphere hf hmem

/-- The differential of the double cover carries the velocity at `z` to twice the velocity at
`z ^ 2`. -/
theorem mfderiv_circleDouble_circleVelocity (z : Circle) :
    (mfderiv (𝓡 1) (𝓡 1) circleDouble (circlePoint z) (circleVelocity z) :
        EuclideanSpace ℝ (Fin 1)) =
      (2 : ℝ) • (circleVelocity (z ^ 2) : EuclideanSpace ℝ (Fin 1)) := by
  let d : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hd0 : d 0 = 0 := map_zero d
  have hd1 : d 1 = (2 : ℝ) • (1 : ℝ) := rfl
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) d (0 : ℝ) d := d.hasFDerivAt.hasMFDerivAt
  have hγ : ∀ w : Circle, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
      (fun t : ℝ => circlePoint (w * Circle.exp t)) 0 := fun w =>
    ((contMDiff_circlePoint_mul_exp w).mdifferentiable (by simp)) 0
  have h0 : circlePoint (z * Circle.exp 0) = circlePoint z := by
    rw [Circle.exp_zero, mul_one]
  have hf : MDifferentiableAt (𝓡 1) (𝓡 1) circleDouble (circlePoint z) :=
    (contMDiff_circleDouble.mdifferentiable (by simp)) _
  have h1 := mfderiv_comp_of_eq (x := (0 : ℝ)) hf (hγ z) h0
  have h2 := mfderiv_comp_of_eq (x := (0 : ℝ)) (hγ (z ^ 2)) hd.mdifferentiableAt hd0
  rw [hd.mfderiv] at h2
  have heq : (circleDouble ∘ fun t : ℝ => circlePoint (z * Circle.exp t)) =
      (fun t : ℝ => circlePoint (z ^ 2 * Circle.exp t)) ∘ d := funext fun t => by
    rw [Function.comp_apply, circleDouble_circlePoint, mul_pow, Function.comp_apply,
      pow_two (Circle.exp t), ← Circle.exp_add, show d t = t + t from two_mul t]
  rw [heq, h2] at h1
  have key : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x = y →
      ∀ v : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 1) circleDouble x v : EuclideanSpace ℝ (Fin 1)) =
          mfderiv (𝓡 1) (𝓡 1) circleDouble y v := by
    rintro x y rfl v
    rfl
  refine (key _ _ h0 (circleVelocity z)).symm.trans ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans ?_)
  have hval : ∀ s : ℝ, s = 0 →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => circlePoint (z ^ 2 * Circle.exp t)) s (d 1) :
        EuclideanSpace ℝ (Fin 1)) =
          (2 : ℝ) • (circleVelocity (z ^ 2) : EuclideanSpace ℝ (Fin 1)) := by
    rintro s rfl
    rw [hd1]
    exact map_smul _ _ _
  exact hval _ hd0

/-- The double cover of the circle preserves orientation. -/
theorem preserves_circleDouble :
    (sphereOrientation 1).Preserves (sphereOrientation 1) circleDouble := by
  intro x
  obtain ⟨z, rfl⟩ : ∃ z, circlePoint z = x := ⟨circleOfPoint x, circlePoint_circleOfPoint x⟩
  obtain ⟨b, hb, hbv⟩ := isOrientedFrame_circleVelocity z
  obtain ⟨b', hb', hbv'⟩ := isOrientedFrame_circleVelocity (z ^ 2)
  have hv : ∀ i, b i = circleVelocity z := fun i =>
    (congrArg (fun t : TangentBundle (𝓡 1) _ => t.2) (hbv i)).symm
  have hv' : ∀ i, b' i = circleVelocity (z ^ 2) := fun i =>
    (congrArg (fun t : TangentBundle (𝓡 1) _ => t.2) (hbv' i)).symm
  let b'' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace (𝓡 1) (circlePoint (z ^ 2))) := b'.unitsSMul fun _ => Units.mk0 2 two_ne_zero
  have hor : b''.orientation = b'.orientation := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul]
    simp [Finset.prod_const, Basis.det_self]
  let A := b.equiv b'' (Equiv.refl _)
  have hA : ∀ v, A v = (mfderiv (𝓡 1) (𝓡 1) circleDouble (circlePoint z) v :
      EuclideanSpace ℝ (Fin 1)) := fun v => by
    refine congrArg (fun T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) => T v)
      (b.ext (f₁ := A.toLinearMap)
        (f₂ := (mfderiv (𝓡 1) (𝓡 1) circleDouble (circlePoint z)).toLinearMap) fun i => ?_)
    show A (b i) = mfderiv (𝓡 1) (𝓡 1) circleDouble (circlePoint z) (b i)
    rw [Basis.equiv_apply, hv i, Equiv.refl_apply, Basis.unitsSMul_apply, hv' i]
    exact (mfderiv_circleDouble_circleVelocity z).symm
  have hmap : b.map A = b'' := Basis.eq_of_apply_eq fun i => by
    rw [Basis.map_apply, Basis.equiv_apply, Equiv.refl_apply]
  have main : ∀ y (hy : circlePoint (z ^ 2) = y),
      ∃ A' : TangentSpace (𝓡 1) (circlePoint z) ≃ₗ[ℝ] TangentSpace (𝓡 1) y,
        (∀ v, A' v = (mfderiv (𝓡 1) (𝓡 1) circleDouble (circlePoint z) v :
          EuclideanSpace ℝ (Fin 1))) ∧
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡 1) y) (finCongr A'.finrank_eq)
          (_root_.Orientation.map _ A' ((sphereOrientation 1).toFun (circlePoint z))) =
            (sphereOrientation 1).toFun y := by
    rintro y rfl
    refine ⟨A, hA, ?_⟩
    rw [show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun _ => rfl]
    erw [_root_.Orientation.reindex_refl, Equiv.refl_apply]
    erw [← hb]
    exact (Basis.orientation_map b A).symm.trans (hmap ▸ hor.trans hb')
  exact main _ (circleDouble_circlePoint z).symm

namespace GeneralisedSpinStructure

attribute [local instance] connectedSpace_sphere

variable {G : Type*} [CommGroup G] {c : G}

/-- A pull-back by a map of the circle that sends the point of `z` to the point of `z ^ n` has
as value on the tangent loop the `n`-th power of that of the structure pulled back. -/
theorem apply_circleClass_of_isPullback {n : ℤ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf : ∀ z : Circle, f (circlePoint z) = circlePoint (z ^ n))
    {σ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) c}
    (h : IsPullback σ f σ') :
    σ.1 (FundamentalGroup.circleClass circleTangentLoop) =
      σ'.1 (FundamentalGroup.circleClass circleTangentLoop) ^ n := by
  obtain ⟨γ, hi, hv⟩ := h circleTangentLoop
  have : PathConnectedSpace (OrientedFrameBundle (sphereOrientation 1)) :=
    ⟨⟨circleTangentLoop 1⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop (circleTangentLoop 1) γ
  have hproj : circleFrameProj.comp γ = Circle.zpowMap n := ContinuousMap.ext fun z => by
    show circleOfPoint (γ z).1.1 = z ^ n
    rw [(hi z).1, circleTangentLoop_proj, hf, circleOfPoint_circlePoint]
  have hmap := (Circle.representsLoop_iff _ _).1 (hg'.map circleFrameProj)
  have hdeg : Circle.degree (Circle.zpowMap n) = n := by
    have he : (⟨fun z => ContinuousMap.id Circle z ^ n * ContinuousMap.id Circle z ^ (0 : ℤ),
        ((continuous_zpow n).comp (ContinuousMap.id Circle).continuous).mul
          ((continuous_zpow 0).comp (ContinuousMap.id Circle).continuous)⟩ : C(Circle, Circle)) =
        Circle.zpowMap n := ContinuousMap.ext fun z => by simp [Circle.zpowMap]
    rw [← he, Circle.degree_zpow_mul_zpow, Circle.degree_id, zero_mul, add_zero, mul_one]
  rw [hproj, hdeg] at hmap
  have hgen : g' = FundamentalGroup.circleClass circleTangentLoop ^ n := by
    refine (circleFrameGroupEquiv (circleTangentLoop 1)).injective ?_
    rw [map_zpow, circleFrameGroupEquiv_circleClass, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact hmap
  rw [hv _ g' (FundamentalGroup.representsLoop_circleClass _) hg', hgen, map_zpow]

/-- A pull-back by the double cover of the circle has as value on the tangent loop the square of
that of the structure pulled back. -/
theorem apply_circleClass_of_isPullback_circleDouble
    {σ σ' : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) c}
    (h : IsPullback σ circleDouble σ') :
    σ.1 (FundamentalGroup.circleClass circleTangentLoop) =
      σ'.1 (FundamentalGroup.circleClass circleTangentLoop) *
        σ'.1 (FundamentalGroup.circleClass circleTangentLoop) := by
  rw [apply_circleClass_of_isPullback (n := 2)
    (fun z => by rw [circleDouble_circlePoint]; rfl) h]
  exact zpow_two _

/-- A structure of the circle with a nontrivial value on the tangent loop is not its own
pull-back by the double cover. -/
theorem not_isPullback_circleDouble_self
    {σ : GeneralisedSpinStructure (sphereOrientation 1) (circleTangentLoop 1) c}
    (hσ : σ.1 (FundamentalGroup.circleClass circleTangentLoop) ≠ 1) :
    ¬ IsPullback σ circleDouble σ := fun h =>
  hσ (mul_eq_right.1 (apply_circleClass_of_isPullback_circleDouble h).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o : Orientation I M} {o' : Orientation I' M'} {p₀ : OrientedFrameBundle o}
  {p₀' : OrientedFrameBundle o'}

/-- A map that reverses orientation at the base point of a frame pulls no structure back. -/
theorem not_isPullback_of_preservesAt_neg {f : M → M'} (p : OrientedFrameBundle o)
    (hp : o.PreservesAt (-o') f p.1.1) (σ : GeneralisedSpinStructure o p₀ c)
    (σ' : GeneralisedSpinStructure o' p₀' c) : ¬ IsPullback σ f σ' := by
  intro h
  obtain ⟨γ, hi, -⟩ := h (ContinuousMap.const Circle p)
  obtain ⟨A, hA, ho⟩ := hp
  obtain ⟨b, hb, hbv⟩ := p.2
  obtain ⟨b', hb', hbv'⟩ := (γ 1).2
  have key : ∀ y (hy : y = f p.1.1) (b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I' y)),
      b'.orientation = o'.toFun y →
      (∀ i, (⟨y, b' i⟩ : TangentBundle I' M') = tangentMap I I' f (p.1.2 i)) → False := by
    rintro y rfl b' hb' hbv'
    have hmap : b.map A = b' := Basis.eq_of_apply_eq fun i => by
      have e := hbv' i
      rw [hbv i] at e
      rw [Basis.map_apply, hA]
      exact (congrArg (fun t : TangentBundle I' M' => (t.2 : E)) e).symm
    rw [show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun _ => rfl] at ho
    erw [_root_.Orientation.reindex_refl] at ho
    rw [← hb, ← Basis.orientation_map, hmap, hb'] at ho
    exact Module.Ray.ne_neg_self _ ho
  exact key _ (hi 1).1 b' hb' fun i => (hbv' i).symm.trans ((hi 1).2 i)

end GeneralisedSpinStructure

/-- A reflection of Euclidean space in a hyperplane pulls no generalised spin structure back. -/
theorem GeneralisedSpinStructure.not_isPullback_reflection {G : Type*} [CommGroup G] {c : G}
    {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0)
    {p₀ p₀' : OrientedFrameBundle (Orientation.euclidean n)}
    (σ : GeneralisedSpinStructure (Orientation.euclidean n) p₀ c)
    (σ' : GeneralisedSpinStructure (Orientation.euclidean n) p₀' c) :
    ¬ IsPullback σ ((Submodule.span ℝ {v})ᗮ.reflection) σ' :=
  GeneralisedSpinStructure.not_isPullback_of_preservesAt_neg p₀
    (Orientation.euclidean_reverses_reflection v hv p₀.1.1) σ σ'

end Manifold
