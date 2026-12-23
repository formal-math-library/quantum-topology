/-
Spin structures in charts: surfaces with a global chart in the complex plane, and coordinate discs.
-/
import Canon.Surface.SpinStructure
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.CharacterVariety.Character
import Canon.Lemmas.Skein.ChartCircle

/-!
# Spin structures in charts

On a surface with a global chart in the complex plane, such as the plane `ℂ` or the punctured
plane `ℂˣ`, the direction of a nonzero tangent vector is a map from the bundle of nonzero tangent
vectors to the unit circle.  Its mod 2 winding number is `-1` on the fibre circles, so it is a
spin structure.  On the plane it is the only one.

On every surface, the tangent lift of a curve bounding a coordinate disc is homotopic to a fibre
circle: shrink the curve to the centre of the disc and keep its velocity vectors.  Hence every
spin structure takes the value `-1` on it.

## Main results

* `Surface.exists_representsLoop_fibreCircle`: a fibre circle through `v` is represented by an
  element of the fundamental group at `v`.
* `Surface.map_proj_eq_one_of_representsLoop_fibreCircle`: the elements representing a fibre
  circle project to the trivial element of the fundamental group of the surface.
* `Surface.windingSign_direction_of_representsLoop_fibreCircle`: in a global chart, the mod 2
  winding number of the direction is `-1` on fibre circles.
* `Surface.isOrientable_of_hasGlobalChart`: a surface with a global chart is orientable.
* `Surface.SpinStructureB.exists_eq_mul_comp_proj`: in a global chart, two spin structures
  differ by the pull-back of a homomorphism from the fundamental group of the surface to
  `{1, -1}`.
* `Surface.eq_windingSign_direction_of_plane`: every spin structure on the plane is the mod 2
  winding number of the direction.
* `Surface.exists_homotopic_tangentLift_chartCircle_fibreCircle`: the tangent lift of the circle
  of a coordinate square is homotopic to a fibre circle.
* `Surface.SpinStructureB.apply_of_representsLoop_tangentLift_chartCircle`: every spin structure
  has the value `-1` on it.
-/

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Surface

open Manifold Manifold.PuncturedTangentBundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- The fibre circle through `v` passes through `v` at the point `1` of the circle. -/
theorem fibreCircle_one (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) : fibreCircle v e h 1 = v := by
  apply Subtype.ext
  show (⟨v.1.1, ((1 : Circle) : ℂ).re • v.1.2 + ((1 : Circle) : ℂ).im • e⟩ : TangentBundle I S) =
    v.1
  rw [Circle.coe_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]

/-- A fibre circle through `v` is represented by an element of the fundamental group at `v`. -/
theorem exists_representsLoop_fibreCircle (v : PuncturedTangentBundle I S)
    (e : TangentSpace I v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) :
    ∃ g : FundamentalGroup (PuncturedTangentBundle I S) v,
      FundamentalGroup.RepresentsLoop g (fibreCircle v e h) :=
  FundamentalGroup.exists_representsLoop_of_eq _ (fibreCircle_one v e h)

/-- The elements of the fundamental group that represent a fibre circle project to the trivial
element of the fundamental group of the surface. -/
theorem map_proj_eq_one_of_representsLoop_fibreCircle {v₀ v : PuncturedTangentBundle I S}
    {e : TangentSpace I v.1.1} {h : LinearIndependent ℝ ![v.1.2, e]}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) :
    FundamentalGroup.map proj v₀ g = 1 := by
  have h1 := hg.map proj
  have h2 : (proj (I := I) (M := S)).comp (fibreCircle v e h) =
      ContinuousMap.const Circle v.1.1 := by
    ext z
    rfl
  rw [h2] at h1
  exact ((FundamentalGroup.representsLoop_const_iff _).1 h1).2

end General

/-- A nonzero complex number `w` and `i w` are linearly independent over the reals. -/
theorem linearIndependent_mul_I {w : ℂ} (hw : w ≠ 0) :
    LinearIndependent ℝ ![w, Complex.I * w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : ((a : ℂ) + (b : ℂ) * Complex.I) * w = 0 := by
    have h2 : a • w + b • (Complex.I * w) = ((a : ℂ) + (b : ℂ) * Complex.I) * w := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [← h2]
    exact hab
  have h3 : (a : ℂ) + (b : ℂ) * Complex.I = 0 := (mul_eq_zero.1 h1).resolve_right hw
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp at h4 h5
  exact ⟨h4, h5⟩

/-- A manifold of finite dimension with a global chart is orientable: the changes of tangent
coordinates are the identity, so a constant orientation of the model vector space is an
orientation. -/
theorem isOrientable_of_hasGlobalChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*)
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [HasGlobalChart H S] :
    Manifold.IsOrientableB I S := by
  obtain ⟨c⟩ := nonempty_orientation_fin_finrank E
  exact ⟨⟨fun _ => c, fun x₀ => Filter.Eventually.of_forall fun x =>
    ⟨LinearEquiv.refl ℝ E, fun v => (tangentCoordChange_of_hasGlobalChart I x x₀ v).symm,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E)
        (Fin (Module.finrank ℝ E))) c⟩⟩⟩

section GlobalChart

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ ℂ H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [HasGlobalChart H S]

/-- The direction of the vectors of a fibre circle commutes with the antipodal map. -/
theorem direction_fibreCircle_neg (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) (z : Circle) :
    direction I S (fibreCircle v e h (-z)) = -direction I S (fibreCircle v e h z) := by
  apply Circle.ext
  rw [Circle.coe_neg, coe_direction, coe_direction]
  have h1 : vector (fibreCircle v e h (-z)) = -vector (fibreCircle v e h z) := by
    show ((-z : Circle) : ℂ).re • (v.1.2 : ℂ) + ((-z : Circle) : ℂ).im • (e : ℂ) =
      -((z : ℂ).re • (v.1.2 : ℂ) + (z : ℂ).im • (e : ℂ))
    rw [Circle.coe_neg, Complex.neg_re, Complex.neg_im, neg_smul, neg_smul, neg_add]
  rw [h1, norm_neg, neg_div]

/-- The mod 2 winding number of the direction of the vector part is `-1` on every element of
the fundamental group that represents a fibre circle. -/
theorem windingSign_direction_of_representsLoop_fibreCircle {v₀ : PuncturedTangentBundle I S}
    {v : PuncturedTangentBundle I S} {e : TangentSpace I v.1.1}
    {h : LinearIndependent ℝ ![v.1.2, e]}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) :
    FundamentalGroup.windingSign (direction I S) v₀ g = -1 :=
  FundamentalGroup.windingSign_eq_neg_one_of_antipodal _ hg (direction_fibreCircle_neg v e h)

/-- The tangent vector `i w` at the foot point of the nonzero tangent vector `(x, w)`. -/
def rotatedVector (v : PuncturedTangentBundle I S) : TangentSpace I v.1.1 :=
  (Complex.I * vector v : ℂ)

omit [IsManifold I 1 S] [HasGlobalChart H S] in
/-- A nonzero tangent vector `w` and `i w` are linearly independent. -/
theorem linearIndependent_rotatedVector (v : PuncturedTangentBundle I S) :
    LinearIndependent ℝ ![v.1.2, rotatedVector v] :=
  linearIndependent_mul_I (vector_ne_zero v)

/-- Along the fibre circle through `(x, w)` in the direction `i w`, the vector at the point `z`
of the circle is `z w`, so its direction is `z` times the direction of `w`. -/
theorem direction_fibreCircle_rotatedVector (v : PuncturedTangentBundle I S) (z : Circle) :
    direction I S (fibreCircle v (rotatedVector v) (linearIndependent_rotatedVector v) z) =
      z * direction I S v := by
  apply Circle.ext
  rw [Circle.coe_mul, coe_direction, coe_direction]
  have h1 : vector (fibreCircle v (rotatedVector v) (linearIndependent_rotatedVector v) z) =
      (z : ℂ) * vector v := by
    show (z : ℂ).re • vector v + (z : ℂ).im • (Complex.I * vector v) = (z : ℂ) * vector v
    rw [Complex.real_smul, Complex.real_smul]
    nth_rewrite 3 [← Complex.re_add_im (z : ℂ)]
    ring
  rw [h1, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- The direction of the vectors of the fibre circle in the direction `i w` winds once around
the circle. -/
theorem degree_direction_comp_fibreCircle_rotatedVector (v : PuncturedTangentBundle I S) :
    Circle.degree ((direction I S).comp
      (fibreCircle v (rotatedVector v) (linearIndependent_rotatedVector v))) = 1 :=
  Circle.degree_eq_one_of_eq_mul_const (direction I S v) (direction_fibreCircle_rotatedVector v)

/-- On a surface with a global chart in the complex plane, a class of loops of nonzero tangent
vectors whose foot points form a trivial class is a power of the class of a fibre circle; so two
spin structures agree on it. -/
theorem SpinStructureB.apply_eq_of_map_proj_eq_one [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ ξ' : SpinStructureB I S v₀) {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.map proj v₀ g = 1) : ξ'.1 g = ξ.1 g := by
  obtain ⟨f, hf⟩ := exists_representsLoop_fibreCircle v₀ (rotatedVector v₀)
    (linearIndependent_rotatedVector v₀)
  have hφf : Circle.fundamentalGroupEquiv (direction I S v₀)
      (FundamentalGroup.map (direction I S) v₀ f) = Multiplicative.ofAdd 1 := by
    rw [(Circle.representsLoop_iff _ _).1 (hf.map (direction I S)),
      degree_direction_comp_fibreCircle_rotatedVector]
  have h1 : g = f ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv (direction I S v₀)
      (FundamentalGroup.map (direction I S) v₀ g)) := by
    rw [← mul_inv_eq_one]
    apply eq_one_of_map_proj_of_map_direction
    · rw [map_mul, map_inv, map_zpow, hg, map_proj_eq_one_of_representsLoop_fibreCircle hf,
        one_zpow, inv_one, mul_one]
    · apply (Circle.fundamentalGroupEquiv (direction I S v₀)).injective
      rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, hφf, ← ofAdd_zsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd, mul_inv_cancel, map_one]
  rw [h1, map_zpow, map_zpow, ξ.2 v₀ _ _ f hf, ξ'.2 v₀ _ _ f hf]

/-- On a surface with a global chart in the complex plane, two spin structures differ by a class
in `H¹(S; ℤ/2)`: the second is the product of the first with the pull-back of a homomorphism
from the fundamental group of the surface to `{1, -1}`. -/
theorem SpinStructureB.exists_eq_mul_comp_proj [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ ξ' : SpinStructureB I S v₀) :
    ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ,
      ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map proj v₀) := by
  let σ : FundamentalGroup S (proj v₀) →* FundamentalGroup (PuncturedTangentBundle I S) v₀ :=
    FundamentalGroup.map (constSection I S v₀.1.2 v₀.2) (proj v₀)
  have hσ : ∀ γ, FundamentalGroup.map proj v₀ (σ γ) = γ := by
    intro γ
    induction γ using Quotient.inductionOn with
    | _ c => rfl
  refine ⟨(ξ.1 * ξ'.1).comp σ, MonoidHom.ext fun g => ?_⟩
  have h1 : FundamentalGroup.map proj v₀ (g * (σ (FundamentalGroup.map proj v₀ g))⁻¹) = 1 := by
    rw [map_mul, map_inv, hσ, mul_inv_cancel]
  have h2 := SpinStructureB.apply_eq_of_map_proj_eq_one ξ ξ' h1
  rw [map_mul, map_mul, map_inv, map_inv] at h2
  have h3 : ∀ a : ℤˣ, a⁻¹ = a := fun a => by
    rcases Int.units_eq_one_or a with h | h <;> simp [h]
  rw [h3, h3] at h2
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
  have h4 : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  calc ξ'.1 g = ξ'.1 g * ξ'.1 (σ (FundamentalGroup.map proj v₀ g)) *
        ξ'.1 (σ (FundamentalGroup.map proj v₀ g)) := by rw [mul_assoc, h4, mul_one]
    _ = ξ.1 g * ξ.1 (σ (FundamentalGroup.map proj v₀ g)) *
        ξ'.1 (σ (FundamentalGroup.map proj v₀ g)) := by rw [h2]
    _ = _ := by rw [mul_assoc]

end GlobalChart

section Plane

/-- Every spin structure on the plane is the mod 2 winding number of the direction of the
vector part: the plane has exactly one spin structure. -/
theorem eq_windingSign_direction_of_plane {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ}
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) :
    ξ.1 = FundamentalGroup.windingSign (direction 𝓘(ℝ, ℂ) ℂ) v₀ := by
  obtain ⟨f, hf⟩ := exists_representsLoop_fibreCircle v₀ (rotatedVector v₀)
    (linearIndependent_rotatedVector v₀)
  have hφf : Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)
      (FundamentalGroup.map (direction 𝓘(ℝ, ℂ) ℂ) v₀ f) = Multiplicative.ofAdd 1 := by
    rw [(Circle.representsLoop_iff _ _).1 (hf.map (direction 𝓘(ℝ, ℂ) ℂ)),
      degree_direction_comp_fibreCircle_rotatedVector]
  ext g
  have hg : g = f ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)
      (FundamentalGroup.map (direction 𝓘(ℝ, ℂ) ℂ) v₀ g)) := by
    apply map_direction_injective v₀
    apply (Circle.fundamentalGroupEquiv (direction 𝓘(ℝ, ℂ) ℂ v₀)).injective
    rw [map_zpow, map_zpow, hφf, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [FundamentalGroup.windingSign_apply]
  conv_lhs => rw [hg]
  rw [map_zpow, ξ.2 v₀ _ _ f hf]

end Plane

section ChartCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- The quarter turn `(a, b) ↦ (-b, a)` of the plane. -/
def quarterTurn (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-x 1, x 0]

/-- The quarter turn of the plane is continuous. -/
theorem continuous_quarterTurn : Continuous quarterTurn := by
  unfold quarterTurn
  fun_prop

/-- The quarter turn of a nonzero vector is nonzero. -/
theorem quarterTurn_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : quarterTurn x ≠ 0 := by
  intro h
  apply hx
  have h0 : -x 1 = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  have h1 : x 0 = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
  ext k
  fin_cases k
  · exact h1
  · show x 1 = 0
    linarith

/-- The points of the circle of radius `3/2` are not the origin. -/
theorem planeCircle_ne_zero (z : Circle) : Skein.planeCircle z ≠ 0 := by
  intro h
  have h1 := Skein.planeCircle_mem_sphere z
  rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
  norm_num at h1

/-- The velocity of the circle of radius `3/2` is the quarter turn of its position. -/
theorem hasDerivAt_planeCircleAngle (t : ℝ) :
    HasDerivAt Skein.planeCircleAngle (quarterTurn (Skein.planeCircleAngle t)) t := by
  have hd : DifferentiableAt ℝ Skein.planeCircleAngle t :=
    Skein.contDiff_planeCircleAngle.differentiable (by simp) t
  have key : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => Skein.planeCircleAngle s i)
      (deriv Skein.planeCircleAngle t i) t := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt)
  have h0 : HasDerivAt (fun s : ℝ => 3 / 2 * Real.cos s) (3 / 2 * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul _
  have h1 : HasDerivAt (fun s : ℝ => 3 / 2 * Real.sin s) (3 / 2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul _
  have e0 : deriv Skein.planeCircleAngle t 0 = 3 / 2 * -Real.sin t := (key 0).unique h0
  have e1 : deriv Skein.planeCircleAngle t 1 = 3 / 2 * Real.cos t := (key 1).unique h1
  have e : deriv Skein.planeCircleAngle t = quarterTurn (Skein.planeCircleAngle t) := by
    ext k
    fin_cases k
    · show deriv Skein.planeCircleAngle t 0 = -(3 / 2 * Real.sin t)
      rw [e0]
      ring
    · exact e1
  rw [← e]
  exact hd.hasDerivAt

variable {ψ : EuclideanSpace ℝ (Fin 2) → S}

/-- The velocity vector of the circle of a coordinate square `ψ` at the point `z` of the unit
circle is the image under the differential of `ψ` of the quarter turn of the point
`3/2 · z` of the plane. -/
theorem tangentLift_chartCircle_apply (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) (z : Circle) :
    (tangentLift (Skein.chartCircle ψ hψ.continuous) (Skein.contMDiff_chartCircle_exp hψ)
      (Skein.mfderiv_chartCircle_exp_ne_zero hψ hbij) z).1 =
      tangentMap (𝓡 2) I ψ ⟨Skein.planeCircle z, quarterTurn (Skein.planeCircle z)⟩ := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  show (⟨Skein.chartCircle ψ hψ.continuous (Circle.exp s),
      mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => Skein.chartCircle ψ hψ.continuous
        (Circle.exp s * Circle.exp t)) 0 (1 : ℝ)⟩ : TangentBundle I S) = _
  rw [circleVelocity_exp_eq_tangentMap _ ((Skein.contMDiff_chartCircle_exp hψ).of_le (by simp)) s,
    Skein.chartCircle_exp, Skein.planeCircle_exp]
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) Skein.planeCircleAngle s :=
    Skein.contDiff_planeCircleAngle.contMDiff.mdifferentiableAt (by simp)
  have hψm : MDifferentiableAt (𝓡 2) I ψ (Skein.planeCircleAngle s) :=
    hψ.mdifferentiableAt (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) Skein.planeCircleAngle s (1 : ℝ) =
      quarterTurn (Skein.planeCircleAngle s) := by
    rw [mfderiv_eq_fderiv, (hasDerivAt_planeCircleAngle s).hasFDerivAt.fderiv]
    exact one_smul ℝ _
  unfold tangentMap
  rw [mfderiv_comp s hψm hc]
  refine Bundle.TotalSpace.ext rfl ?_
  show HEq ((mfderiv (𝓡 2) I ψ (Skein.planeCircleAngle s))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) Skein.planeCircleAngle s (1 : ℝ))) _
  rw [h1]

omit [IsManifold I 1 S] in
/-- The differential of a map with invertible differentials sends the quarter turn of a point of
the circle of radius `3/2` to a nonzero vector. -/
theorem tangentMap_quarterTurn_ne_zero (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (x : EuclideanSpace ℝ (Fin 2)) (z : Circle) :
    (tangentMap (𝓡 2) I ψ ⟨x, quarterTurn (Skein.planeCircle z)⟩).2 ≠ 0 := by
  intro h0
  exact quarterTurn_ne_zero (planeCircle_ne_zero z) ((hbij x).1 (h0.trans (map_zero _).symm))

/-- The family of closed curves of nonzero tangent vectors that shrinks the circle of a
coordinate square to its centre while keeping the velocity vectors: at time `s` the point `z`
of the unit circle goes to the image under the differential of `ψ` of the quarter turn of
`3/2 · z`, based at the point `(1 - s) · 3/2 · z`. -/
def shrinkTangent (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) :
    C(unitInterval × Circle, PuncturedTangentBundle I S) where
  toFun p := ⟨tangentMap (𝓡 2) I ψ
    ⟨(1 - (p.1 : ℝ)) • Skein.planeCircle p.2, quarterTurn (Skein.planeCircle p.2)⟩,
    tangentMap_quarterTurn_ne_zero hbij _ p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (hψ.continuous_tangentMap (by simp)).comp ?_
    have h : (fun p : unitInterval × Circle =>
        (⟨(1 - (p.1 : ℝ)) • Skein.planeCircle p.2, quarterTurn (Skein.planeCircle p.2)⟩ :
          TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)))) =
        (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm ∘ fun p : unitInterval × Circle =>
          (((1 - (p.1 : ℝ)) • Skein.planeCircle p.2, quarterTurn (Skein.planeCircle p.2)) :
            ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) := by
      funext p
      rfl
    rw [h]
    refine (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp ?_
    have h1 : Continuous fun p : unitInterval × Circle => Skein.planeCircle p.2 :=
      Skein.continuous_planeCircle.comp continuous_snd
    have h2 : Continuous fun p : unitInterval × Circle => (1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    exact (h2.smul h1).prodMk (continuous_quarterTurn.comp h1)

/-- **The tangent lift of a curve bounding a coordinate disc is a fibre circle, up to
homotopy.**  The loop of velocity vectors of the circle of a coordinate square `ψ` is homotopic,
among loops of nonzero tangent vectors, to a circle in the fibre over the centre `ψ 0`: shrink
the circle to its centre and keep the velocity vectors. -/
theorem exists_homotopic_tangentLift_chartCircle_fibreCircle (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) :
    ∃ (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
      (h : LinearIndependent ℝ ![v.1.2, e]),
      (tangentLift (Skein.chartCircle ψ hψ.continuous) (Skein.contMDiff_chartCircle_exp hψ)
        (Skein.mfderiv_chartCircle_exp_ne_zero hψ hbij)).Homotopic (fibreCircle v e h) := by
  let p : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (!₂[0, 3 / 2] : EuclideanSpace ℝ (Fin 2))
  let q : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (!₂[-(3 / 2), 0] : EuclideanSpace ℝ (Fin 2))
  have hq : ∀ z : Circle, quarterTurn (Skein.planeCircle z) = (z : ℂ).re • p + (z : ℂ).im • q := by
    intro z
    ext k
    fin_cases k
    · show -(3 / 2 * (z : ℂ).im) = (z : ℂ).re * 0 + (z : ℂ).im * -(3 / 2)
      ring
    · show 3 / 2 * (z : ℂ).re = (z : ℂ).re * (3 / 2) + (z : ℂ).im * 0
      ring
  have hlin : ∀ a b : ℝ, mfderiv (𝓡 2) I ψ 0 (a • p + b • q) =
      a • mfderiv (𝓡 2) I ψ 0 p + b • mfderiv (𝓡 2) I ψ 0 q := fun a b =>
    ((mfderiv (𝓡 2) I ψ 0).map_add (a • p) (b • q)).trans
      (congrArg₂ (· + ·) ((mfderiv (𝓡 2) I ψ 0).map_smul a p)
        ((mfderiv (𝓡 2) I ψ 0).map_smul b q))
  have hp : p ≠ 0 := by
    intro h
    have h1 : (3 / 2 : ℝ) = 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
    norm_num at h1
  let w : TangentSpace I (ψ 0) := mfderiv (𝓡 2) I ψ 0 p
  have hw : w ≠ 0 := fun h0 => hp ((hbij 0).1 (h0.trans (map_zero _).symm))
  let v : PuncturedTangentBundle I S := ⟨⟨ψ 0, w⟩, hw⟩
  let e : TangentSpace I v.1.1 := mfderiv (𝓡 2) I ψ 0 q
  have hind : LinearIndependent ℝ ![v.1.2, e] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 : a • p + b • q = 0 := (hbij 0).1 (((hlin a b).trans hab).trans (map_zero _).symm)
    have h3 : a * 0 + b * -(3 / 2) = (0 : ℝ) :=
      congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h2
    have h4 : a * (3 / 2) + b * 0 = (0 : ℝ) :=
      congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h2
    constructor <;> linarith
  refine ⟨v, e, hind, ⟨{
    toContinuousMap := shrinkTangent hψ hbij
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩⟩
  · apply Subtype.ext
    rw [tangentLift_chartCircle_apply hψ hbij z]
    show tangentMap (𝓡 2) I ψ ⟨(1 - ((0 : unitInterval) : ℝ)) • Skein.planeCircle z,
      quarterTurn (Skein.planeCircle z)⟩ = _
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
  · apply Subtype.ext
    show tangentMap (𝓡 2) I ψ ⟨(1 - ((1 : unitInterval) : ℝ)) • Skein.planeCircle z,
      quarterTurn (Skein.planeCircle z)⟩ =
      (⟨ψ 0, (z : ℂ).re • w + (z : ℂ).im • e⟩ : TangentBundle I S)
    rw [Set.Icc.coe_one, sub_self, zero_smul]
    unfold tangentMap
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (congrArg (mfderiv (𝓡 2) I ψ 0) (hq z)).trans (hlin _ _)

/-- The elements of the fundamental group that represent the tangent lift of the circle of a
coordinate square project to the trivial element of the fundamental group of the surface. -/
theorem map_proj_eq_one_of_representsLoop_tangentLift_chartCircle
    {v₀ : PuncturedTangentBundle I S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (Skein.chartCircle ψ hψ.continuous) (Skein.contMDiff_chartCircle_exp hψ)
        (Skein.mfderiv_chartCircle_exp_ne_zero hψ hbij))) :
    FundamentalGroup.map proj v₀ g = 1 := by
  obtain ⟨v, e, h, hh⟩ := exists_homotopic_tangentLift_chartCircle_fibreCircle hψ hbij
  exact map_proj_eq_one_of_representsLoop_fibreCircle (hg.of_homotopic hh)

/-- **A spin structure has the value `-1` on the tangent lift of a curve bounding a coordinate
disc**: the tangent lift of the circle of a coordinate square is homotopic to a fibre circle. -/
theorem SpinStructureB.apply_of_representsLoop_tangentLift_chartCircle
    [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ : SpinStructureB I S v₀)
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (Skein.chartCircle ψ hψ.continuous) (Skein.contMDiff_chartCircle_exp hψ)
        (Skein.mfderiv_chartCircle_exp_ne_zero hψ hbij))) :
    ξ.toMonoidHom g = -1 := by
  obtain ⟨v, e, h, hh⟩ := exists_homotopic_tangentLift_chartCircle_fibreCircle hψ hbij
  exact ξ.map_fibreCircle v e h g (hg.of_homotopic hh)

end ChartCircle

end Surface

namespace CharacterVariety

variable {G : Type*} [Group G]

/-- The representation `g ↦ α g • ρ g` obtained from a representation `ρ` in `SL₂(ℂ)` and a
homomorphism `α` to `{1, -1}`. -/
def signTwistRep (α : G →* ℤˣ) (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    G →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := if α g = 1 then ρ g else -ρ g
  map_one' := by simp
  map_mul' g h := by
    rcases Int.units_eq_one_or (α g) with hg | hg <;>
      rcases Int.units_eq_one_or (α h) with hh | hh <;> simp [hg, hh]

/-- The character of `g ↦ α g • ρ g` is `g ↦ α g * χ g`, for `χ` the character of `ρ`. -/
theorem character_signTwistRep (α : G →* ℤˣ) (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (g : G) : character (signTwistRep α ρ) g = (((α g : ℤˣ) : ℤ) : ℂ) * character ρ g := by
  show Matrix.trace (if α g = 1 then ρ g else -ρ g).1 = _
  rcases Int.units_eq_one_or (α g) with hg | hg
  · simp [hg, character]
  · simp [hg, character]

/-- The product of an `SL₂(ℂ)`-character with a homomorphism to `{1, -1}` is a character. -/
theorem signTwist_mem_characterSet (α : G →* ℤˣ) {χ : G → ℂ} (hχ : χ ∈ characterSet G) :
    (fun g => (((α g : ℤˣ) : ℤ) : ℂ) * χ g) ∈ characterSet G := by
  obtain ⟨ρ, rfl⟩ := hχ
  exact ⟨signTwistRep α ρ, funext fun g => character_signTwistRep α ρ g⟩

end CharacterVariety
