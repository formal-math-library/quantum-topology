/-
The first Chern class of a field of planes in three-space.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernInvariance
import Canon.Lemmas.RefinedNotions.ChernValue.SphereTangent

/-!
# The first Chern class of a field of planes in three-space

Let the fibres of a complex line bundle be planes in `ℝ³`, transverse to a field `n` of unit
vectors and with the orientation that `n` completes.  Then the first Chern class of the bundle is
the pull-back by `n` of the first Chern class of the tangent planes of the sphere.

## Main result

* `RefinedNotions.isChernClass_eq_map_sphereTangent`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Module Set

noncomputable section

namespace RefinedNotions

section Coordinate

variable (ε : ℤˣ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The coordinate is additive. -/
theorem tangentCoord_add (p q : EuclideanSpace ℝ (Fin 3)) :
    tangentCoord ε n (p + q) = tangentCoord ε n p + tangentCoord ε n q := by
  simp only [tangentCoord, PiLp.add_apply, Complex.ofReal_add]
  ring

/-- The coordinate is linear. -/
theorem tangentCoord_smul (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tangentCoord ε n (a • p) = a * tangentCoord ε n p := by
  simp only [tangentCoord, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

variable {ε n} in
/-- The coordinate is continuous in the point and the vector. -/
theorem continuousAt_tangentCoord {X : Type*} [TopologicalSpace X]
    {g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {p : X → EuclideanSpace ℝ (Fin 3)}
    {x : X} (hg : ContinuousAt g x) (hp : ContinuousAt p x) (h : poleDistance ε (g x) ≠ 0) :
    ContinuousAt (fun y => tangentCoord ε (g y) (p y)) x := by
  have h1 : ContinuousAt (fun y => poleDistance ε (g y)) x :=
    (continuous_poleDistance ε).continuousAt.comp hg
  have h2 : ContinuousAt (fun y => (g y).1) x := continuous_subtype_val.continuousAt.comp hg
  unfold tangentCoord
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (by exact_mod_cast h))

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The complex linear part of the coordinate of the image of a vector under a real linear map. -/
def planeCoord (A : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) : W →ₗ[ℂ] ℂ where
  toFun v := tangentCoord ε n (A v) - Complex.I * tangentCoord ε n (A (Complex.I • v))
  map_add' v w := by
    rw [smul_add, map_add, map_add, tangentCoord_add, tangentCoord_add]
    ring
  map_smul' c v := by
    have h1 : c • v = c.re • v + c.im • (Complex.I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    have h2 : Complex.I • c • v = c.re • (Complex.I • v) + (-c.im) • v := by
      rw [h1, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
        smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      · ring
      · push_cast
        linear_combination (c.im : ℂ) * Complex.I_mul_I
    rw [h2, h1, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, tangentCoord_add, tangentCoord_add, tangentCoord_smul, tangentCoord_smul,
      tangentCoord_smul, tangentCoord_smul, RingHom.id_apply, smul_eq_mul]
    push_cast
    linear_combination (c.im * tangentCoord ε n (A (Complex.I • v))) * Complex.I_mul_I +
      (tangentCoord ε n (A v) - Complex.I * tangentCoord ε n (A (Complex.I • v))) *
        Complex.re_add_im c

end Coordinate

variable {ε δ : ℤˣ} {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- The coordinates of an image are those of one vector of the bundle. -/
theorem coordChange_planeCoord {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (v : W) (h : poleDistance ε n ≠ 0)
    (h' : poleDistance δ n ≠ 0) :
    sphereTangent.coordChange ε δ n (planeCoord ε n A v) = planeCoord δ n A v := by
  change (if ε = δ then (1 : ℂ) else -sphereCoord δ n ^ 2) • planeCoord ε n A v = _
  split_ifs with hε
  · rw [hε, one_smul]
  · obtain rfl : δ = -ε := Int.units_ne_iff_eq_neg.1 (Ne.symm hε)
    change -sphereCoord (-ε) n ^ 2 * (tangentCoord ε n (A v) -
      Complex.I * tangentCoord ε n (A (Complex.I • v))) = tangentCoord (-ε) n (A v) -
        Complex.I * tangentCoord (-ε) n (A (Complex.I • v))
    rw [tangentCoord_neg h h', tangentCoord_neg h h']
    ring

/-- The coordinate of a vector is not zero if the point, the vector and its product with `i` are a
positive basis. -/
theorem planeCoord_ne_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {v : W} (h : poleDistance ε n ≠ 0)
    (hd : 0 < (Matrix.of ![n.1, A v, A (Complex.I • v)]).det) : planeCoord ε n A v ≠ 0 := by
  refine tangentCoord_ne_zero h ?_
  rw [Matrix.det_fin_three] at hd
  simp at hd
  linarith

variable {B : Type} [TopologicalSpace B] {V : B → Type} [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace ℂ V)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

/-- The product of the vectors of a complex line bundle with a number is continuous. -/
theorem continuous_const_smul_snd (a : ℂ) :
    Continuous fun x : TotalSpace ℂ V => (⟨x.proj, a • x.snd⟩ : TotalSpace ℂ V) := by
  refine continuous_iff_continuousAt.2 fun x => (FiberBundle.continuousAt_totalSpace ℂ _).2
    ⟨(FiberBundle.continuous_proj ℂ V).continuousAt, ?_⟩
  let e := trivializationAt ℂ V x.proj
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  refine ((e.continuousAt hx).snd.const_smul a).congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [e.mem_source] at hy
  change a • (e ⟨y.proj, y.snd⟩).2 = (e ⟨y.proj, a • y.snd⟩).2
  rw [e.apply_eq_prod_continuousLinearEquivAt ℂ y.proj hy,
    e.apply_eq_prod_continuousLinearEquivAt ℂ y.proj hy, map_smul]

variable (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  {A : ∀ b, V b →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  (hA : Continuous fun v : TotalSpace ℂ V => A v.proj v.snd)
  (hd : ∀ (b : B) (v : V b), v ≠ 0 → 0 < (Matrix.of ![(n b).1, A b v, A b (Complex.I • v)]).det)

/-- The map of the field of planes to the tangent planes of the sphere. -/
def toSphereTangent : BundleMap ℂ ℂ V ℂ sphereTangent.Fiber where
  baseMap := n
  fiberEquiv b := LinearEquiv.ofBijective (M₂ := ℂ)
    (planeCoord (sphereTangent.indexAt (n b)) (n b) (A b)) <| by
      let e := ((trivializationAt ℂ V b).continuousLinearEquivAt ℂ b
        (mem_baseSet_trivializationAt ℂ V b)).toLinearEquiv
      have : FiniteDimensional ℂ (V b) := e.symm.finiteDimensional
      have h : Function.Injective (planeCoord (sphereTangent.indexAt (n b)) (n b) (A b)) :=
        (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h0 =>
          planeCoord_ne_zero (sphereTangent.mem_baseSet_at (n b)) (hd b v h0) hv
      exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).1 h⟩
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    set ε := sphereTangent.indexAt (n x.proj)
    have hn : Continuous fun x : TotalSpace ℂ V => n x.proj :=
      n.continuous.comp (FiberBundle.continuous_proj ℂ V)
    have hx : poleDistance ε (n x.proj) ≠ 0 := sphereTangent.mem_baseSet_at (n x.proj)
    refine (sphereTangent.localTriv ε).continuousAt_of_comp_left hn.continuousAt hx ?_
    have h1 : ContinuousAt (fun y : TotalSpace ℂ V => planeCoord ε (n y.proj) (A y.proj) y.snd) x :=
      (continuousAt_tangentCoord hn.continuousAt hA.continuousAt hx).sub (continuousAt_const.mul
        (continuousAt_tangentCoord hn.continuousAt
          (hA.comp (continuous_const_smul_snd Complex.I)).continuousAt hx))
    refine (hn.continuousAt.prodMk h1).congr ?_
    filter_upwards [((continuous_poleDistance ε).comp hn).continuousAt.eventually_ne hx] with y hy
    exact Prod.ext rfl (coordChange_planeCoord (A y.proj) y.snd
      (sphereTangent.mem_baseSet_at (n y.proj)) hy).symm

include hA hd in
/-- **The first Chern class of a field of planes** is the pull-back of that of the tangent planes of
the sphere. -/
theorem isChernClass_eq_map_sphereTangent {c : singularCohomologyB ℤ B ℤ 2}
    {c' : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hc : IsChernClass ℂ V 1 c) (hc' : IsChernClass ℂ sphereTangent.Fiber 1 c') :
    c = singularCohomologyB.map ℤ ℤ 2 n c' := by
  have h : BundleMap.base (toSphereTangent n hA hd) = n := rfl
  have h1 := hc.eq_map (toSphereTangent n hA hd) rfl hc'
  rw [h] at h1
  exact h1

end RefinedNotions
