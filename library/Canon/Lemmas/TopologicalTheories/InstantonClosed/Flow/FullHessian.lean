/-
The extended Hessian on all quaternion valued pairs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeSymbol
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The extended Hessian on all quaternion valued pairs

The formula of the extended Hessian makes sense on functions with values in four quaternions. It
is the symbol applied to the derivatives plus a field of order zero. The real parts see the
trivial connection alone, so the conjugation by a gauge transformation carries the whole operator
at the trivial connection to the one at its transform.

## Main definitions

* `FarTopology.InstantonClosed.orderZeroAt`: the term of order zero.
* `FarTopology.InstantonClosed.fullHessian`: the operator.

## Main results

* `FarTopology.InstantonClosed.fullHessian_pairVec`: it extends the extended Hessian.
* `FarTopology.InstantonClosed.fullHessian_conjugate`: covariance.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The term of order zero of the extended Hessian at a point. -/
def orderZeroAt (A : Form M) (x : M) : PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 <| Fin.cons
        (-∑ a, (frameDivergence e.isFrame a x • p a.succ + ⁅A a x, p a.succ⁆))
        fun a : Fin 3 => ⁅A a x, p 0⁆ -
          (∑ k, structureFunction e.isFrame (a + 1) (a + 2) k x • p k.succ) +
          ⁅A (a + 1) x, p (a + 2).succ⁆ - ⁅A (a + 2) x, p (a + 1).succ⁆
      map_add' := fun p q => by
        ext k : 1
        refine Fin.cases ?_ (fun a => ?_) k
        · simp [Finset.sum_add_distrib, smul_add, Ring.lie_def, mul_add, add_mul]
          abel
        · simp [Finset.sum_add_distrib, smul_add, Ring.lie_def, mul_add, add_mul]
          abel
      map_smul' := fun c p => by
        ext k : 1
        refine Fin.cases ?_ (fun a => ?_) k
        · simp [Finset.smul_sum, smul_add, smul_neg, smul_comm c, Ring.lie_def, smul_sub]
        · simp [Finset.smul_sum, smul_add, smul_sub, smul_comm c, Ring.lie_def] }

/-- The first component of the term of order zero. -/
theorem orderZeroAt_apply_zero (A : Form M) (x : M) (p : PairSpace) :
    orderZeroAt e A x p 0 =
      -∑ a, (frameDivergence e.isFrame a x • p a.succ + ⁅A a x, p a.succ⁆) := rfl

/-- The other components of the term of order zero. -/
theorem orderZeroAt_apply_succ (A : Form M) (x : M) (p : PairSpace) (a : Fin 3) :
    orderZeroAt e A x p a.succ = ⁅A a x, p 0⁆ -
        (∑ k, structureFunction e.isFrame (a + 1) (a + 2) k x • p k.succ) +
        ⁅A (a + 1) x, p (a + 2).succ⁆ - ⁅A (a + 2) x, p (a + 1).succ⁆ := by
  simp [orderZeroAt]

/-- The extended Hessian on functions with values in four quaternions. -/
def fullHessian (A : Form M) (φ : M → PairSpace) (x : M) : PairSpace :=
  (∑ i, hessianSymbol i (frameDeriv e.toFun i φ x)) + orderZeroAt e A x (φ x)

/-- **It extends the extended Hessian.** -/
theorem fullHessian_pairVec (A : Form M) {u : Pair M}
    (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) (x : M) :
    fullHessian e A (pairVec u) x = pairVec (extendedHessian e A u) x := by
  ext k : 1
  simp only [fullHessian, frameDeriv_pairVec e h1 h2, Fin.sum_univ_three, PiLp.add_apply]
  refine Fin.cases ?_ (fun a => ?_) k
  · rw [orderZeroAt_apply_zero]
    simp [hessianSymbol, pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three]
    abel
  · rw [orderZeroAt_apply_succ]
    fin_cases a <;>
    · simp [hessianSymbol, pairVec, extendedHessian, covDeriv, starCovCurl, Fin.sum_univ_three]
      abel

/-- The operator is additive. -/
theorem fullHessian_add (A : Form M) {φ ψ : M → PairSpace}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ ψ)
    (x : M) : fullHessian e A (φ + ψ) x = fullHessian e A φ x + fullHessian e A ψ x := by
  simp only [fullHessian, Pi.add_apply, map_add]
  rw [show φ + ψ = fun y => φ y + ψ y from rfl]
  simp only [frameDeriv_fun_add e.toFun _ (hφ.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp)), map_add, Finset.sum_add_distrib]
  abel

/-- The term of order zero is smooth. -/
theorem contMDiff_orderZeroAt {A : Form M} (hA : IsConnection A) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ (orderZeroAt e A) := by
  have hb := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff (n := ∞)
  have hlie : ∀ a (q : ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅A a x, q⁆ := fun a q => by
    simp only [Ring.lie_def]
    exact (hb.comp_contMDiff ((hA a).1.prodMk_space contMDiff_const)).sub
      (hb.comp_contMDiff (contMDiff_const.prodMk_space (hA a).1))
  refine contMDiff_clm_of_apply fun p => ?_
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PairSpace).contMDiff.comp (contMDiff_pi_space.2 fun k => ?_)
  refine Fin.cases ?_ (fun a => ?_) k
  · exact (ContMDiff.sum fun a _ => ((contMDiff_frameDivergence e.isFrame a).smul
      contMDiff_const).add (hlie a _)).neg
  · exact (((hlie a _).sub (ContMDiff.sum fun k _ =>
      (contMDiff_structureFunction e.isFrame _ _ k).smul contMDiff_const)).add (hlie _ _)).sub
        (hlie _ _)

/-- Along a segment of connections the term of order zero is affine. -/
theorem orderZeroAt_segment (A A' : Form M) (t : ℝ) (x : M) :
    orderZeroAt e ((1 - t) • A + t • A') x =
      (1 - t) • orderZeroAt e A x + t • orderZeroAt e A' x := by
  ext p k : 2
  refine Fin.cases ?_ (fun a => ?_) k
  · simp [orderZeroAt, Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add]
    module
  · simp [orderZeroAt, Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add]
    module

/-- The real part of a quaternion, as a quaternion. -/
def realComponent : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re • (1 : ℍ[ℝ])
      map_add' := fun q r => by simp [add_smul]
      map_smul' := fun c q => by simp [smul_smul] }

/-- The value of the real part. -/
@[simp]
theorem realComponent_apply (q : ℍ[ℝ]) : realComponent q = q.re • (1 : ℍ[ℝ]) := rfl

/-- The imaginary part of a quaternion. -/
def imaginaryComponent : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.id ℝ ℍ[ℝ] - realComponent

/-- A pair is the sum of its two parts. -/
theorem componentMap_realComponent_add (p : PairSpace) :
    componentMap realComponent p + componentMap imaginaryComponent p = p := by
  ext k : 1
  simp [imaginaryComponent]

/-- The operator sees the trivial connection alone on real parts. -/
theorem orderZeroAt_realComponent (A : Form M) (x : M) (p : PairSpace) :
    orderZeroAt e A x (componentMap realComponent p) =
      orderZeroAt e 0 x (componentMap realComponent p) := by
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k <;>
    simp [orderZeroAt, Ring.lie_def]

/-- The real part commutes with the term of order zero at the trivial connection. -/
theorem componentMap_realComponent_orderZeroAt (A : Form M) (x : M)
    (p : PairSpace) :
    componentMap realComponent (orderZeroAt e A x p) =
      orderZeroAt e A x (componentMap realComponent p) := by
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k <;>
    simp [orderZeroAt, Fin.sum_univ_three, add_smul, smul_smul, Ring.lie_def]
  all_goals module

/-- The imaginary part commutes with the term of order zero. -/
theorem componentMap_imaginaryComponent_orderZeroAt (A : Form M) (x : M)
    (p : PairSpace) :
    componentMap imaginaryComponent (orderZeroAt e A x p) =
      orderZeroAt e A x (componentMap imaginaryComponent p) := by
  have h : ∀ q : PairSpace, componentMap imaginaryComponent q = q - componentMap realComponent q :=
    fun q => eq_sub_of_add_eq' (componentMap_realComponent_add q)
  rw [h, h, map_sub, componentMap_realComponent_orderZeroAt e]

/-- A linear map of the components that commutes with the term of order zero commutes with the
operator. -/
theorem fullHessian_componentMap (A : Form M) (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (hL : ∀ x p, componentMap L (orderZeroAt e A x p) = orderZeroAt e A x (componentMap L p))
    {φ : M → PairSpace} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ) (x : M) :
    fullHessian e A (fun y => componentMap L (φ y)) x = componentMap L (fullHessian e A φ x) := by
  simp only [fullHessian, map_add, map_sum, hL, componentMap_hessianSymbol,
    frameDeriv_clm_apply e.toFun _ (componentMap L) (hφ.mdifferentiableAt (by simp))]

/-- The operator on real parts. -/
theorem fullHessian_realComponent (A : Form M) {φ : M → PairSpace}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ) (x : M) :
    fullHessian e A (fun y => componentMap realComponent (φ y)) x =
      componentMap realComponent (fullHessian e 0 φ x) := by
  rw [← fullHessian_componentMap e 0 realComponent
    (componentMap_realComponent_orderZeroAt e 0) hφ x, fullHessian, fullHessian,
    orderZeroAt_realComponent]

/-- **Conjugation carries the operator at the trivial connection to that at its transform.** -/
theorem fullHessian_conjugate {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {φ : M → PairSpace}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ) (x : M) :
    fullHessian e (gaugeTransform e g 0)
        (fun y => componentMap
          (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (g y)) (φ y)) x =
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g x)) (g x))
        (fullHessian e 0 φ x) := by
  set C : M → PairSpace →L[ℝ] PairSpace := fun y =>
    componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (g y))
  set r : M → PairSpace := fun y => componentMap realComponent (φ y)
  set i : M → PairSpace := fun y => componentMap imaginaryComponent (φ y)
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ r := (componentMap realComponent).contMDiff.comp hφ
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ i :=
    (componentMap imaginaryComponent).contMDiff.comp hφ
  have hri : φ = r + i := funext fun y => (componentMap_realComponent_add (φ y)).symm
  have hfix : ∀ y p, C y (componentMap realComponent p) = componentMap realComponent p := fun y p => by
    ext k : 1
    simp [C, star_mul_of_mem_gaugeGroup hg y]
  let proj : Fin 4 → PairSpace →L[ℝ] ℍ[ℝ] := PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ])
  let v : Pair M := (fun y => i y 0, fun a y => i y a.succ)
  have hiv : i = pairVec v := funext fun y => by
    ext k : 1
    fin_cases k <;> rfl
  have hv : IsSmoothPair v := by
    have hre : ∀ y k, (i y k).re = 0 := fun y k => by simp [i, imaginaryComponent]
    exact ⟨(proj 0).contMDiff.comp hi, fun y => hre y 0,
      fun a => ⟨(proj a.succ).contMDiff.comp hi, fun y => hre y a.succ⟩⟩
  have hw := hv.gaugeConj hg
  have hCv : (fun y => C y (i y)) = pairVec ((fun x => star (g x) * v.1 x * g x,
      fun a x => star (g x) * v.2 a x * g x) : Pair M) := funext fun y => by
    rw [hiv]
    ext k : 1
    fin_cases k <;> simp [C, pairVec]
  have hCi : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ fun y => C y (i y) := by
    rw [hCv]
    exact contMDiff_pairVec hw.1 fun a => (hw.2.2 a).1
  rw [show (fun y => C y (φ y)) = r + fun y => C y (i y) from funext fun y => by
      rw [hri]; simp [map_add, r, hfix],
    fullHessian_add e _ hr hCi, fullHessian_realComponent e _ hφ]
  conv_rhs => rw [hri, fullHessian_add e _ hr hi, map_add]
  refine congrArg₂ _ ?_ ?_
  · show _ = C x (fullHessian e 0 r x)
    rw [fullHessian_realComponent e _ hφ, hfix]
  · show _ = C x (fullHessian e 0 i x)
    rw [hCv, hiv, fullHessian_pairVec e _ hw.1 (fun a => (hw.2.2 a).1),
      extendedHessian_gaugeTransform e hg 0 hv,
      fullHessian_pairVec e _ hv.1 (fun a => (hv.2.2 a).1)]
    ext k : 1
    fin_cases k <;> simp [C, pairVec]

end FarTopology.InstantonClosed

end
