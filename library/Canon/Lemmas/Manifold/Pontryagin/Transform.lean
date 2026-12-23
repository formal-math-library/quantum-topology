/-
The Pontryagin integrand in two systems of coordinates.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace

/-!
# The Pontryagin integrand under a change of coordinates

A connection on the tangent bundle is given in coordinates by a one-form `A` with values in the
endomorphisms of the model space.  If `Φ` is a change of coordinates with differential `J` and
`J (A w v) = DJ w v + A' (J w) (J v)`, then `J ∘ R (u, w) = R' (J u, J w) ∘ J` for the two
curvatures, and the two Pontryagin integrands correspond.

* `Manifold.localCurvature_transform`: the curvature is tensorial.
* `Manifold.pontryaginDensity_transform`: so is the Pontryagin integrand.
* `Manifold.continuousOn_pontryaginDensity`: it is continuous for a smooth one-form.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The curvature is tensorial.**  The rule of transformation of the connection forms gives
that of their curvatures, also at the boundary of the set of coordinates. -/
theorem localCurvature_transform {S : Set E} (hS : UniqueDiffOn ℝ S) {z : E} (hz : z ∈ S)
    (hz' : z ∈ closure (interior S)) {Φ : E → E} (hΦ : ContDiffWithinAt ℝ 3 Φ S z)
    (hΦS : ∀ᶠ y in 𝓝[S] z, Φ y ∈ S) {A A' : E → E →L[ℝ] E →L[ℝ] E}
    (hA : DifferentiableWithinAt ℝ A S z) (hA' : DifferentiableWithinAt ℝ A' S (Φ z))
    (heq : ∀ᶠ y in 𝓝[S] z, ∀ w v : E,
      fderivWithin ℝ Φ S y (A y w v) = fderivWithin ℝ (fderivWithin ℝ Φ S) S y w v +
        A' (Φ y) (fderivWithin ℝ Φ S y w) (fderivWithin ℝ Φ S y v))
    (u w v : E) :
    fderivWithin ℝ Φ S z (localCurvature A S z u w v) =
      localCurvature A' S (Φ z) (fderivWithin ℝ Φ S z u) (fderivWithin ℝ Φ S z w)
        (fderivWithin ℝ Φ S z v) := by
  set J := fderivWithin ℝ Φ S
  have hu : UniqueDiffWithinAt ℝ S z := hS z hz
  have hJ2 : ContDiffWithinAt ℝ 2 J S z := hΦ.fderivWithin_right hS (by norm_num) hz
  have hJ : DifferentiableWithinAt ℝ J S z := hJ2.differentiableWithinAt (by norm_num)
  have hDJ : DifferentiableWithinAt ℝ (fderivWithin ℝ J S) S z :=
    (hJ2.fderivWithin_right hS (m := 1) (by norm_num) hz).differentiableWithinAt (by norm_num)
  have hΦd : DifferentiableWithinAt ℝ Φ S z := hΦ.differentiableWithinAt (by norm_num)
  have sΦ : IsSymmSndFDerivWithinAt ℝ Φ S z :=
    (hΦ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivWithinAt (by simp) hS hz' hz
  have sJ : IsSymmSndFDerivWithinAt ℝ J S z :=
    hJ2.isSymmSndFDerivWithinAt (by simp) hS hz' hz
  set D := fderivWithin ℝ J S z
  set D2 := fderivWithin ℝ (fderivWithin ℝ J S) S z
  set dA := fderivWithin ℝ A S z
  set dA' := fderivWithin ℝ A' S (Φ z)
  have hzero : ∀ x y : E, J z (A z x y) = D x y + A' (Φ z) (J z x) (J z y) :=
    heq.self_of_nhdsWithin hz
  have key : ∀ p q r : E,
      D p (A z q r) + J z (dA p q r) =
        D2 p q r + (dA' (J z p) (J z q) (J z r) + A' (Φ z) (D p q) (J z r) +
          A' (Φ z) (J z q) (D p r)) := by
    intro p q r
    have hAc : HasFDerivWithinAt A' dA' S (Φ z) := hA'.hasFDerivWithinAt
    have hcomp' : HasFDerivWithinAt (fun y => A' (Φ y)) (dA'.comp (J z)) S z :=
      HasFDerivWithinAt.comp_of_tendsto (G := E →L[ℝ] E →L[ℝ] E) z hAc hΦd.hasFDerivWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨hΦd.continuousWithinAt, hΦS⟩)
    have hleft := hJ.hasFDerivWithinAt.clm_apply
      ((hA.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const q z S)).clm_apply
        (hasFDerivWithinAt_const r z S))
    have hright := (((hDJ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const q z S)).clm_apply
        (hasFDerivWithinAt_const r z S))).add
      ((hcomp'.clm_apply (hJ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const q z S))).clm_apply
        (hJ.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const r z S)))
    have he : (fun y => J y (A y q r)) =ᶠ[𝓝[S] z]
        fun y => fderivWithin ℝ J S y q r + A' (Φ y) (J y q) (J y r) :=
      heq.mono fun y hy => hy q r
    have h := hu.eq hleft (hright.congr_of_eventuallyEq he (hzero q r))
    have := congrArg (fun L : E →L[ℝ] E => L p) h
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at this
    simp only [zero_apply, map_zero, zero_add] at this
    rw [add_comm (D p (A z q r))]
    rw [this]
    abel
  have k1 := key u w v
  have k2 := key w u v
  have sD2 : D2 u w v = D2 w u v := congrArg (fun L : E →L[ℝ] E => L v) (sJ.eq u w)
  have sD : D u w = D w u := sΦ.eq u w
  have e1 : D u (A z w v) =
      J z (A z u (A z w v)) - A' (Φ z) (J z u) (D w v + A' (Φ z) (J z w) (J z v)) := by
    rw [hzero u (A z w v), hzero w v]; abel
  have e2 : D w (A z u v) =
      J z (A z w (A z u v)) - A' (Φ z) (J z w) (D u v + A' (Φ z) (J z u) (J z v)) := by
    rw [hzero w (A z u v), hzero u v]; abel
  show J z ((dA u w - dA w u + (A z u * A z w - A z w * A z u)) v) =
    (dA' (J z u) (J z w) - dA' (J z w) (J z u) +
      (A' (Φ z) (J z u) * A' (Φ z) (J z w) - A' (Φ z) (J z w) * A' (Φ z) (J z u))) (J z v)
  simp only [add_apply, sub_apply,
    mul_apply_eq_comp, map_add, map_sub]
  have k1' : J z (dA u w v) = D2 u w v + (dA' (J z u) (J z w) (J z v) + A' (Φ z) (D u w) (J z v) +
      A' (Φ z) (J z w) (D u v)) - D u (A z w v) := eq_sub_of_add_eq' k1
  have k2' : J z (dA w u v) = D2 w u v + (dA' (J z w) (J z u) (J z v) + A' (Φ z) (D w u) (J z v) +
      A' (Φ z) (J z u) (D w v)) - D w (A z u v) := eq_sub_of_add_eq' k2
  rw [k1', k2', e1, e2, sD2, sD, map_add, map_add]
  abel

/-- The Pontryagin integrand of a smooth one-form is continuous. -/
theorem continuousOn_pontryaginDensity {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (T : R →L[ℝ] ℝ) {S t : Set E} (hS : UniqueDiffOn ℝ S) (htS : t ⊆ S)
    (ht : ∀ z ∈ t, t ∈ 𝓝[S] z) {A : E → E →L[ℝ] R} (hA : ContDiffOn ℝ ∞ A t) (b : Fin 4 → E) :
    ContinuousOn (pontryaginDensity T A S b) t := by
  have h0 : ContinuousOn A t := hA.continuousOn
  have h1 : ContinuousOn (fderivWithin ℝ A S) t := fun z hz => by
    have h2 : ContDiffWithinAt ℝ ((1 : ℕ∞) : WithTop ℕ∞) A S z :=
      ((hA z hz).of_le (WithTop.coe_le_coe.2 le_top)).mono_of_mem_nhdsWithin (ht z hz)
    exact ((h2.fderivWithin_right hS (m := 0) (by norm_num) (htS hz)).continuousWithinAt).mono htS
  have hF : ∀ a c, ContinuousOn (fun z => localCurvature A S z a c) t := fun a c =>
    ((((h1.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((h1.clm_apply continuousOn_const).clm_apply continuousOn_const))).add
      (((h0.clm_apply continuousOn_const).mul (h0.clm_apply continuousOn_const)).sub
        ((h0.clm_apply continuousOn_const).mul (h0.clm_apply continuousOn_const)))
  unfold pontryaginDensity altSum
  exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
    (T.continuous.comp_continuousOn ((hF _ _).mul (hF _ _)))

variable [FiniteDimensional ℝ E]

/-- The trace on the continuous endomorphisms of a space of finite dimension. -/
def clmTrace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)

theorem clmTrace_apply (f : E →L[ℝ] E) : clmTrace E f = LinearMap.trace ℝ E (f : E →ₗ[ℝ] E) := rfl

/-- The trace of a product does not depend on the order. -/
theorem clmTrace_mul_comm (f g : E →L[ℝ] E) : clmTrace E (f * g) = clmTrace E (g * f) :=
  LinearMap.trace_mul_comm ℝ (f : E →ₗ[ℝ] E) (g : E →ₗ[ℝ] E)

/-- Two endomorphisms intertwined by an equivalence have the same trace. -/
theorem clmTrace_of_intertwined (J : E ≃L[ℝ] E) {f g : E →L[ℝ] E}
    (h : ∀ v, J (f v) = g (J v)) : clmTrace E f = clmTrace E g := by
  have hg : g = (J : E →L[ℝ] E) * (f * (J.symm : E →L[ℝ] E)) := by
    ext v
    simp [h]
  rw [hg, clmTrace_mul_comm]
  congr 1
  ext v
  simp

/-- The Pontryagin integrand as a multiple of the determinant. -/
theorem pontryaginDensity_eq_det (A : E → E →L[ℝ] E →L[ℝ] E) (S : Set E) (z : E)
    (b : Module.Basis (Fin 4) ℝ E) (v : Fin 4 → E) :
    pontryaginDensity (clmTrace E) A S v z = pontryaginDensity (clmTrace E) A S b z * b.det v := by
  let C : E →ₗ[ℝ] E →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.mk₂ ℝ (localCurvature A S z)
      (fun a a' c => by
        simp only [localCurvature, map_add, add_apply]
        noncomm_ring)
      (fun r a c => by
        simp only [localCurvature, map_smul, smul_apply, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_sub])
      (fun a c c' => by
        simp only [localCurvature, map_add, add_apply]
        noncomm_ring)
      (fun r a c => by
        simp only [localCurvature, map_smul, smul_apply, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_sub])
  let Q : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    { toFun := fun v => clmTrace E (C (v 0) (v 1) * C (v 2) (v 3))
      map_update_add' := by
        intro inst v i x y
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
        fin_cases i <;> simp [map_add, LinearMap.add_apply, add_mul, mul_add]
      map_update_smul' := by
        intro inst v i r x
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
        fin_cases i <;> simp [map_smul, LinearMap.smul_apply] }
  let P := MultilinearMap.alternatization Q
  have hP : ∀ v : Fin 4 → E, P v = pontryaginDensity (clmTrace E) A S v z := by
    intro v
    rw [MultilinearMap.alternatization_apply]
    simp only [pontryaginDensity, altSum, MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul]
    rfl
  rw [← hP v, ← hP b, P.eq_smul_basis_det b]
  simp [smul_eq_mul, Module.Basis.det_self]

/-- **The Pontryagin integrand is tensorial.** -/
theorem pontryaginDensity_transform {S : Set E} (hS : UniqueDiffOn ℝ S) {z : E} (hz : z ∈ S)
    (hz' : z ∈ closure (interior S)) {Φ : E → E} (hΦ : ContDiffWithinAt ℝ 3 Φ S z)
    (hΦS : ∀ᶠ y in 𝓝[S] z, Φ y ∈ S) {A A' : E → E →L[ℝ] E →L[ℝ] E}
    (hA : DifferentiableWithinAt ℝ A S z) (hA' : DifferentiableWithinAt ℝ A' S (Φ z))
    (heq : ∀ᶠ y in 𝓝[S] z, ∀ w v : E,
      fderivWithin ℝ Φ S y (A y w v) = fderivWithin ℝ (fderivWithin ℝ Φ S) S y w v +
        A' (Φ y) (fderivWithin ℝ Φ S y w) (fderivWithin ℝ Φ S y v))
    (J : E ≃L[ℝ] E) (hJ : ∀ v, J v = fderivWithin ℝ Φ S z v) (b : Fin 4 → E) :
    pontryaginDensity (clmTrace E) A' S (fun i => J (b i)) (Φ z) =
      pontryaginDensity (clmTrace E) A S b z := by
  refine congrArg altSum (funext fun σ => (clmTrace_of_intertwined J fun v => ?_).symm)
  simp only [mul_apply_eq_comp, hJ]
  rw [localCurvature_transform hS hz hz' hΦ hΦS hA hA' heq,
    localCurvature_transform hS hz hz' hΦ hΦS hA hA' heq]

end Manifold

end
