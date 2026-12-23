import Canon.Lemmas.Port.Knot.GroupAbelianization
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Manifold.Surgery.CoefficientSlope
import Canon.Lemmas.Port.Manifold.Surgery.FillingGluing
import Canon.Lemmas.Port.Manifold.Surgery.OpenGluingDehn
import Canon.Lemmas.Port.Manifold.Surgery.OrientedTubeRestrict
import Canon.Lemmas.Port.Knot.Tube.SmoothSurgeryTransport
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Canon.Lemmas.Port.Knot.ExteriorGroup.CentralLoop
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Mathlib.RingTheory.Int.Basic
import Canon.Lemmas.Port.Notions.Knot.Sphere.KnotGroup
import Mathlib.Analysis.Complex.Circle
import Canon.Lemmas.Port.Knot.SphereThree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Canon.Lemmas.Port.Manifold.Sphere.SeifertFibration
import Canon.Lemmas.Port.Knot.TorusLoops
import Canon.Lemmas.Port.Notions.Knot.Sphere.Tame
import Canon.Lemmas.Port.Notions.Knot.Sphere.Unknot
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Knot.StandardTube
import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Canon.Lemmas.Port.Knot.DiagramExamples
import Canon.Lemmas.Port.Knot.ExampleCurves
import Canon.Lemmas.Port.Knot.Unknot.Group
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Port.Manifold.LocalDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Topology.CircleDegree
import Canon.Lemmas.Port.Knot.Wirtinger.KnotGroup
import Canon.Lemmas.Port.Knot.Wirtinger.Group
import Canon.Lemmas.Port.KnotPolynomial.AlexanderModule
import Canon.Lemmas.Port.Knot.Tube.Comparison
import Canon.Lemmas.Port.Manifold.Surgery.TubeFillingGroup
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Manifold.Casson.Surgeries
import Canon.Lemmas.Port.Manifold.Surgery.ReciprocalSurgeryExists

/-!
# Smooth surgeries on a knot and their first homology

Every coprime pair of integers, among them every integer `m / 1`, is the coefficient of a surgery
on every knot. The first homology of the result is cyclic of order `|p|`, infinite for `p = 0`.

## Main results

* `Port.Knot.exists_isSmoothRationalSurgery`
* `Port.IsRationalSurgery.nonempty_abelianization_mulEquiv`
-/

noncomputable section

open Topology Module Set
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

open UnknotTube (V)

/-- The first homology of a surgery with coefficient `p / q` is cyclic of order `|p|`. -/
theorem IsRationalSurgery.nonempty_abelianization_mulEquiv {K : Knot} {p q : ℤ}
    (hpq : IsCoprime p q) {N : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyPathConnectedSpace N]
    (hN : IsRationalSurgery K.1.sphereImage
      (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N)
    (x : N) :
    Nonempty (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod p.natAbs)) := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace V SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨τ, -, hS, hK, hfam, j, h, hf⟩ := hN
  have hτ : IsTube τ := hfam.isTube ()
  obtain ⟨Φ, hΦ, hkill, hker⟩ :=
    hτ.exists_hom_surgery_ker (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ) else
      (((p : ℚ) / q : ℚ) : OnePoint ℚ))) (p := p) (q := q) (hpq := hpq) hf
      (Slope.ofRat_ite_eq_ofCoprime hpq) V
  let μ : Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1))) :=
    Abelianization.of (hτ.slopeLoopClass 1 0)
  have hgen : ∀ a, a ∈ Subgroup.zpowers μ := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (hτ.eq_one_of_meridian V
      ((QuotientGroup.mk' (Subgroup.zpowers μ)).comp Abelianization.of)
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))) g)
  have hx : ∀ y : ↥(tubeCore τ)ᶜ,
      Nonempty (Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ y) ≃* Multiplicative ℤ) := by
    rw [hK]
    exact K.nonempty_abelianization_mulEquiv
  obtain ⟨b⟩ := hx (hτ.torusInCompl (1, 1))
  have hμ : (b μ).toAdd = 1 ∨ (b μ).toAdd = -1 := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (b.symm (Multiplicative.ofAdd 1)))
    have h1 : i * (b μ).toAdd = 1 := by
      simpa [toAdd_zpow] using congrArg (fun y => (b y).toAdd) hi
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  have hl : Abelianization.of (hτ.slopeLoopClass 0 1) = 1 := by
    rw [show hτ.slopeLoopClass 0 1 = hτ.longitudeClass from
      mapOfEq_torusBaseClass _ hτ.longitudeLoop 0 1
        (fun z => by simp [IsTube.longitudeLoop, torusCurve]; rfl) rfl]
    obtain ⟨_, hl'⟩ := hS
    exact hl'
  have hslope : Abelianization.of (hτ.slopeLoopClass p q) = μ ^ p := by
    rw [hτ.slopeLoopClass_zpow, map_mul, map_zpow, map_zpow, hl, one_zpow, mul_one]
  let n := p.natAbs
  let χ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
      Multiplicative (ZMod n) :=
    ((Int.castRingHom (ZMod n)).toAddMonoidHom.toMultiplicative.comp b.toMonoidHom).comp
      Abelianization.of
  have hp : ((p : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  have hχ : χ (hτ.slopeLoopClass p q) = 1 := by
    show Multiplicative.ofAdd ((b (Abelianization.of (hτ.slopeLoopClass p q))).toAdd : ZMod n) = 1
    rw [hslope, map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul, hp, zero_mul, ofAdd_zero]
  have hχker : Φ.ker ≤ χ.ker :=
    hker.trans (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hχ))
  let χN := Abelianization.lift (Φ.liftOfSurjective hΦ ⟨χ, hχker⟩)
  have hχN : ∀ g, χN (Abelianization.of (Φ g)) = χ g := fun g => by
    rw [Abelianization.lift_apply_of]
    exact Φ.liftOfRightInverse_comp_apply _ _ _ g
  have hbij : Function.Bijective χN := by
    constructor
    · refine (injective_iff_map_eq_one χN).2 fun a ha => ?_
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨g, rfl⟩ := hΦ c
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (Abelianization.of g))
      change χN (Abelianization.of (Φ g)) = 1 at ha
      change Abelianization.of (Φ g) = 1
      rw [hχN] at ha
      have hi' : ((i : ℤ) : ZMod n) = 0 := by
        have h1 : ((b (Abelianization.of g)).toAdd : ZMod n) = 0 := ha
        rw [← hi, map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul] at h1
        rcases hμ with e | e <;> simpa [e] using h1
      obtain ⟨k, rfl⟩ := Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hi')
      have hΦ' : Abelianization.map Φ (Abelianization.of g) = Abelianization.of (Φ g) :=
        Abelianization.map_of Φ g
      rw [← hΦ', ← hi, zpow_mul, map_zpow, ← hslope, Abelianization.map_of, hkill, map_one,
        one_zpow]
    · intro c
      obtain ⟨i, hi⟩ := ZMod.intCast_surjective c.toAdd
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (b.symm (Multiplicative.ofAdd i))
      refine ⟨Abelianization.of (Φ g), (hχN g).trans ?_⟩
      show Multiplicative.ofAdd ((b (Abelianization.of g)).toAdd : ZMod n) = c
      rw [show Abelianization.of g = _ from hg, b.apply_symm_apply, toAdd_ofAdd, hi, ofAdd_toAdd]
  have := hτ.pathConnectedSpace_knotExterior
  have := IsDehnFillingBy.pathConnectedSpace (e := hτ.isTubeFamily.boundaryTorus ())
    (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ) else
      (((p : ℚ) / q : ℚ) : OnePoint ℚ))) hf
  exact ⟨((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    (j (hτ.isTubeFamily.boundaryTorus () (1, 1)))).abelianizationCongr).trans
      (MulEquiv.ofBijective χN hbij)⟩

end Port

end
