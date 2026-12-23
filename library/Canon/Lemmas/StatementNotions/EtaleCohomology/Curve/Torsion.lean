/-
Cohomology of roots of unity on affine curves in degrees at least two.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Vanishing
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.ClassGroup
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.Vanishing
import Canon.Lemmas.StatementNotions.EtaleCohomology.IdealClass
import Canon.Lemmas.StatementNotions.EtaleCohomology.Torsion
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionEquiv

/-!
# Roots of unity on affine curves

The cohomology of `N`-th roots of unity of an affine curve over an algebraically closed field
vanishes in degrees at least two, because the higher cohomology of units vanishes and the first one
is divisible by `N`, as ideal classes are.

## Main results

* `EtaleCohomology.UnitsResolution.isDivisibleAt_of_etale_polynomial`: the first cohomology of units
  is divisible.
* `EtaleCohomology.UnitsResolution.isTorsionBoundary_of_etale_polynomial`: the cohomology of roots
  of unity vanishes in degrees at least two.
-/

universe u v

open Polynomial

namespace StatementNotions.EtaleCohomology

namespace FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex.{u, v} k) (N n : ℕ)

/-- The cohomology of the complex in degree `n + 1` is divisible by `N`. -/
def IsDivisibleAt (R : Type u) [CommRing R] [Algebra k R] : Prop :=
  ∀ a : J.obj (n + 1) R, J.d (n + 1) R a = 0 →
    ∃ a', J.d (n + 1) R a' = 0 ∧ ∃ r, a = N • a' + J.d n R r

variable {J N n}

lemma IsDivisibleAt.of_algEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (h : J.IsDivisibleAt N n R) (e : R ≃ₐ[k] S) : J.IsDivisibleAt N n S := by
  intro a ha
  obtain ⟨a', ha', r, hr⟩ := h (J.map _ (e.symm : S →ₐ[k] R) a) (by rw [J.d_map, ha, map_zero])
  refine ⟨J.map _ (e : R →ₐ[k] S) a', by rw [J.d_map, ha', map_zero],
    J.map _ (e : R →ₐ[k] S) r, ?_⟩
  have h1 := congrArg (J.map _ (e : R →ₐ[k] S)) hr
  rwa [← J.map_comp, AlgEquiv.comp_symm, J.map_id, map_add, map_nsmul, ← J.d_map] at h1

lemma isDivisibleAt_pi {ι : Type u} [Finite ι] {R : ι → Type u} [∀ i, CommRing (R i)]
    [∀ i, Algebra k (R i)] (h : ∀ i, J.IsDivisibleAt N n (R i)) :
    J.IsDivisibleAt N n (∀ i, R i) := by
  intro a ha
  choose a' ha' r hr using fun i => h i (J.map _ (Pi.evalAlgHom k R i) a) (by
    rw [J.d_map, ha, map_zero])
  obtain ⟨b, hb⟩ := (J.bijective_pi (n + 1) R).2 a'
  obtain ⟨s, hs⟩ := (J.bijective_pi n R).2 r
  have hb' (i : ι) : J.map _ (Pi.evalAlgHom k R i) b = a' i := congrFun hb i
  have hs' (i : ι) : J.map _ (Pi.evalAlgHom k R i) s = r i := congrFun hs i
  refine ⟨b, (J.bijective_pi (n + 2) R).1 (funext fun i => ?_), s,
    (J.bijective_pi (n + 1) R).1 (funext fun i => ?_)⟩
  · change J.map _ _ _ = J.map _ _ _
    rw [← J.d_map, hb', ha', map_zero]
  · change J.map _ _ _ = J.map _ _ _
    rw [hr, map_add, map_nsmul, ← J.d_map, hb', hs']

end FlasqueComplex

/-- An algebra that is étale over the line and a domain is no field. -/
lemma not_isField_of_etale_polynomial (K D : Type*) [Field K] [CommRing D] [IsDomain D]
    [Algebra K[X] D] [Algebra.Etale K[X] D] : ¬ IsField D := fun h => by
  let : Field D := h.toField
  let : Algebra K D := Algebra.compHom D (algebraMap K K[X])
  have : IsScalarTower K K[X] D := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType K D := .trans (S := K[X]) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing K D
  have hinj : Function.Injective (algebraMap K[X] D) := FaithfulSMul.algebraMap_injective _ _
  exact transcendental_X K ((isIntegral_algHom_iff (IsScalarTower.toAlgHom K K[X] D) hinj).1
    (Algebra.IsIntegral.isIntegral _)).isAlgebraic

namespace UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution k) {K : Type u} [Field K] [IsAlgClosed K]
  [Algebra k K] {N : ℕ} (hN : (N : K) ≠ 0)

include hN

/-- The first cohomology of units of an affine curve is divisible. -/
theorem isDivisibleAt_of_etale_polynomial (E : Type u) [CommRing E] [Algebra k E] [Algebra K[X] E]
    [IsScalarTower k K[X] E] [Algebra.Etale K[X] E] : J.IsDivisibleAt N 0 E := by
  obtain ⟨ι, _, D, _, _, e, hD⟩ := exists_algEquiv_pi_isDomain K[X] E
  let (i : ι) : Algebra k (D i) := Algebra.compHom _ (algebraMap k K[X])
  have (i : ι) : IsScalarTower k K[X] (D i) := .of_algebraMap_eq' rfl
  refine .of_algEquiv (FlasqueComplex.isDivisibleAt_pi fun i => ?_) (e.symm.restrictScalars k)
  obtain ⟨_, _⟩ := hD i
  have : IsDedekindDomain (D i) := isDedekindDomain_of_formallyUnramified K[X] (D i)
  let : Algebra K (D i) := Algebra.compHom _ (algebraMap K K[X])
  have : IsScalarTower K K[X] (D i) := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType K (D i) := .trans (S := K[X]) inferInstance inferInstance
  let F := FractionRing (D i)
  have := CurveTorsor.isCurveField_of_isDedekindDomain (k := K) F
    (not_isField_of_etale_polynomial K (D i))
  exact fun a ha => J.exists_eq_nsmul_add_d F (fun a => J.exists_d_eq_of_isAlgebraic K F)
    (CurveField.Divisible.exists_pow_eq_classGroup K hN) ha

/-- **The cohomology of roots of unity of an affine curve** over an algebraically closed field
vanishes in degrees at least two. -/
theorem isTorsionBoundary_of_etale_polynomial {E : Type u} [CommRing E] [Algebra k E]
    [Algebra K[X] E] [IsScalarTower k K[X] E] [Algebra.Etale K[X] E] {n : ℕ} {x : J.obj (n + 2) E}
    (hNx : N • x = 0) (hx : J.d (n + 2) E x = 0) : J.IsTorsionBoundary N (n + 2) x := by
  let F := FractionRing K[X]
  have := CurveTorsor.isCurveField_of_isDedekindDomain (k := K) F (Polynomial.not_isField K)
  have h (n : ℕ) : J.ExactAt (n + 1) E :=
    J.exactAt_of_etale_polynomial K F (fun L _ _ _ _ _ _ n x => J.exists_d_eq_of_isAlgebraic K F)
      E n
  refine J.exists_torsion_d_eq (fun h0 => hN (by rw [h0, Nat.cast_zero])) ?_ hNx (h n x hx)
  cases n with
  | zero => exact J.isDivisibleAt_of_etale_polynomial hN E
  | succ n =>
    intro a ha
    obtain ⟨r, rfl⟩ := h n a ha
    exact ⟨0, map_zero _, r, by rw [smul_zero, zero_add]⟩

end UnitsResolution

end StatementNotions.EtaleCohomology
