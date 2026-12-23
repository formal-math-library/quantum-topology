import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Tangent vectors at points of affine schemes

The tangent vectors at a point with values in an algebra are the derivations along a homomorphism.
They form a module, with the values of the coordinate derivations as a basis, and maps that are
formally smooth are surjective on them.

## Main definitions

* `DerivedGeometry.tangentVectors`: the tangent vectors at a point.
* `DerivedGeometry.CoordinateSystem.tangentVector`: the values of the coordinate derivations.

## Main results

* `DerivedGeometry.exists_tangentVector_comp_eq`: smooth maps are surjective on tangent vectors.
* `DerivedGeometry.CoordinateSystem.eq_sum_tangentVector`: tangent vectors in coordinates.
* `DerivedGeometry.exists_derivations_of_smooth`: tangent vectors of smooth algebras.
-/

noncomputable section

namespace DerivedGeometry

universe v

variable {k R S K : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [CommRing K] [Algebra k K]

/-- The tangent vectors at a point: the derivations along a homomorphism. -/
def tangentVectors (q : R →ₐ[k] K) : Submodule K (R →ₗ[k] K) where
  carrier := {D | ∀ a b, D (a * b) = q a * D b + q b * D a}
  add_mem' {D E} hD hE a b := by
    simp only [LinearMap.add_apply, hD a b, hE a b]
    ring
  zero_mem' a b := by simp
  smul_mem' c D hD a b := by
    simp only [LinearMap.smul_apply, hD a b, smul_eq_mul]
    ring

theorem comp_mem_tangentVectors (m : R →ₐ[k] S) {q : S →ₐ[k] K} {D : S →ₗ[k] K}
    (hD : D ∈ tangentVectors q) {p : R →ₐ[k] K} (hp : ∀ a, q (m a) = p a) :
    D ∘ₗ m.toLinearMap ∈ tangentVectors p := fun a b => by
  simp [hD (m a) (m b), hp]

/-- **Smooth maps are surjective on tangent vectors**. -/
theorem exists_tangentVector_comp_eq {m : R →ₐ[k] S} (hm : m.toRingHom.FormallySmooth)
    (q : S →ₐ[k] K) {D : R →ₗ[k] K} (hD : D ∈ tangentVectors (q.comp m)) :
    ∃ E ∈ tangentVectors q, E ∘ₗ m.toLinearMap = D := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  let φ : R →+* DualNumber K :=
    { toFun := fun a => .inl (q (m a)) + .inr (D a)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by ext <;> simp [hD a b, mul_comm (D a)]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  let := m.toRingHom.toAlgebra
  let := (q.comp m).toRingHom.toAlgebra
  let := φ.toAlgebra
  have : Algebra.FormallySmooth R S := hm
  let f : S →ₐ[R] K := { q.toRingHom with commutes' := fun _ => rfl }
  let g : DualNumber K →ₐ[R] K :=
    { (TrivSqZeroExt.fstHom K K K).toRingHom with
      commutes' := fun r => by
        change (TrivSqZeroExt.inl (q (m r)) + TrivSqZeroExt.inr (D r)).fst = q (m r)
        simp }
  have hg : Function.Surjective g := fun x => ⟨.inl x, TrivSqZeroExt.fst_inl K x⟩
  have hg2 : IsNilpotent (RingHom.ker (g : DualNumber K →+* K)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq K K⟩
  let l := Algebra.FormallySmooth.liftOfSurjective f g hg hg2
  have hl (x : S) : (l x).fst = q x := Algebra.FormallySmooth.liftOfSurjective_apply f g hg hg2 x
  have hm' (a : R) : l (m a) = φ a := l.commutes a
  refine ⟨{ toFun := fun x => (l x).snd
            map_add' := fun x y => by simp
            map_smul' := fun a x => ?_ }, fun x y => ?_, LinearMap.ext fun a => ?_⟩
  · have h2 := hm' (algebraMap k R a)
    rw [AlgHom.commutes] at h2
    have h3 : D (algebraMap k R a) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    simp [Algebra.smul_def, h2, φ, h3]
  · simp [hl, mul_comm (l x).snd]
  · change (l (m a)).snd = D a
    rw [hm']
    simp [φ]

namespace CoordinateSystem

variable {ι : Type*} (c : CoordinateSystem k R ι)

/-- The value of a coordinate derivation at a point. -/
def tangentVector (q : R →ₐ[k] K) (l : ι) : tangentVectors q :=
  ⟨q.toLinearMap ∘ₗ (c.deriv l : R →ₗ[k] R), fun a b => by simp⟩

/-- **Tangent vectors in coordinates**. -/
theorem eq_sum_tangentVector [Fintype ι] (q : R →ₐ[k] K) (D : tangentVectors q) :
    D = ∑ l, (D : R →ₗ[k] K) (c.coord l) • c.tangentVector q l := by
  classical
  let := q.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun a => (q.commutes a).symm
  let d (E : tangentVectors q) : Derivation k R K := Derivation.mk' E.1 E.2
  have h : d D = d (∑ l, (D : R →ₗ[k] K) (c.coord l) • c.tangentVector q l) :=
    c.derivation_ext fun i => by
      change D.1 (c.coord i) = (∑ l, D.1 (c.coord l) • c.tangentVector q l).1 (c.coord i)
      simp [tangentVector, LinearMap.sum_apply]
  exact Subtype.ext (LinearMap.ext fun a => Derivation.congr_fun h a)

end CoordinateSystem

variable (k R) in
/-- **Tangent vectors of a smooth algebra** are combinations of the values of derivations. -/
theorem exists_derivations_of_smooth [Algebra.Smooth k R] :
    ∃ (s : Finset R) (d : s → Derivation k R R), ∀ {K : Type v} [CommRing K] [Algebra k K]
      (q : R →ₐ[k] K) (E : tangentVectors q) (a : R), E.1 a = ∑ b, q (d b a) * E.1 b := by
  classical
  have hfg : (Submodule.span R (Set.range (KaehlerDifferential.D k R))).FG := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Module.Finite.fg_top
  obtain ⟨t, ht, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  rw [← Set.image_univ] at ht
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 ht
  rw [KaehlerDifferential.span_range_derivation, Finset.coe_image] at hs
  let π := Finsupp.linearCombination R fun b : s => KaehlerDifferential.D k R b
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hs]
    congr 1
    ext
    simp
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨s, fun b => (Finsupp.lapply b ∘ₗ σ).compDer (KaehlerDifferential.D k R),
    fun {K} _ _ q E a => ?_⟩
  let := q.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun a => (q.commutes a).symm
  let e := (Derivation.mk' E.1 E.2 : Derivation k R K).liftKaehlerDifferential
  have he (b : R) : e (KaehlerDifferential.D k R b) = E.1 b :=
    Derivation.liftKaehlerDifferential_comp_D _ b
  have h := LinearMap.congr_fun hσ (KaehlerDifferential.D k R a)
  have h1 := congrArg e h
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, LinearMap.id_apply, he] at h1
  rw [← h1, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, he]
  rfl

end DerivedGeometry
