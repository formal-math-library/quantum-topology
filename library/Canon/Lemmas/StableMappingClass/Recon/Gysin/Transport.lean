/-
Cohomology along continuous maps between spaces in any universes.
-/
import Canon.Lemmas.SingularCohomology.GysinPolynomial
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.UniverseTransfer
import Canon.Lemmas.StableMappingClass.Recon.Gysin.FreeGeneration

/-!
# Cohomology along maps between universes

The pull-back of cochains along a continuous map between spaces in any universes gives a pull-back
of cohomology classes and of cohomology rings.  It is the usual one inside a universe, it is
functorial, and it is bijective along a homeomorphism, so free generation passes to a small copy
of a space.

## Main definitions

* `StableMappingClass.cohomologyTransport`, `StableMappingClass.cohomologyRingTransport`.

## Main results

* `StableMappingClass.bijective_cohomologyTransport`,
  `StableMappingClass.cohomologyTransport_cohomologyTransport`.
* `StableMappingClass.isFreelyGeneratedAt_transport`.
-/

universe u v r w

open CategoryTheory Simplicial Opposite DirectSum

noncomputable section

namespace StableMappingClass

open AlgebraicTopology

variable (R : Type r) [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type v}
  [TopologicalSpace Y]

/-- Cocycles go to cocycles. -/
def cocycleTransport (f : C(X, Y)) (n : ℕ) :
    singularCocyclesB R Y R n →ₗ[R] singularCocyclesB R X R n :=
  ((singularCochainTransport R f n).comp (singularCocyclesB R Y R n).subtype).codRestrict _
    fun φ => singularCochainTransport_mem_singularCocyclesB f φ.2

/-- Coboundaries go to coboundaries. -/
theorem singularCochainTransport_mem_singularCoboundariesB (f : C(X, Y)) {n : ℕ}
    {φ : singularCochain Y R n} (hφ : φ ∈ singularCoboundariesB R Y R n) :
    singularCochainTransport R f n φ ∈ singularCoboundariesB R X R n := by
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff] at hφ ⊢
    rw [hφ, map_zero]
  | succ m =>
    rw [mem_singularCoboundaries_succ_iff] at hφ ⊢
    obtain ⟨ψ, rfl⟩ := hφ
    exact ⟨_, (singularCochainTransport_singularCoboundary f m ψ).symm⟩

/-- The pull-back of cohomology classes between universes. -/
def cohomologyTransport (f : C(X, Y)) (n : ℕ) :
    singularCohomologyB R Y R n →ₗ[R] singularCohomologyB R X R n :=
  Submodule.mapQ _ _ (cocycleTransport R f n) fun _ hφ =>
    singularCochainTransport_mem_singularCoboundariesB R f hφ

variable {R}

/-- Inside a universe it is the pull-back. -/
theorem cohomologyTransport_eq_map {Y' : Type u} [TopologicalSpace Y'] (f : C(X, Y')) (n : ℕ) :
    cohomologyTransport R f n = singularCohomologyB.map R R n f := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

/-- The pull-back is functorial. -/
theorem cohomologyTransport_cohomologyTransport {Z : Type w} [TopologicalSpace Z] (g : C(Y, Z))
    (f : C(X, Y)) {n : ℕ} (a : singularCohomologyB R Z R n) :
    cohomologyTransport R f n (cohomologyTransport R g n a) =
      cohomologyTransport R (g.comp f) n a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  change φ.1 (SingularSimplex.ofMap (g.comp (SingularSimplex.toMap
    (SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ)))))) = _
  rw [SingularSimplex.toMap_ofMap]
  rfl

/-- The pull-back along a homeomorphism is bijective. -/
theorem bijective_cohomologyTransport (e : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (cohomologyTransport R (e : C(X, Y)) n) := by
  have h : ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
      (g : C(Y, X)), f.comp g = ContinuousMap.id Y →
      ∀ a : singularCohomologyB R Y R n,
        cohomologyTransport R g n (cohomologyTransport R f n a) = a := fun f g hfg a => by
    rw [cohomologyTransport_cohomologyTransport, hfg, cohomologyTransport_eq_map,
      singularCohomologyB.map_id]
    rfl
  refine Function.bijective_iff_has_inverse.2 ⟨cohomologyTransport R (e.symm : C(Y, X)) n,
    h (e : C(X, Y)) (e.symm : C(Y, X)) (ContinuousMap.ext e.apply_symm_apply), fun a => ?_⟩
  rw [cohomologyTransport_cohomologyTransport,
    show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
      ContinuousMap.ext e.symm_apply_apply,
    cohomologyTransport_eq_map, singularCohomologyB.map_id]
  rfl

/-- The pull-back respects products. -/
theorem cohomologyTransport_cupProductB (f : C(X, Y)) {p q : ℕ}
    (a : singularCohomologyB R Y R p) (b : singularCohomologyB R Y R q) :
    cohomologyTransport R f (p + q) (cupProductB (LinearMap.mul R R) a b) =
      cupProductB (LinearMap.mul R R) (cohomologyTransport R f p a)
        (cohomologyTransport R f q b) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (singularCochainTransport_cochainCupAux f (LinearMap.mul R R) p q (p + q) φ.1 ψ.1))

variable (R) in
/-- The pull-back of cohomology rings between universes. -/
def cohomologyRingTransport (f : C(X, Y)) :
    (⨁ n, singularCohomologyB R Y R n) →ₐ[R] ⨁ n, singularCohomologyB R X R n :=
  DirectSum.toAlgebra R (fun n => singularCohomologyB R Y R n)
    (fun n => (DirectSum.lof R ℕ (fun k => singularCohomologyB R X R k) n).comp
      (cohomologyTransport R f n))
    (by rfl)
    (fun {i j} a b => by
      show DirectSum.of (fun k => singularCohomologyB R X R k) (i + j)
          (cohomologyTransport R f (i + j) (cupProductB (LinearMap.mul R R) a b)) = _
      rw [cohomologyTransport_cupProductB]
      exact (DirectSum.of_mul_of _ _).symm)

/-- The pull-back of a homogeneous element. -/
theorem cohomologyRingTransport_of (f : C(X, Y)) (n : ℕ) (a : singularCohomologyB R Y R n) :
    cohomologyRingTransport R f (DirectSum.of (fun k => singularCohomologyB R Y R k) n a) =
      DirectSum.of (fun k => singularCohomologyB R X R k) n (cohomologyTransport R f n a) :=
  DirectSum.toAddMonoid_of
    (fun k => ((DirectSum.lof R ℕ (fun j => singularCohomologyB R X R j) k).comp
      (cohomologyTransport R f k)).toAddMonoidHom) n a

/-- The component of a pull-back. -/
theorem cohomologyRingTransport_apply (f : C(X, Y)) (a : ⨁ n, singularCohomologyB R Y R n)
    (n : ℕ) : cohomologyRingTransport R f a n = cohomologyTransport R f n (a n) := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of k x =>
    rw [cohomologyRingTransport_of]
    rcases eq_or_ne k n with rfl | hkn
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hkn.symm, DirectSum.of_eq_of_ne _ _ _ hkn.symm, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- The pull-back of rings is functorial. -/
theorem cohomologyRingTransport_cohomologyRingTransport {Z : Type w} [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (a : ⨁ n, singularCohomologyB R Z R n) :
    cohomologyRingTransport R f (cohomologyRingTransport R g a) =
      cohomologyRingTransport R (g.comp f) a :=
  DirectSum.ext_component R fun n => by
    simp only [← DirectSum.apply_eq_component, cohomologyRingTransport_apply,
      cohomologyTransport_cohomologyTransport]

/-- Inside a universe the pull-back of rings is the usual one. -/
theorem cohomologyRingTransport_eq_map {Y' : Type u} [TopologicalSpace Y'] (f : C(X, Y')) :
    cohomologyRingTransport R f = singularCohomologyRingMap R f :=
  DirectSum.algHom_ext R _ fun n a => by
    rw [cohomologyRingTransport_of, singularCohomologyRingMap_of, cohomologyTransport_eq_map]

/-- **Free generation passes along a map bijective in the degree**, between universes. -/
theorem isFreelyGeneratedAt_transport {σ : Type*} {wt : σ → ℕ} {hwt : ∀ i, Even (wt i)}
    {v : ∀ i, singularCohomologyB R Y R (wt i)} {f : C(X, Y)} {n : ℕ}
    (hf : Function.Bijective (cohomologyTransport R f n)) :
    IsFreelyGeneratedAt R wt hwt (fun i => cohomologyTransport R f (wt i) (v i)) n ↔
      IsFreelyGeneratedAt R wt hwt v n := by
  have key : ∀ P, evenEval R wt hwt (fun i => cohomologyTransport R f (wt i) (v i)) P =
      cohomologyRingTransport R f (evenEval R wt hwt v P) := fun P =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := evenEval R wt hwt fun i => cohomologyTransport R f (wt i) (v i))
      (g := (cohomologyRingTransport R f).comp (evenEval R wt hwt v)) fun i => by
      rw [AlgHom.comp_apply, evenEval_X, evenEval_X, cohomologyRingTransport_of]) P
  have h : (fun P : MvPolynomial.weightedHomogeneousSubmodule R wt n =>
      evenEval R wt hwt (fun i => cohomologyTransport R f (wt i) (v i)) P.1 n) =
      cohomologyTransport R f n ∘ fun P : MvPolynomial.weightedHomogeneousSubmodule R wt n =>
        evenEval R wt hwt v P.1 n := funext fun P => by
    rw [key, cohomologyRingTransport_apply]
    rfl
  rw [IsFreelyGeneratedAt, IsFreelyGeneratedAt, h]
  exact Function.Bijective.of_comp_iff' hf _

end StableMappingClass
