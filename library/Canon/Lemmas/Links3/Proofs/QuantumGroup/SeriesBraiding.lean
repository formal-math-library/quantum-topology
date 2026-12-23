import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.Category
import Canon.Published3.QuantumGroup.SeriesBraiding

/-!
# The braiding of an invariant series on weight representations

Over the ring of formal power series and at the parameter one a weight representation of a root
datum is a topologically free module of a Lie algebra: it can be identified with a module `M[[ℏ]]`
of formal series.  To an invertible invariant series the proofs attach a braiding
`Canon.WeightRepresentation.seriesBraiding` of weight representations.  The identifications carry it
to the official braiding.

## Main results

* `Published3.Links.SeriesBraiding.exists_identification`: there is an identification.
* `Published3.Links.SeriesBraiding.seriesBraiding_eq`: the braidings agree.
-/

noncomputable section

universe u v

open FormalHom (Series)
open TopologicallyFreeLieModule (actLeg₂ act₂ actSeries₂)
open Canon Canon.WeightRepresentation Canon.FiniteType

open scoped TensorProduct

namespace Published3.Links.SeriesBraiding

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra endAlgebra_isScalarTower

section Series

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

/-- The constant series of a finite basis are a basis of the module of formal series. -/
def seriesBasis {J : Type*} [Finite J] (b : Module.Basis J k M) :
    Module.Basis J (PowerSeries k) (Series M) :=
  .ofEquivFun (.ofBijective (Series.coord b) ⟨Series.coord_injective b, fun _ =>
    Series.exists_coord_eq b fun _ => Set.toFinite _⟩)

private theorem seriesBasis_apply {J : Type*} [Finite J] (b : Module.Basis J k M) (i : J) :
    seriesBasis b i = Series.mk (Pi.single 0 (b i)) := by
  classical
  rw [seriesBasis, Module.Basis.coe_ofEquivFun]
  exact (LinearEquiv.symm_apply_eq _).2 (Series.coord_single b i).symm

variable [Module.Free k M] [Module.Finite k M] [Module.Free k N] [Module.Finite k N]

private theorem free_series : Module.Free (PowerSeries k) (Series M) :=
  .of_basis (seriesBasis (Module.Free.chooseBasis k M))

private theorem finite_series : Module.Finite (PowerSeries k) (Series M) :=
  .of_basis (seriesBasis (Module.Free.chooseBasis k M))

variable (k M N) in
/-- For finite free modules `M[[ℏ]] ⊗ N[[ℏ]]` is `(M ⊗ N)[[ℏ]]`. -/
theorem lift_tmulBilin_bijective :
    Function.Bijective (TensorProduct.lift (Series.tmulBilin k M N)) := by
  let b := Module.Free.chooseBasis k M
  let c := Module.Free.chooseBasis k N
  let d := ((seriesBasis b).tensorProduct (seriesBasis c)).equiv
    (seriesBasis (b.tensorProduct c)) (Equiv.refl _)
  have h : TensorProduct.lift (Series.tmulBilin k M N) = d.toLinearMap :=
    ((seriesBasis b).tensorProduct (seriesBasis c)).ext fun i => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply',
        TensorProduct.lift.tmul, seriesBasis_apply, seriesBasis_apply, seriesBasis_apply,
        Series.tmulBilin_apply, Series.tmul_mk_single, Equiv.refl_apply,
        Module.Basis.tensorProduct_apply']
  rw [h]
  exact d.bijective

variable {V W : Type*} [AddCommGroup V] [Module (PowerSeries k) V] [AddCommGroup W]
  [Module (PowerSeries k) W]

/-- The tensor product of two modules identified with `M[[ℏ]]` and `N[[ℏ]]`, identified with
`(M ⊗ N)[[ℏ]]`: the tensor `v ⊗ w` goes to the product of the formal series of `v` and `w`. -/
def tensorEquiv (e : V ≃ₗ[PowerSeries k] Series M) (f : W ≃ₗ[PowerSeries k] Series N) :
    V ⊗[PowerSeries k] W ≃ₗ[PowerSeries k] Series (M ⊗[k] N) :=
  (TensorProduct.congr e f).trans (.ofBijective _ (lift_tmulBilin_bijective k M N))

variable {e : V ≃ₗ[PowerSeries k] Series M} {f : W ≃ₗ[PowerSeries k] Series N}

/-- An endomorphism of the left factor. -/
private theorem tensorEquiv_rTensor {A : Module.End (PowerSeries k) V}
    {a : PowerSeries (Module.End k M)} (h : ∀ v, e (A v) = Series.endEquiv a (e v)) :
    (tensorEquiv e f).toLinearMap ∘ₗ A.rTensor W =
      Series.endEquiv (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k M N) a) ∘ₗ
        (tensorEquiv e f).toLinearMap :=
  TensorProduct.ext' fun v w => (congrArg (Series.tmul k · (f w)) (h v)).trans
    (Series.endEquiv_rTensor_tmul a (e v) (f w)).symm

/-- An endomorphism of the right factor. -/
private theorem tensorEquiv_lTensor {A : Module.End (PowerSeries k) W}
    {a : PowerSeries (Module.End k N)} (h : ∀ w, f (A w) = Series.endEquiv a (f w)) :
    (tensorEquiv e f).toLinearMap ∘ₗ A.lTensor V =
      Series.endEquiv (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k N M) a) ∘ₗ
        (tensorEquiv e f).toLinearMap :=
  TensorProduct.ext' fun v w => (congrArg (Series.tmul k (e v)) (h w)).trans
    (Series.endEquiv_lTensor_tmul a (e v) (f w)).symm

/-- The exchange of the factors. -/
private theorem tensorEquiv_comm (t : V ⊗[PowerSeries k] W) :
    tensorEquiv f e (TensorProduct.comm (PowerSeries k) V W t) =
      Series.ofHom (FormalHom.const (TensorProduct.comm k M N).toLinearMap)
        (tensorEquiv e f t) := by
  refine LinearMap.congr_fun (f := (tensorEquiv f e).toLinearMap ∘ₗ
    (TensorProduct.comm (PowerSeries k) V W).toLinearMap) (g := Series.ofHom _ ∘ₗ
      (tensorEquiv e f).toLinearMap) (TensorProduct.ext' fun v w => ?_) t
  refine Series.ext (funext fun n => Eq.trans ?_
    (congrFun (FormalHom.applySeries_const _ (Series.tmul k (e v) (f w)).coeff) n).symm)
  rw [Series.coeff_tmul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  rfl

end Series

attribute [local instance] free_series finite_series

section Invariant

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The series of endomorphisms of `M` as endomorphisms of `M[[ℏ]]`. -/
def endHom (M : Type*) [AddCommGroup M] [Module k M] :
    PowerSeries (Module.End k M) →ₐ[k] Module.End (PowerSeries k) (Series M) :=
  AlgHom.mk' Series.endEquiv.toRingHom fun c a =>
    (Series.endEquiv_smul c a).trans (endAlgebra_smul c _).symm

/-- The value of a series at the official action is the official action of the series. -/
private theorem adicEval_endHom (M N : TopologicallyFreeLieModule k g) [Module.Finite k M.V]
    [Module.Finite k N.V] (u : PowerSeries (EnvelopingPower k g 2)) :
    adicEval ((endHom (M.V ⊗[k] N.V)).comp (act₂ M N)) u = Series.endEquiv (actSeries₂ M N u) := by
  let Φ : PowerSeries (EnvelopingPower k g 2) →ₐ[k]
      Module.End (PowerSeries k) (Series (M.V ⊗[k] N.V)) :=
    { (Series.endEquiv.toRingHom).comp (actSeries₂ M N) with
      commutes' := fun c => (congrArg Series.endEquiv ((congrArg (actSeries₂ M N)
        PowerSeries.algebraMap_apply).trans ((PowerSeries.extend_C _ _).trans
          ((act₂ M N).commutes c)))).trans ((endHom (M.V ⊗[k] N.V)).commutes c) }
  refine (AlgHom.congr_fun (adicEval_eq ((endHom (M.V ⊗[k] N.V)).comp (act₂ M N)) Φ
    (fun a => congrArg Series.endEquiv (PowerSeries.extend_C _ a)) ?_) u).symm
  have h := Series.endEquiv_map_algebraMap (V := M.V ⊗[k] N.V) (PowerSeries.X : PowerSeries k)
  rw [PowerSeries.map_X, Algebra.algebraMap_eq_smul_one] at h
  exact (congrArg Series.endEquiv (PowerSeries.extend_X _)).trans h

/-- The coefficients of an invariant series are invariant. -/
theorem coeff_mem_invariants {n : ℕ} {u : PowerSeries (EnvelopingPower k g n)}
    (hu : IsInvariantSeries u) (m : ℕ) :
    PowerSeries.coeff m u ∈ UniversalEnvelopingAlgebra.invariants k g n := by
  rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  rw [UniversalEnvelopingAlgebra.diag, UniversalEnvelopingAlgebra.legSum_apply]
  exact hu m x

end Invariant

variable {k : Type u} [Field k] [CharZero k] {I : Type u} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type u} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)

/-- A weight representation at the parameter one can be identified with a topologically free module
of the Lie algebra that acts on it. -/
theorem exists_identification (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    ∃ (M : TopologicallyFreeLieModule k (D.lieAlgebra k × (ι → k)))
      (e : V.space ≃ₗ[PowerSeries k] Series M.V), Module.Finite k M.V ∧
        ∀ x v, e (extendedAction V b hD x v) = M.toEnd x (e v) := by
  let J := Module.Free.ChooseBasisIndex (PowerSeries k) V.space
  let e : V.space ≃ₗ[PowerSeries k] Series (J → k) :=
    (Module.Free.chooseBasis (PowerSeries k) V.space).equiv (seriesBasis (Pi.basisFun k J))
      (Equiv.refl J)
  let ρ (x : D.lieAlgebra k × (ι → k)) : Module.End (PowerSeries k) (Series (J → k)) :=
    e.conj (extendedAction V b hD x)
  refine ⟨{ V := J → k
            toEnd := AddMonoidHom.mk' ρ fun x y => ?_
            toEnd_smul := fun c x => ?_
            toEnd_lie := fun x y => ?_ }, e, (inferInstance : Module.Finite k (J → k)),
              fun x v => ?_⟩
  · change e.conj _ = e.conj _ + e.conj _
    rw [map_add, map_add]
  · change e.conj _ = PowerSeries.C c • e.conj _
    rw [map_smul, endAlgebra_smul, map_smul]
  · change e.conj _ = e.conj _ * e.conj _ - e.conj _ * e.conj _
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub]
    exact congrArg₂ (· - ·) (e.conj_comp _ _) (e.conj_comp _ _)
  · exact (congrArg _ (congrArg _ (e.symm_apply_apply v).symm)).trans
      (e.conj_apply_apply _ _).symm

variable {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
  {M N : TopologicallyFreeLieModule k (D.lieAlgebra k × (ι → k))} [Module.Finite k M.V]
  [Module.Finite k N.V] {e : V.space ≃ₗ[PowerSeries k] Series M.V}
  {f : W.space ≃ₗ[PowerSeries k] Series N.V}

/-- The identifications carry the action of the tensor square of the enveloping algebra to the
official one. -/
private theorem tensorEquiv_pairEval
    (he : ∀ x v, e (extendedAction V b hD x v) = M.toEnd x (e v))
    (hf : ∀ x w, f (extendedAction W b hD x w) = N.toEnd x (f w))
    (a : EnvelopingPower k (D.lieAlgebra k × (ι → k)) 2) :
    (tensorEquiv e f).toLinearMap ∘ₗ pairEval b hD V W a =
      ((endHom (M.V ⊗[k] N.V)).comp (act₂ M N)) a ∘ₗ (tensorEquiv e f).toLinearMap := by
  refine intertwine_of_legs (fun i x => ?_) a
  have h : act₂ M N (leg i x) = actLeg₂ M N i (UniversalEnvelopingAlgebra.ι k x) :=
    PiTensorProduct.liftCommute_single _ _ _ _
  rw [AlgHom.comp_apply, h]
  have h₁ : ∀ v, e (extendedAction V b hD x v) = Series.endEquiv (M.ρ x) (e v) := fun v => by
    rw [he, M.ρ_apply, RingEquiv.apply_symm_apply]
  have h₂ : ∀ w, f (extendedAction W b hD x w) = Series.endEquiv (N.ρ x) (f w) := fun w => by
    rw [hf, N.ρ_apply, RingEquiv.apply_symm_apply]
  fin_cases i
  · refine ((congrArg _ (pairEval_leg V W x).1).trans (tensorEquiv_rTensor h₁)).trans ?_
    rw [← M.act_ι]
    rfl
  · refine ((congrArg _ (pairEval_leg V W x).2).trans (tensorEquiv_lTensor h₂)).trans ?_
    rw [← N.act_ι]
    rfl

/-- **The braidings of an invariant series agree.** Identifications of two weight representations
with topologically free modules carry the braiding of an invertible invariant series to the official
one. -/
theorem seriesBraiding_eq (he : ∀ x v, e (extendedAction V b hD x v) = M.toEnd x (e v))
    (hf : ∀ x w, f (extendedAction W b hD x w) = N.toEnd x (f w))
    (E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) 2))ˣ)
    (hE : IsInvariantSeries E.val) :
    (tensorEquiv f e).toLinearMap ∘ₗ
        (WeightRepresentation.seriesBraiding b hD V W E hE).hom.toLinearMap =
      Series.ofHom (TopologicallyFreeLieModule.seriesBraiding E.val (coeff_mem_invariants hE)
        M N).1 ∘ₗ (tensorEquiv e f).toLinearMap := by
  have h := adicEval_intertwine _ _ _ (tensorEquiv_pairEval b hD he hf) E.val
  rw [adicEval_endHom] at h
  refine LinearMap.ext fun t => (tensorEquiv_comm (e := e) (f := f) _).trans ?_
  exact (congrArg _ (LinearMap.congr_fun h t)).trans
    (LinearMap.congr_fun (Series.ofHom_comp _ _) _).symm

end Published3.Links.SeriesBraiding
