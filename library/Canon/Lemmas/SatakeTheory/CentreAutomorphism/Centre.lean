/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.SatakeTheory.Centre.Ideal
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.Points

/-!
# Automorphisms of the identity monoidal functor are the centre

For an affine group `G = Spec A` over a field `k` with centre `Z = Spec Az` and a commutative
`k`-algebra `R`, the `R`-linear automorphisms of the `R ⊗ V`, natural in the finite-dimensional
comodule `V`, compatible with tensor products and commuting with the coaction, are exactly the
points of `Z` in `R`.  These are the automorphisms through which two Satake functors differ.

## Main results

* `SatakeTheory.isCentralPoint_iff_commutesWithCoaction`: a point acts by maps of comodules exactly
  when it is central.
* `SatakeTheory.centreAutHom_bijective`: the points of the centre are those automorphisms.
* `SatakeTheory.baseChange_centreAutHom`: naturally in the algebra.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory WithConv FDComod HopfAlgebra LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- An endomorphism of `R ⊗ M` commutes with the coaction extended to `R`. -/
def CommutesWithCoaction (M : FDComod k A) (η : R ⊗[k] M →ₗ[R] R ⊗[k] M) : Prop :=
  M.coact.baseChange R ∘ₗ η =
    (TensorProduct.AlgebraTensorModule.assoc k k R R M A).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.rTensor k A η ∘ₗ
        (TensorProduct.AlgebraTensorModule.assoc k k R R M A).symm.toLinearMap ∘ₗ
          M.coact.baseChange R

/-- Evaluated by functionals, commuting with the coaction is being a map of comodules. -/
theorem commutesWithCoaction_iff (φ : A →ₗ[k] R) (M : FDComod k A) :
    CommutesWithCoaction M (pointAct φ M) ↔
      ∀ ψ : R →ₗ[k] k, act (ψ ∘ₗ φ) M ∈ homSubmodule M M := by
  have key : ∀ (ψ : R →ₗ[k] k) (t : M ⊗[k] A),
      evalScalars (M ⊗[k] A) ψ (TensorProduct.AlgebraTensorModule.assoc k k R R M A
        (TensorProduct.AlgebraTensorModule.rTensor k A (pointAct φ M)
          ((TensorProduct.AlgebraTensorModule.assoc k k R R M A).symm (1 ⊗ₜ[k] t)))) =
        (act (ψ ∘ₗ φ) M).rTensor A t := fun ψ t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m a =>
      rw [TensorProduct.AlgebraTensorModule.assoc_symm_tmul,
        TensorProduct.AlgebraTensorModule.rTensor_tmul, LinearMap.rTensor_tmul,
        ← evalScalars_pointAct]
      generalize pointAct φ M (1 ⊗ₜ[k] m) = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul r p => simp [TensorProduct.smul_tmul']
  refine ⟨fun h ψ => LinearMap.ext fun v => ?_, fun h => ext_one_tmul fun v =>
    ext_evalScalars fun ψ => ?_⟩
  · have h' := congrArg (evalScalars (M ⊗[k] A) ψ) (LinearMap.congr_fun h (1 ⊗ₜ[k] v))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      evalScalars_baseChange, evalScalars_pointAct, key] at h'
    exact h'
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      evalScalars_baseChange, evalScalars_pointAct, key]
    exact LinearMap.congr_fun (h ψ) v

/-- A functional is central for the convolution when its two actions on `A` agree. -/
theorem forall_commute_iff (χ : A →ₗ[k] k) :
    (∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv χ) ψ) ↔ ∀ a,
      TensorProduct.rid k A (χ.lTensor A (Coalgebra.comul a)) =
        TensorProduct.lid k A (χ.rTensor A (Coalgebra.comul a)) := by
  refine ⟨fun h a => ?_, fun h => (act_mem_homSubmodule_iff_commute χ).1 fun M =>
    act_mem_homSubmodule χ (LinearMap.ext h) M⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
  have hr : ∀ z : A ⊗[k] A, ψ (TensorProduct.rid k A (χ.lTensor A z)) =
      LinearMap.mul' k k (TensorProduct.map ψ χ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [mul_comm]
  have hl : ∀ z : A ⊗[k] A, ψ (TensorProduct.lid k A (χ.rTensor A z)) =
      LinearMap.mul' k k (TensorProduct.map χ ψ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  rw [map_sub, hr, hl, sub_eq_zero]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv (h (toConv ψ)).eq.symm) a

/-- **A point acts by maps of comodules exactly when it is central.** -/
theorem isCentralPoint_iff_commutesWithCoaction (g : WithConv (A →ₐ[k] R)) :
    IsCentralPoint g ↔
      ∀ M : FDComod k A, CommutesWithCoaction M (pointAct g.ofConv.toLinearMap M) := by
  have key : ∀ (ψ : R →ₗ[k] k) (z : A ⊗[k] A),
      evalScalars A ψ (Algebra.TensorProduct.map g.ofConv (AlgHom.id k A) z) =
          TensorProduct.lid k A ((ψ ∘ₗ g.ofConv.toLinearMap).rTensor A z) ∧
        evalScalars A ψ (Algebra.TensorProduct.map g.ofConv (AlgHom.id k A)
            (TensorProduct.comm k A A z)) =
          TensorProduct.rid k A ((ψ ∘ₗ g.ofConv.toLinearMap).lTensor A z) := fun ψ z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
    | tmul x y => simp
  have hsep : (∀ a, Algebra.TensorProduct.map g.ofConv (AlgHom.id k A) (comulSkew a) = 0) ↔
      ∀ (ψ : R →ₗ[k] k) (ψ' : WithConv (A →ₗ[k] k)),
        Commute (toConv (ψ ∘ₗ g.ofConv.toLinearMap)) ψ' := by
    simp only [comulSkew, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub,
      sub_eq_zero]
    refine ⟨fun h ψ => (forall_commute_iff _).2 fun a => ?_, fun h a => ext_evalScalars fun ψ => ?_⟩
    · rw [← (key ψ _).1, ← (key ψ _).2, h]
    · rw [(key ψ _).1, (key ψ _).2]
      exact ((forall_commute_iff _).1 (h ψ) a).symm
  rw [isCentralPoint_iff_map_comulSkew, hsep]
  simp only [commutesWithCoaction_iff]
  exact ⟨fun h M ψ => (act_mem_homSubmodule_iff_commute _).2 (h ψ) M,
    fun h ψ => (act_mem_homSubmodule_iff_commute _).1 fun M => h M ψ⟩

variable {Az : Type u} [CommRing Az] [HopfAlgebra k Az] {i : A →ₐc[k] Az}

/-- The automorphisms of the `R ⊗ V` natural in `V`, compatible with tensor products and
commuting with the coaction. -/
def IsCentralAutomorphism (η : ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M) : Prop :=
  (∀ {M N : FDComod k A} (f : M ⟶ N), (Hom.toLinearMap f).baseChange R ∘ₗ (η M).toLinearMap =
      (η N).toLinearMap ∘ₗ (Hom.toLinearMap f).baseChange R) ∧
    IsTensorCompatible (fun M => (η M).toLinearMap) ∧
    ∀ M, CommutesWithCoaction M (η M).toLinearMap

variable (i) in
/-- The action of the points of a subgroup on the `R ⊗ V`. -/
def centreAutHom : HopfAlgebra.Points k Az R →*
    ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M :=
  pointAutHom.comp (restrictPoints k i (CommAlgCat.of k R))

/-- The value of the action of a point of a subgroup. -/
theorem centreAutHom_toLinearMap (z : HopfAlgebra.Points k Az R) (M : FDComod k A) :
    (centreAutHom i z M).toLinearMap =
      pointAct (z.1.ofConv.comp (i : A →ₐ[k] Az)).toLinearMap M :=
  rfl

/-- The points of the centre act by central automorphisms. -/
theorem isCentralAutomorphism_centreAutHom (hi : IsCentreInclusion i)
    (z : HopfAlgebra.Points k Az R) : IsCentralAutomorphism (centreAutHom (A := A) i z) := by
  refine ⟨fun f => pointAutHom_natural _ f, isTensorCompatible_pointAutHom _, fun M => ?_⟩
  rw [centreAutHom_toLinearMap]
  refine (isCentralPoint_iff_commutesWithCoaction
    (toConv (z.1.ofConv.comp (i : A →ₐ[k] Az)))).1 ?_ M
  exact (hi.2.2 R _).1 fun a ha => by
    rw [AlgHom.comp_apply, show (i : A →ₐ[k] Az) a = 0 from ha, map_zero]

/-- The points of the centre act faithfully. -/
theorem centreAutHom_injective (hi : IsCentreInclusion i) :
    Function.Injective (centreAutHom (R := R) i) := fun _ _ h => by
  have h' := pointAutHom_injective h
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun b => ?_))
  obtain ⟨a, rfl⟩ := hi.1 b
  exact AlgHom.congr_fun (congrArg (fun g => g.1.ofConv) h') a

/-- **The central automorphisms are the points of the centre.** -/
theorem exists_centreAutHom_eq (hi : IsCentreInclusion i)
    {η : ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M} (hη : IsCentralAutomorphism η) :
    ∃ z : HopfAlgebra.Points k Az R, centreAutHom i z = η := by
  obtain ⟨hnat, hten, hco⟩ := hη
  obtain ⟨g, rfl⟩ := exists_pointAutHom_eq η hnat hten
  have hc := (isCentralPoint_iff_commutesWithCoaction g.1).2 hco
  have hker : RingHom.ker (i : A →ₐ[k] Az).toRingHom ≤ RingHom.ker g.1.ofConv.toRingHom :=
    fun a ha => (hi.2.2 R g.1.ofConv).2 hc a ha
  refine ⟨HopfAlgebra.Points.ofAlgHom k Az
    (AlgHom.liftOfSurjective (i : A →ₐ[k] Az) hi.1 g.1.ofConv hker),
    congrArg pointAutHom (Units.ext (WithConv.ofConv_injective ?_))⟩
  exact AlgHom.liftOfSurjective_comp _ hi.1 _ hker

/-- **The points of the centre are exactly the automorphisms of the identity monoidal functor.** -/
theorem centreAutHom_bijective (hi : IsCentreInclusion i) :
    Function.Bijective fun z : HopfAlgebra.Points k Az R =>
      (⟨centreAutHom i z, isCentralAutomorphism_centreAutHom hi z⟩ :
        {η : ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M // IsCentralAutomorphism η}) :=
  ⟨fun _ _ h => centreAutHom_injective hi (congrArg Subtype.val h), fun η =>
    (exists_centreAutHom_eq hi η.2).imp fun _ h => Subtype.ext h⟩

/-- The action of the centre is natural in the algebra. -/
theorem baseChange_centreAutHom {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (z : HopfAlgebra.Points k Az R) (M : FDComod k A) (x : R ⊗[k] M) :
    f.toLinearMap.rTensor M (centreAutHom i z M x) =
      centreAutHom i (HopfAlgebra.pointsMap k Az f z) M (f.toLinearMap.rTensor M x) :=
  baseChange_pointAutHom f _ M x

end SatakeTheory

end
