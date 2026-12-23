import Canon.NumberTheory.GaloisCohomology.Selmer
import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Canon.RingTheory.CompleteIntersection.NumericalCriterion
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.Instances.Matrix

noncomputable section

universe u v

open CategoryTheory MonoidalCategory IsLocalRing Matrix.GeneralLinearGroup

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  {hA : Continuous fun p : G × A ↦ A.ρ p.1 p.2}

def toCocycles₁ : (inhomogeneousCochains A hA).cycles 1 →ₗ[k] groupCohomology.cocycles₁ A where
  toFun z := ⟨fun g ↦ (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z)
      fun _ ↦ g, (groupCohomology.mem_cocycles₁_iff _).2 fun g h ↦ by
    have hz := congrArg (fun φ ↦ (show C(Fin 2 → G, A) from φ.hom z) ![g, h])
      ((inhomogeneousCochains A hA).iCycles_d 1 2)
    change (_root_.inhomogeneousCochains.d A 1).hom
      (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z) ![g, h] = 0 at hz
    have e1 : (fun i : Fin 1 ↦ ![g, h] i.succ) = fun _ ↦ h :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    have e2 : Fin.contractNth 0 (· * ·) ![g, h] = fun _ ↦ g * h :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    have e3 : Fin.contractNth 1 (· * ·) ![g, h] = fun _ ↦ g :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [_root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two] at hz
    simp only [e1, e2, e3, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, zero_add, pow_one,
      Nat.reduceAdd, neg_one_sq, neg_smul, one_smul] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    abel⟩
  map_add' z w := Subtype.ext <| funext fun g ↦ by
    simp only [map_add]
    rfl
  map_smul' r z := Subtype.ext <| funext fun g ↦ by
    simp only [map_smul, RingHom.id_apply]
    rfl

end ContinuousCohomology

abbrev CompleteLocalNoetherianAlgCat (O : Type u) [CommRing O] :=
  ObjectProperty.FullSubcategory fun A : CommAlgCat.{v} O ↦ Algebra.IsCompleteLocalNoetherian O A

namespace Algebra

variable (O : Type u) [CommRing O]

structure IsFreeCompleteIntersection (A : Type v) [CommRing A] [Algebra O A] : Prop
    extends IsCompleteIntersection O A where
  free : Module.Free O A

end Algebra

namespace Representation

variable {O G M : Type u} [CommRing O] [Group G] [AddCommGroup M] [Module O M]

def IsObjectOf [TopologicalSpace O] [TopologicalSpace G] [TopologicalSpace M]
    (ρ : Representation O G M) (P : ObjectProperty (ProfiniteOGRep.{u, u, u} O G)) : Prop :=
  ∃ X : ProfiniteOGRep.{u, u, u} O G, P X ∧
    ∃ e : X.obj.V ≃L[O] M, ∀ g x, e (X.obj.ρ g x) = ρ g (e x)

def cocycleExtension (ρ : Representation O G M)
    (c : groupCohomology.cocycles₁ (Rep.of (ρ.linHom ρ))) : Representation O G (M × M) where
  toFun g := (ρ g).prodMap (ρ g) +
    LinearMap.inl O M M ∘ₗ ((c g : M →ₗ[O] M) ∘ₗ ρ g) ∘ₗ LinearMap.snd O M M
  map_one' := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;>
      simp only [map_one, LinearMap.prodMap_one, groupCohomology.cocycles₁_map_one,
        LinearMap.zero_comp, LinearMap.comp_zero, add_zero, Module.End.one_apply]
  map_mul' g h := by
    have hc : (c (g * h) : M →ₗ[O] M) = ρ g ∘ₗ (c h : M →ₗ[O] M) ∘ₗ ρ g⁻¹ + c g :=
      (groupCohomology.mem_cocycles₁_iff _).1 c.2 g h
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;>
      simp only [map_mul, hc, LinearMap.add_apply, LinearMap.prodMap_apply, Module.End.mul_apply,
        LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd, Function.comp_apply,
        Representation.inv_self_apply, Prod.mk_add_mk, add_zero, map_add, add_assoc]

end Representation

namespace Matrix.GeneralLinearGroup

def IsObjectOf {O G R : Type u} [CommRing O] [TopologicalSpace O] [Group G] [TopologicalSpace G]
    [CommRing R] [IsLocalRing R] [Algebra O R] {d : ℕ} (ρ : G →* GL (Fin d) R)
    (P : ObjectProperty (ProfiniteOGRep.{u, u, u} O G)) : Prop :=
  letI : TopologicalSpace R := (maximalIdeal R).adicTopology
  (toRepresentation O ρ).IsObjectOf P

def IsWellPlaced {O G R : Type*} [CommRing O] [Monoid G] [CommRing R] [Algebra O R] {r d : ℕ}
    (g : Fin r → G) (A : Fin r → Matrix (Fin d) (Fin d) O)
    (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O)) (ρ : G →* GL (Fin d) R) : Prop :=
  (fun i ↦ (ρ (g i) : Matrix (Fin d) (Fin d) R) - (A i).map (algebraMap O R)) ∈
    Submodule.span R ((fun v i ↦ (v i).map (algebraMap O R)) ''
      (V : Set (Fin r → Matrix (Fin d) (Fin d) O)))

section AdZero

variable {O G : Type u} [CommRing O] [Group G] {d : ℕ}

def adZero (ρ : G →* GL (Fin d) O) :
    Subrepresentation ((toRepresentation O ρ).linHom (toRepresentation O ρ)) where
  toSubmodule := LinearMap.ker (LinearMap.trace O (Fin d → O))
  apply_mem_toSubmodule g φ hφ := by
    have h : (φ ∘ₗ toRepresentation O ρ g⁻¹) ∘ₗ toRepresentation O ρ g = φ :=
      LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, Representation.inv_self_apply]
    rw [LinearMap.mem_ker] at hφ ⊢
    rw [Representation.linHom_apply, LinearMap.trace_comp_comm', h, hφ]

abbrev adZeroTensorQuot (ρ : G →* GL (Fin d) O) : Rep O G :=
  Rep.of (X := (adZero ρ).toSubmodule) (adZero ρ).toRepresentation ⊗
    Rep.trivial O G (FractionRing O ⧸ LinearMap.range (Algebra.linearMap O (FractionRing O)))

abbrev adZeroTensorQuot.topologicalSpace (ρ : G →* GL (Fin d) O) :
    TopologicalSpace (adZeroTensorQuot ρ) :=
  ⊥

theorem adZeroTensorQuot.discreteTopology (ρ : G →* GL (Fin d) O) :
    @DiscreteTopology (adZeroTensorQuot ρ) (adZeroTensorQuot.topologicalSpace ρ) :=
  @DiscreteTopology.mk _ (adZeroTensorQuot.topologicalSpace ρ) rfl

theorem adZeroTensorQuot.continuousConstSMul (ρ : G →* GL (Fin d) O) :
    letI := adZeroTensorQuot.topologicalSpace ρ
    ContinuousConstSMul O (adZeroTensorQuot ρ) :=
  letI := adZeroTensorQuot.topologicalSpace ρ
  haveI := adZeroTensorQuot.discreteTopology ρ
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

end AdZero

end Matrix.GeneralLinearGroup

namespace ProfiniteOGRep

variable (O G : Type u) [CommRing O] [IsLocalRing O] [TopologicalSpace O] [Group G]
  [TopologicalSpace G]

structure DeformationCondition {d : ℕ} (ρbar : G →* GL (Fin d) (ResidueField O)) where
  P : ObjectProperty (ProfiniteOGRep.{u, u, u} O G)
  isClosedUnderSubobjects : P.IsClosedUnderSubobjects
  isClosedUnderQuotients : P.IsClosedUnderQuotients
  isClosedUnderProducts (J : Type u) : P.IsClosedUnderLimitsOfShape (Discrete J)
  isObjectOf_residual : Matrix.GeneralLinearGroup.IsObjectOf ρbar P

variable {O G}

abbrev endRep (X : ProfiniteOGRep.{u, u, u} O G) : Rep O G :=
  Rep.of (X.obj.ρ.toRepresentation.linHom X.obj.ρ.toRepresentation)

abbrev endRep.topologicalSpace (X : ProfiniteOGRep.{u, u, u} O G) : TopologicalSpace (endRep X) :=
  ⊥

omit [IsLocalRing O] in
theorem endRep.discreteTopology (X : ProfiniteOGRep.{u, u, u} O G) :
    @DiscreteTopology (endRep X) (endRep.topologicalSpace X) :=
  @DiscreteTopology.mk _ (endRep.topologicalSpace X) rfl

attribute [local instance] endRep.topologicalSpace endRep.discreteTopology

omit [IsLocalRing O] in
theorem continuous_endRep [IsTopologicalGroup G] (X : ProfiniteOGRep.{u, u, u} O G)
    [Finite X.obj.V] : Continuous fun p : G × endRep X ↦ (endRep X).ρ p.1 p.2 := by
  have hX := X.property
  have := hX.t2Space
  refine continuous_prod_of_discrete_right.2 fun φ ↦ continuous_discrete_rng.2 fun ψ ↦ ?_
  have hset : (fun g : G ↦ (endRep X).ρ g φ) ⁻¹' {ψ} =
      ⋂ v : X.obj.V, (fun g ↦ X.obj.ρ g (φ (X.obj.ρ g⁻¹ v))) ⁻¹' {ψ v} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    refine ⟨fun h v ↦ ?_, fun h ↦ LinearMap.ext h⟩
    rw [← h]
    rfl
  rw [hset]
  refine isOpen_iInter_of_finite fun v ↦ ?_
  have h₁ : Continuous fun g : G ↦ φ (X.obj.ρ g⁻¹ v) :=
    (continuous_of_discreteTopology (f := fun w : X.obj.V ↦ φ w)).comp
      (hX.continuous_act.comp (continuous_inv.prodMk continuous_const))
  exact (hX.continuous_act.comp (continuous_id.prodMk h₁)).isOpen_preimage _ (isOpen_discrete _)

namespace DeformationCondition

variable {d : ℕ} {ρbar : G →* GL (Fin d) (ResidueField O)}

structure IsLiftingOfType (D : DeformationCondition O G ρbar) (χ : G →* Oˣ) {R : Type u}
    [CommRing R] [IsLocalRing R] [Algebra O R] (ρ : G →* GL (Fin d) R) : Prop where
  isCompleteLocalNoetherian : Algebra.IsCompleteLocalNoetherian O R
  continuous : letI : TopologicalSpace R := (maximalIdeal R).adicTopology
    Continuous fun g ↦ (ρ g : Matrix (Fin d) (Fin d) R)
  reduction (g : G) (i j : Fin d) (a : O) :
    residue O a = (ρbar g : Matrix (Fin d) (Fin d) (ResidueField O)) i j →
      (ρ g : Matrix (Fin d) (Fin d) R) i j - algebraMap O R a ∈ maximalIdeal R
  det_eq (g : G) : det (ρ g) = Units.map (algebraMap O R) (χ g)
  isObjectOf : Matrix.GeneralLinearGroup.IsObjectOf ρ D.P

def IsWellPlacedLifting (D : DeformationCondition O G ρbar) (χ : G →* Oˣ) {R : Type u}
    [CommRing R] [IsLocalRing R] [Algebra O R] {r : ℕ} (g : Fin r → G)
    (A : Fin r → Matrix (Fin d) (Fin d) O) (V : Submodule O (Fin r → Matrix (Fin d) (Fin d) O))
    (ρ : G →* GL (Fin d) R) : Prop :=
  D.IsLiftingOfType χ ρ ∧ Matrix.GeneralLinearGroup.IsWellPlaced g A V ρ

variable [IsTopologicalGroup G] (D : DeformationCondition O G ρbar)
  (X : ProfiniteOGRep.{u, u, u} O G) [Finite X.obj.V]

attribute [local instance] endRep.topologicalSpace endRep.discreteTopology

def endH1 : Set (ContinuousCohomology.inhomogeneousCohomology (endRep X) (continuous_endRep X) 1) :=
  {x | ∃ z, (ContinuousCohomology.inhomogeneousCochains _ _).homologyπ 1 z = x ∧
    (X.obj.ρ.toRepresentation.cocycleExtension (ContinuousCohomology.toCocycles₁ z)).IsObjectOf D.P}

def endZeroH1 (A : Type u) [CommRing A] [Algebra O A] [Module A X.obj.V]
    [IsScalarTower O A X.obj.V] :
    Set (ContinuousCohomology.inhomogeneousCohomology (endRep X) (continuous_endRep X) 1) :=
  {x | ∃ z, (ContinuousCohomology.inhomogeneousCochains _ _).homologyπ 1 z = x ∧
    (∀ g, ∃ φ : X.obj.V →ₗ[A] X.obj.V, φ.restrictScalars O = ContinuousCohomology.toCocycles₁ z g ∧
      LinearMap.trace A X.obj.V φ = 0) ∧
    (X.obj.ρ.toRepresentation.cocycleExtension (ContinuousCohomology.toCocycles₁ z)).IsObjectOf D.P}

omit [Finite X.obj.V]

attribute [local instance] Matrix.GeneralLinearGroup.adZeroTensorQuot.topologicalSpace
  Matrix.GeneralLinearGroup.adZeroTensorQuot.discreteTopology
  Matrix.GeneralLinearGroup.adZeroTensorQuot.continuousConstSMul

set_option linter.overlappingInstances false in
def adZeroH1 [IsDomain O] [IsDiscreteValuationRing O] (ρ : G →* GL (Fin d) O)
    (hA : Continuous fun p : G × adZeroTensorQuot ρ ↦ (adZeroTensorQuot ρ).ρ p.1 p.2) :
    Set (ContinuousCohomology.inhomogeneousCohomology (adZeroTensorQuot ρ) hA 1) :=
  {x | ∃ z, (ContinuousCohomology.inhomogeneousCochains _ _).homologyπ 1 z = x ∧
    ∃ (n : ℕ) (X : ProfiniteOGRep.{u, u, u} O G) (_ : Finite X.obj.V)
    (_ : Module (O ⧸ maximalIdeal O ^ n) X.obj.V)
    (_ : IsScalarTower O (O ⧸ maximalIdeal O ^ n) X.obj.V)
    (e : X.obj.V ≃ₗ[O] (Fin d → O ⧸ maximalIdeal O ^ n)),
    (∀ g v, e (X.obj.ρ g v) = toRepresentation O
      ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal O ^ n))).comp ρ) g (e v)) ∧
    ∃ zₙ, (ContinuousCohomology.inhomogeneousCochains _ _).homologyπ 1 zₙ ∈
        D.endZeroH1 X (O ⧸ maximalIdeal O ^ n) ∧
      ∀ g, ∃ ψ : (adZero ρ).toSubmodule,
        (∀ v : Fin d → O,
          e ((ContinuousCohomology.toCocycles₁ zₙ g : X.obj.V →ₗ[O] X.obj.V)
              (e.symm (Ideal.Quotient.mk _ ∘ v))) =
            Ideal.Quotient.mk _ ∘ (ψ : (Fin d → O) →ₗ[O] Fin d → O) v) ∧
        (ContinuousCohomology.toCocycles₁ z g : adZeroTensorQuot ρ) =
          ψ ⊗ₜ[O] Submodule.Quotient.mk (algebraMap O (FractionRing O)
            (IsDiscreteValuationRing.exists_irreducible O).choose ^ n)⁻¹}

end DeformationCondition

end ProfiniteOGRep
