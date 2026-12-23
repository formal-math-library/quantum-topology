import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.KeptTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace

/-!
# Operations that keep the points of the spectral spaces

Along a map of operations that matches the labels and the clusters of the two outputs the tuples
correspond, and so do the tuples with a point of a prestack for each class of linked labels.

## Main results

* `SatakeTheory.exists_tupleTransport`: transport of tuples.
* `SatakeTheory.exists_spectralTransport`: transport of tuples with points for the classes.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples form a left fibration over the operations and the algebras. -/
theorem leftFibrations_lift_operationTuples :
    leftFibrations (lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)) := by
  have h : lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X) =
      (operationTuples X).hom := CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  rw [h]
  exact (isDiscreteLeftFibration_operationTuples X).leftFibrations

/-- The tuples over one operation are a discrete left fibration over the algebras. -/
theorem isDiscreteLeftFibration_tuplePoints (ρ : FactorisationOperation.{u + 1}) :
    IsDiscreteLeftFibration (operationPoints.base ((operationTuples X).hom ≫ fst _ _)
      (operationTuples.toAlgebras X) ρ) := by
  refine (isDiscreteLeftFibration_operationTuples X).of_isPullback (g := pullback.snd _ _)
    (r := lift (SSet.const (nerveEquiv.symm ρ : (nerve FactorisationOperation.{u + 1}) _⦋0⦌))
      (𝟙 (animatedAlgebras k))) (IsPullback.of_bot ?_ ?_ (isPullback_lift_const _))
  · rw [stdSimplex.isTerminalObj₀.hom_ext
      (operationPoints.base _ _ ρ ≫ stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _)]
    exact (IsPullback.of_hasPullback _ _).flip
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, Category.assoc, lift_fst, ← pullback.condition, SSet.comp_const]
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (Category.comp_id _))).symm

variable {X} {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}

section Tuples

variable (hf : ∀ A : CommAlgCat.{u} k, Function.Bijective ((operationTupleFunctor X).map
  ((f, 𝟙 A) : ((ρ, A) : OperationWithAlgebra k) ⟶ (σ, A))))
include hf

/-- Tuples move uniquely backwards over constant algebras. -/
theorem existsUnique_tupleEdge (A : (animatedAlgebras k) _⦋0⦌) (y : (operationTuples X).left _⦋0⦌)
    (hy : (operationTuples X).hom.app _ y = (nerveEquiv.symm σ, A)) :
    ∃! e : (operationTuples X).left _⦋1⦌,
      (operationTuples X).hom.app _ e = ((nerve.edgeMk f).edge, (animatedAlgebras k).σ 0 A) ∧
        (operationTuples X).left.δ 0 e = y := by
  let x : ComposableArrows (CommAlgCat.{u} k) 0 := (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) A
  let τ : ComposableArrows (OperationWithAlgebra k) 1 :=
    Functor.prod' (ComposableArrows.mk₁ f) ((nerve (CommAlgCat.{u} k)).σ 0 x)
  refine existsUnique_elements_edge (hy.trans ?_) (τ := τ) ?_ ?_
  · exact Prod.ext (nerve.edgeMk f).tgt_eq.symm (δ_comp_σ_self_apply 0 A).symm
  · exact congrArg (Functor.prod' (ComposableArrows.mk₁ f)) 
      (σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 A)
  · have h : τ.map' 0 1 = (f, 𝟙 (x.obj 0)) := Prod.ext rfl (x.map_id 0)
    rw [h]
    exact hf _

/-- **Transport of tuples** along a map of operations along which the tuples correspond. -/
theorem exists_tupleTransport :
    ∃ (h : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⟶
        operationPoints ((operationTuples X).hom ≫ fst _ _) σ)
      (L : operationPoints ((operationTuples X).hom ≫ fst _ _) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (operationTuples X).left), IsIso h ∧
      L ≫ (operationTuples X).hom ≫ fst _ _ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      L ≫ operationTuples.toAlgebras X = fst _ _ ≫ pullback.snd _ _ ≫ operationTuples.toAlgebras X ∧
      ι₀ ≫ L = pullback.snd _ _ ∧ ι₁ ≫ L = h ≫ pullback.snd _ _ := by
  have hT := leftFibrations_lift_operationTuples X
  obtain ⟨h, L, hL, hLa, h₀, h₁⟩ := exists_operationPrestackMap hT f
  refine ⟨Prestack.Hom.points h, L, ?_, hL, hLa, h₀, h₁⟩
  let ω : (operationTuples X).left ⟶ nerve FactorisationOperation.{u + 1} :=
    (operationTuples X).hom ≫ fst _ _
  let β := fun τ : FactorisationOperation.{u + 1} =>
    operationPoints.base ω (operationTuples.toAlgebras X) τ
  have he : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk f).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  -- the path of a point
  have path : ∀ z : (operationPoints ω ρ) _⦋0⦌,
      (operationTuples X).hom.app _ (homotopyEdge L z).edge =
        ((nerve.edgeMk f).edge, (animatedAlgebras k).σ 0 ((β ρ).app _ z)) := fun z =>
    Prod.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋1⦌)) _).trans he)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hLa (op ⦋1⦌)) _).trans
        (σ_naturality_apply (β ρ) 0 z))
  have start : ∀ z : (operationPoints ω ρ) _⦋0⦌, (operationTuples X).left.δ 1
      (homotopyEdge L z).edge = (pullback.snd _ ω).app _ z := fun z =>
    (homotopyEdge L z).src_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) z)
  have end_ : ∀ z : (operationPoints ω ρ) _⦋0⦌, (operationTuples X).left.δ 0
      (homotopyEdge L z).edge = (pullback.snd _ ω).app _ ((Prestack.Hom.points h).app _ z) :=
    fun z => (homotopyEdge L z).tgt_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z)
  have image : ∀ (τ : FactorisationOperation.{u + 1}) (z : (operationPoints ω τ) _⦋0⦌),
      (operationTuples X).hom.app _ ((pullback.snd _ ω).app _ z) =
        (nerveEquiv.symm τ, (β τ).app _ z) := fun τ z => by
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := (SSet.const (nerveEquiv.symm τ) : Δ[0] ⟶ _)) (g := ω)) (op ⦋0⦌)) z
    exact Prod.ext (h'.symm.trans (InfinityCat.const_app_vertex _ _)) rfl
  have base : ∀ z : (operationPoints ω ρ) _⦋0⦌,
      (β σ).app _ ((Prestack.Hom.points h).app _ z) = (β ρ).app _ z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj h) _) z
  have ext : ∀ {τ : FactorisationOperation.{u + 1}} {z z' : (operationPoints ω τ) _⦋0⦌},
      (pullback.snd _ ω).app _ z = (pullback.snd _ ω).app _ z' → z = z' := fun {τ z z'} h' =>
    variablePower.pullbackPoint_ext _ _ (SSet.stdSimplex.ext _ _ fun _ =>
      Subsingleton.elim (α := Fin 1) _ _) h'
  refine IsDiscreteLeftFibration.isIso_of_bijective (isDiscreteLeftFibration_tuplePoints X ρ)
    (isDiscreteLeftFibration_tuplePoints X σ) (Prestack.Hom.points h) (Prestack.Hom.points_proj h)
      ⟨fun z z' hz => ext ?_, fun y => ?_⟩
  · have hb : (β ρ).app _ z = (β ρ).app _ z' :=
      (base z).symm.trans ((congrArg ((β σ).app _) hz).trans (base z'))
    rw [← start, ← start]
    refine congrArg _ ((existsUnique_tupleEdge hf ((β ρ).app _ z) _ ?_).unique
      ⟨path z, end_ z⟩ ⟨(path z').trans (by rw [hb]), (end_ z').trans (congrArg _ hz.symm)⟩)
    exact (image σ _).trans (congrArg (Prod.mk _) (base z))
  · obtain ⟨e, ⟨he', hy⟩, -⟩ := existsUnique_tupleEdge hf ((β σ).app _ y) _ (image σ y)
    have hx : (operationTuples X).hom.app _ ((operationTuples X).left.δ 1 e) =
        (nerveEquiv.symm ρ, (β σ).app _ y) := by
      rw [δ_naturality_apply, he']
      exact Prod.ext (nerve.edgeMk f).src_eq (δ_comp_σ_succ_apply 0 ((β σ).app _ y))
    let x := variablePower.pullbackPoint (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ _) ω
      (stdSimplex.obj₀Equiv.symm 0) ((operationTuples X).left.δ 1 e) (congrArg Prod.fst hx)
    have hx₁ : (pullback.snd _ ω).app _ x = (operationTuples X).left.δ 1 e :=
      variablePower.snd_pullbackPoint _ _ _ _ _
    have hx' := congrArg Prod.snd hx
    have hx₂ : (β ρ).app _ x = (β σ).app _ y :=
      (congrArg ((operationTuples.toAlgebras X).app _) hx₁).trans hx'
    have hxe : (homotopyEdge L x).edge = e := by
      refine (isDiscreteLeftFibration_operationTuples X).eq_of_app_eq
        ((path x).trans (Eq.trans (by rw [hx₂]) he'.symm)) ?_
      rw [vertexOf_zero_one, vertexOf_zero_one, start, hx₁]
    exact ⟨x, ext ((end_ x).symm.trans ((congrArg _ hxe).trans hy))⟩

end Tuples

variable (X) in
/-- The tuples with a point for each class form a left fibration over the operations and the
algebras. -/
theorem leftFibrations_lift_spectralSpace (W : Prestack k) :
    leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) := by
  have h := leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_spectralSpace X W)
    (leftFibrations_lift_operationTuples X)
  rwa [comp_lift] at h

/-- **Transport of tuples with a point for each class** of linked labels, along a map of operations
that keeps the labels of the output. -/
theorem exists_spectralTransport (hf : KeepsLabelsAt f.post f.map_root) (W : Prestack k)
    (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))) :
    ∃ h : operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV ρ ⟶
      operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV σ,
      IsPointTransport hV f h ∧ Prestack.IsPointwiseEquivalence h := by
  obtain ⟨h, L, hh, hL, hLa, h₀, h₁⟩ := exists_tupleTransport (X := X) hf.bijective_map
  obtain ⟨h', L', hL', h₀', h₁', sq⟩ := (isConstantAlong_spectralSpace
    ⟨hf.bijective, hf.isHecke⟩ hL hLa W).exists_transport (ω' := spectralSpace.toOperation X W) rfl
      h₀ h₁
  have : IsIso h' := sq.isIso_snd_of_isIso
  have ha : L' ≫ spectralSpace.toAlgebras X W =
      fst _ _ ≫ operationPoints.base (spectralSpace.toOperation X W)
        (spectralSpace.toAlgebras X W) ρ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL').trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLa).trans ?_)))
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact operationPointsMap_base (β := operationTuples.toAlgebras X) rfl rfl ρ
  have hω : L' ≫ spectralSpace.toOperation X W =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ _) hL').trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hL).trans ?_)))
    exact whiskerRight_snd_assoc _ _ _
  let H : operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV ρ ⟶
      operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV σ :=
    ObjectProperty.homMk (Over.homMk h' (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁'.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) ha).trans ?_)))
      exact ι₁_fst_assoc _ _))
  have : IsIso (Prestack.Hom.points H) := inferInstanceAs (IsIso h')
  exact ⟨H, ⟨L', hω, ha, h₀', h₁'⟩,
    Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance⟩

end SatakeTheory
