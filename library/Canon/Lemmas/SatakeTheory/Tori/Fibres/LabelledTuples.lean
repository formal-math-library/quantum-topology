import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.InfinityCat.ElementsBaseChange
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.SpectralFibration.TupleArrows

/-!
# Tuples of points over an operation of Hecke actions

When the labels of the output of an operation form one cluster, the tuples over it are the tuples of
points of the curve with these labels, and a map of operations restricts them along its map of
labels.

## Main definitions and results

* `SatakeTheory.labelledTuples`: the tuples of points of the curve as tuples over an operation.
* `SatakeTheory.exists_eq_labelledTuples`: every tuple over the operation is one of these.
* `SatakeTheory.labelledTuples_transport`: their transport along a map of operations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u}
  {ρ ρ' : HeckeOperation.{u}}

/-- Tuples of points with labels, as tuples over an operation whose output has one cluster. -/
def labelledTupleFunctor (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
    (e : Fin (outputSlot ρ).labels → ι) :
    (tupleFunctor X ι).Elements ⥤ (heckeTupleFunctor X).Elements where
  obj x := ⟨(ρ, x.1), ⟨⟨fun i => x.2.down (e i), fun i j h => (h (hρ i j)).elim⟩⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Subtype.ext (funext fun i => by
    refine Eq.trans ?_ (congrFun (congrArg ULift.down f.2) (e i))
    exact congrArg (fun l => (algSpec (CommRingCat.of k)).map f.1.op ≫ _)
      (slotLabel_id _ _ i)))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

variable (hρ : ∀ i j, (outputSlot ρ).SameCluster i j) (e : Fin (outputSlot ρ).labels → ι)

/-- **The tuples of points of the curve as tuples over an operation**, read at the labels of its
output. -/
def labelledTuples : (tuplesDeRham X ι).points ⟶ (heckeTuples X).left :=
  pullback.lift
    (lift (SSet.const (nerveEquiv.symm ρ)) (tuplesDeRham X ι).proj)
    (pullback.snd _ _ ≫ nerveMap (labelledTupleFunctor X hρ e))
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun c => Functor.prod' _ c) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := animatedAlgebras.reducedPiZero k)
          (g := nerveMap (CategoryOfElements.π (tupleFunctor X ι)))) d) z)))

/-- They lie over the operation. -/
theorem labelledTuples_operations :
    labelledTuples X hρ e ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- They keep the algebras. -/
theorem labelledTuples_toAlgebras :
    labelledTuples X hρ e ≫ heckeTuples.toAlgebras X = (tuplesDeRham X ι).proj :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- Their chains are the tuples of the labels. -/
theorem labelledTuples_chains :
    labelledTuples X hρ e ≫ tupleChains X =
      pullback.snd _ _ ≫ nerveMap (labelledTupleFunctor X hρ e) :=
  pullback.lift_snd _ _ _

/-- An operation with every algebra. -/
def withAlgebra (ρ : HeckeOperation.{u}) : CommAlgCat.{u} k ⥤ HeckeOperationWithAlgebra k where
  obj R := (ρ, R)
  map f := (𝟙 ρ, f)
  map_comp _ _ := Prod.ext (Category.id_comp _).symm rfl

/-- A map of operations with every algebra. -/
def withAlgebraMap (o : ρ ⟶ ρ') : withAlgebra (k := k) ρ ⟶ withAlgebra ρ' where
  app _ := (o, 𝟙 _)
  naturality _ _ _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The path of a map of operations with constant algebras is that of a natural transformation. -/
theorem lift_edge_heckeOperationChains (o : ρ ⟶ ρ') :
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge) (fst _ _) ≫
      heckeOperationChains = InfinityCat.nerveHomotopy (withAlgebraMap (k := k) o) := by
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [ι₀_nerveHomotopy, comp_lift_assoc, ι₀_snd_assoc, ι₀_fst, SSet.const_comp,
      yonedaEquiv_symm_app_zero, (nerve.edgeMk o).src_eq]
    rfl
  · rw [ι₁_nerveHomotopy, comp_lift_assoc, ι₁_snd_assoc, ι₁_fst, SSet.const_comp,
      yonedaEquiv_symm_app_one, (nerve.edgeMk o).tgt_eq]
    rfl
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    refine Eq.trans ?_ ((component_nerveHomotopy (withAlgebraMap (k := k) o) y).symm.trans
      (component_eq_app_σ _ _))
    have hs : (SSet.yonedaEquiv.symm (nerve.edgeMk o).edge).app _
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = ComposableArrows.mk₁ o :=
      SSet.yonedaEquiv_symm_app_id _
    refine (congrArg (fun z => Functor.prod' z
      ((nerve (CommAlgCat k)).σ 0 (nerveEquiv.symm y))) hs).trans ?_
    let f : ((ρ, y) : HeckeOperationWithAlgebra k) ⟶ (ρ', y) := (o, 𝟙 y)
    exact ComposableArrows.ext₁ rfl rfl
      (show f = 𝟙 _ ≫ f ≫ 𝟙 _ from ((Category.id_comp _).trans (Category.comp_id f)).symm)

/-- The tuples of points with the labels of the output are the tuples over the operation. -/
def labelledTupleIso (e : Fin (outputSlot ρ).labels ≃ ι) :
    tupleFunctor X ι ≅ withAlgebra ρ ⋙ heckeTupleFunctor X :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun x => ⟨⟨fun i => x.down (e i), fun i j h => (h (hρ i j)).elim⟩⟩
      invFun := fun x => ⟨fun i => x.down.1 (e.symm i)⟩
      left_inv := fun x => congrArg ULift.up
        (funext fun i => congrArg x.down (e.apply_symm_apply i))
      right_inv := fun x => congrArg ULift.up
        (Subtype.ext (funext fun i => congrArg x.down.1 (e.symm_apply_apply i))) })
    fun {R R'} f => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
      exact (congrArg (fun l => (algSpec (CommRingCat.of k)).map f.op ≫ x.down (e l))
        (slotLabel_id _ _ i)).symm

/-- The tuples of points with the labels of the output as elements over the operation. -/
def labelledElements (e : Fin (outputSlot ρ).labels ≃ ι) :
    (tuplesDeRham X ι).points ⟶ (nerveElements (animatedAlgebras.reducedPiZero k ≫
      nerveMap (withAlgebra ρ)) (heckeTupleFunctor X)).left :=
  (elementsOverMap _ (labelledTupleIso X hρ e).hom).left ≫ nerveElementsPrecomp _ _ _

instance (e : Fin (outputSlot ρ).labels ≃ ι) : IsIso (labelledElements X hρ e) := by
  have h := isIso_nerveElementsPrecomp (animatedAlgebras.reducedPiZero k) (withAlgebra ρ)
    (heckeTupleFunctor X)
  have h' : IsIso (elementsOverMap (animatedAlgebras.reducedPiZero k)
      (labelledTupleIso X hρ e).hom).left :=
    ⟨(elementsOverMap _ (labelledTupleIso X hρ e).inv).left,
      congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
        ((congrArg _ (labelledTupleIso X hρ e).hom_inv_id).trans (elementsOverMap_id _ _))),
      congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
        ((congrArg _ (labelledTupleIso X hρ e).inv_hom_id).trans (elementsOverMap_id _ _)))⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h' h

/-- They keep the algebras. -/
theorem labelledElements_fst (e : Fin (outputSlot ρ).labels ≃ ι) :
    labelledElements X hρ e ≫ pullback.fst _ _ = (tuplesDeRham X ι).proj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveElementsPrecomp_fst _ _ _)).trans
    (elementsOverMap_fst _ _))

/-- Their chains are those of the tuples over the operation. -/
theorem labelledElements_snd (e : Fin (outputSlot ρ).labels ≃ ι) :
    labelledElements X hρ e ≫ pullback.snd _ _ = labelledTuples X hρ e ≫ tupleChains X :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nerveElementsPrecomp_snd _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (elementsPrecomp _ _))
      (elementsOverMap_snd _ _)).trans (labelledTuples_chains X hρ e).symm)))

/-- The tuples of the labels are tuples over the operation in one way only. -/
theorem mono_labelledTuples (e : Fin (outputSlot ρ).labels ≃ ι) :
    Mono (labelledTuples X hρ e) := by
  refine ⟨fun {M} τ τ' h => (cancel_mono (labelledElements X hρ e)).1 (pullback.hom_ext ?_ ?_)⟩
  · have h' := congrArg (· ≫ heckeTuples.toAlgebras X) h
    simp only [Category.assoc] at h'
    rw [labelledTuples_toAlgebras] at h'
    rw [Category.assoc, Category.assoc, labelledElements_fst, h']
  · rw [Category.assoc, Category.assoc, labelledElements_snd, reassoc_of% h]

/-- **Every tuple over the operation is a tuple of points with the labels of its output.** -/
theorem exists_eq_labelledTuples (e : Fin (outputSlot ρ).labels ≃ ι) {M : SSet.{u + 1}}
    (σ : M ⟶ (heckeTuples X).left)
    (h : σ ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ)) :
    ∃ τ : M ⟶ (tuplesDeRham X ι).points, τ ≫ labelledTuples X hρ e = σ := by
  have hσ : σ ≫ (heckeTuples X).hom =
      lift (SSet.const (nerveEquiv.symm ρ)) (σ ≫ heckeTuples.toAlgebras X) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (h.trans (lift_fst _ _).symm))
      ((Category.assoc _ _ _).trans (lift_snd _ _).symm)
  have hr : (σ ≫ heckeTuples.toAlgebras X) ≫ animatedAlgebras.reducedPiZero k ≫
      nerveMap (withAlgebra ρ) = (σ ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π _) := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (tupleChains_π X)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ reducedHeckeChains) hσ)))).symm
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  let w := pullback.lift _ _ hr ≫ inv (labelledElements X hρ e)
  have hw : w ≫ labelledElements X hρ e = pullback.lift _ _ hr := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h₁ : w ≫ (tuplesDeRham X ι).proj = σ ≫ heckeTuples.toAlgebras X := by
    rw [← labelledElements_fst X hρ e, reassoc_of% hw, pullback.lift_fst]
  refine ⟨w, pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((comp_lift _ _ _).trans ((congrArg₂ lift (SSet.comp_const _ _) h₁).trans hσ.symm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (labelledElements_snd X hρ e)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hw).trans
        (pullback.lift_snd _ _ _))))

/-- Read along a map of labels, a tuple is restricted to its diagonal. -/
theorem tuplesDiagonal_labelledTuples {κ : Type u} (φ : ι → κ) :
    Prestack.Hom.points (tuplesDiagonal X φ) ≫ labelledTuples X hρ e =
      labelledTuples X hρ (φ ∘ e) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((comp_lift _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))
    exact congrArg₂ lift (SSet.comp_const _ _) (Prestack.Hom.points_proj _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelledTuples_chains X hρ e)).trans
      (Eq.trans ?_ (labelledTuples_chains X hρ (φ ∘ e)).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (labelledTupleFunctor X hρ e))
      (elementsOverMap_snd _ (tupleDiagonal X φ))).trans (Category.assoc _ _ _))

/-- Tuples are restricted along a map of operations. -/
def labelledTupleTransport (hρ' : ∀ i j, (outputSlot ρ').SameCluster i j) (o : ρ ⟶ ρ') :
    labelledTupleFunctor X hρ e ⟶ labelledTupleFunctor X hρ' (e ∘ outputSlotLabel o) where
  app _ := ⟨(o, 𝟙 _), congrArg ULift.up (Subtype.ext (funext fun _ =>
    (congrArg (· ≫ _) ((congrArg (algSpec (CommRingCat.of k)).map op_id).trans
      ((algSpec (CommRingCat.of k)).map_id _))).trans (Category.id_comp _)))⟩
  naturality _ _ _ := CategoryOfElements.ext _ _ _ (Prod.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The tuples move along a map of operations. -/
theorem exists_labelledPath (hρ' : ∀ i j, (outputSlot ρ').SameCluster i j) (o : ρ ⟶ ρ') :
    ∃ N : (tuplesDeRham X ι).points ⊗ Δ[1] ⟶ (heckeTuples X).left,
      ι₀ ≫ N = labelledTuples X hρ e ∧
      ι₁ ≫ N = labelledTuples X hρ' (e ∘ outputSlotLabel o) ∧
      N ≫ (heckeTuples X).hom = lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge)
        (fst _ _ ≫ (tuplesDeRham X ι).proj) := by
  let T := (tuplesDeRham X ι).points
  let g : T ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge)
      (fst _ _ ≫ (tuplesDeRham X ι).proj)
  let c : T ⊗ Δ[1] ⟶ nerve (heckeTupleFunctor X).Elements :=
    pullback.snd (animatedAlgebras.reducedPiZero k) (nerveMap (CategoryOfElements.π _)) ▷ Δ[1] ≫
      nerveHomotopy (labelledTupleTransport X hρ e hρ' o)
  have h₀ : ι₀ ≫ g = labelledTuples X hρ e ≫ (heckeTuples X).hom := by
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    rw [comp_lift, ι₀_snd_assoc, ι₀_fst_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero,
      (nerve.edgeMk o).src_eq]
  have h₁ : ι₁ ≫ g = labelledTuples X hρ' (e ∘ outputSlotLabel o) ≫ (heckeTuples X).hom := by
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    rw [comp_lift, ι₁_snd_assoc, ι₁_fst_assoc, SSet.const_comp, yonedaEquiv_symm_app_one,
      (nerve.edgeMk o).tgt_eq]
  have c₀ : ι₀ ≫ c = labelledTuples X hρ e ≫ tupleChains X :=
    (ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₀_nerveHomotopy _)).trans
      (labelledTuples_chains X hρ e).symm)
  have c₁ : ι₁ ≫ c = labelledTuples X hρ' (e ∘ outputSlotLabel o) ≫ tupleChains X :=
    (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₁_nerveHomotopy _)).trans
      (labelledTuples_chains X hρ' _).symm)
  have h : g ≫ reducedHeckeChains = c ≫ nerveMap (CategoryOfElements.π _) := by
    let s := pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X ι)))
    have hs : (tuplesDeRham X ι).proj ≫ animatedAlgebras.reducedPiZero k =
        s ≫ nerveMap (CategoryOfElements.π (tupleFunctor X ι)) := pullback.condition
    refine Eq.trans (b := s ▷ Δ[1] ≫ nerveMap (CategoryOfElements.π (tupleFunctor X ι)) ▷ Δ[1] ≫
      lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge) (fst _ _) ≫
        heckeOperationChains) ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (Category.assoc _ _ _)))
      refine congrArg (· ≫ heckeOperationChains) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rfl
      · exact congrArg (fst _ _ ≫ ·) hs
    · rw [lift_edge_heckeOperationChains, nerveMap_whiskerRight_nerveHomotopy]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [nerveHomotopy_whiskerRight]
      rfl
  exact ⟨pullback.lift g c h,
    pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans h₀))
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans c₀)),
    pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans h₁))
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans c₁)),
    pullback.lift_fst _ _ _⟩

/-- **Transport of tuples along a map of operations** restricts them along its map of labels. -/
theorem labelledTuples_transport (hρ' : ∀ i j, (outputSlot ρ').SameCluster i j) (o : ρ ⟶ ρ')
    {M : SSet.{u + 1}} (τ : M ⟶ (tuplesDeRham X ι).points)
    (H : M ⊗ Δ[1] ⟶ (heckeTuples X).left) (h₀ : ι₀ ≫ H = τ ≫ labelledTuples X hρ e)
    (hH : H ≫ (heckeTuples X).hom = lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk o).edge)
      (fst _ _ ≫ τ ≫ (tuplesDeRham X ι).proj)) :
    ι₁ ≫ H = τ ≫ labelledTuples X hρ' (e ∘ outputSlotLabel o) := by
  obtain ⟨N, hN₀, hN₁, hN⟩ := exists_labelledPath X hρ e hρ' o
  have h : H = τ ▷ Δ[1] ≫ N := by
    refine LanglandsSpectral.homotopy_ext_of_start (isDiscreteLeftFibration_heckeTuples X) ?_ ?_
    · rw [hH, Category.assoc, hN]
      rfl
    · rw [h₀, ι₀_comp_assoc, hN₀]
  rw [h, ι₁_comp_assoc, hN₁]

end SatakeTheory

end
