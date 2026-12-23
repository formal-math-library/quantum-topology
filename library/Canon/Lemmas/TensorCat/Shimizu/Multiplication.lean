/-
The multiplication functor on the Deligne square of a finite tensor category.
-/
import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Dual.EvaluationAction
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.Shimizu.DeligneSimples
import Canon.Lemmas.TensorCat.DeligneUnique

/-!
# The multiplication functor on the Deligne square

Let `C` be a finite tensor category over an algebraically closed field and `T : C × C → P` a
Deligne tensor product.

* `TensorCat.IsDeligneTensorProduct.exists_multiplication`: the right exact extension
  `M : P ⥤ C` of the tensor product of `C` is exact and kills no nonzero object.  It is exact
  because it is the action on the unit object of the finite tensor category `C ⊠ Cᵐᵒᵖ`
  evaluated on `C`; it kills no simple object because these are the pairs of simple objects.
* `TensorCat.IsDeligneTensorProduct.exists_mono`: every object of `P` embeds in the object
  of a pair, by duality in the rigid category `C ⊠ C`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction

universe v

namespace TensorCat

/-- A tensor product of nonzero objects of an abelian rigid monoidal category with simple unit
is nonzero. -/
theorem not_isZero_tensor {D : Type*} [Category D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [RigidCategory D] [Simple (𝟙_ D)] {X Y : D} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  intro h
  -- the coevaluation of `X` is a monomorphism, and it kills `Y`
  have hη : η_ (ᘁX : D) X ≠ 0 := fun h0 => hX <| (IsZero.iff_id_eq_zero X).2 <| by
    have h1 := ExactPairing.coevaluation_evaluation (ᘁX : D) X
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h1
    have h2 := congrArg (fun t => (ρ_ X).inv ≫ t ≫ (λ_ X).hom) h1
    simpa using h2.symm
  have : Mono (η_ (ᘁX : D) X) := mono_of_nonzero_from_simple hη
  have : (tensorRight Y).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (tensorRightAdjunction (ᘁY : D) Y)
  have : Mono ((λ_ Y).inv ≫ η_ (ᘁX : D) X ▷ Y ≫ (α_ (ᘁX : D) X Y).hom) :=
    have : Mono (η_ (ᘁX : D) X ▷ Y) := (tensorRight Y).map_mono _
    inferInstance
  have hz : IsZero ((ᘁX : D) ⊗ (X ⊗ Y)) := (tensorLeft (ᘁX : D)).map_isZero h
  exact hY (IsZero.of_mono ((λ_ Y).inv ≫ η_ (ᘁX : D) X ▷ Y ≫ (α_ (ᘁX : D) X Y).hom) hz)

/-- In a rigid monoidal category the dual of an epimorphism is a monomorphism. -/
theorem mono_rightAdjointMate_of_epi_of_rigid {D : Type*} [Category D] [MonoidalCategory D]
    [RigidCategory D] {X Y : D} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) [Epi f] :
    Mono (fᘁ) := by
  refine ⟨fun {W} g h hgh => ?_⟩
  have : (tensorLeft W).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁW : D) W)
  have : Epi (W ◁ f) := (tensorLeft W).map_epi f
  have key : ∀ g : W ⟶ (Yᘁ : D),
      W ◁ f ≫ g ▷ Y ≫ ε_ Y (Yᘁ : D) = (g ≫ fᘁ) ▷ X ≫ ε_ X (Xᘁ : D) := fun g => by
    rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
      rightAdjointMate_comp_evaluation]
  have inj : ∀ g : W ⟶ (Yᘁ : D), (tensorRightHomEquiv W Y (Yᘁ : D) (𝟙_ D)).symm
      (g ≫ (λ_ (Yᘁ : D)).inv) = g ▷ Y ≫ ε_ Y (Yᘁ : D) := fun g => by
    simp [tensorRightHomEquiv]
    monoidal
  have h' : g ▷ Y ≫ ε_ Y (Yᘁ : D) = h ▷ Y ≫ ε_ Y (Yᘁ : D) := by
    rw [← cancel_epi (W ◁ f), key, key, hgh]
  rw [← inj, ← inj] at h'
  exact (cancel_mono _).1 ((Equiv.injective _) h')

variable {k : Type v} [Field k]

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

namespace IsDeligneTensorProduct

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The tensor product of a finite tensor category over an algebraically closed field extends
along a Deligne tensor product `T : C × C → P` to an exact linear functor on `P` that sends
no nonzero object to zero. -/
theorem exists_multiplication [IsAlgClosed k] (hrig : Nonempty (RigidCategory C))
    [Simple (𝟙_ C)] {T : C ⥤ C ⥤ P} (hT : IsDeligneTensorProduct k T) :
    ∃ M : P ⥤ C, IsRightExactLinear k M ∧ PreservesFiniteLimits M ∧
      (∀ X : P, IsZero (M.obj X) → IsZero X) ∧
      Nonempty (T ⋙ (Functor.whiskeringRight C P C).obj M ≅ curriedTensor C) := by
  have hbil := isRightExactBilinear_curriedTensor_of_rigid k C hrig
  let C₀ : FinTensorCat.{v, v, v + 1} k :=
    { carrier := C, isFiniteAbelian := inferInstance, tensor_bilinear := hbil, rigid := hrig }
  obtain ⟨E, ⟨Q⟩⟩ := FinTensorCat.exists_product C₀ C₀.mop
  have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  have hQ := @IsDeligneTensorProduct.precomp_of_isEquivalence k _ C _ _ _ C _ _ _
    C₀.carrier _ _ _ C₀.mop.carrier _ _ _ E.carrier _ _ _ _ Q.isDeligneTensorProduct (𝟭 C) _
    ⟨inferInstance, inferInstance, inferInstance⟩ (mopFunctor C) this
    (isRightExactLinear_mopFunctor C)
  obtain ⟨e, he, ⟨φ⟩⟩ := hT.exists_equivalence hQ
  -- the action of `E` on the unit object
  let : MonoidalLeftAction (C₀.carrier × C₀.mop.carrier) C₀.carrier :=
    FinTensorCat.envelopingLeftAction C₀
  let d : DenseLeftActionFunctor Q.functor (𝟭 C₀.carrier) := Q.evaluationActionFunctor
  let A : E.carrier ⥤ C := d.act.flip.obj (𝟙_ C)
  have hA : IsRightExactLinear k A :=
    Q.isRightExactBilinear_evaluationActionFunctor.2 (𝟙_ C)
  let : Q.functor.Monoidal := Q.monoidal
  have hAlim : PreservesFiniteLimits A :=
    @FinTensorCat.preservesFiniteLimits_leftAction_flip_obj _ _ E C _ _ _
      Q.evaluationActionData.monoidalLeftAction (IsLocallyFinite.abelian (k := k))
      Q.isRightExactBilinear_evaluationActionFunctor (𝟙_ C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hM : IsRightExactLinear k (e.functor ⋙ A) := he.comp hA
  have hMlim : PreservesFiniteLimits (e.functor ⋙ A) :=
    haveI : PreservesFiniteLimits e.functor := ⟨fun _ _ _ => inferInstance⟩
    comp_preservesFiniteLimits e.functor A
  let ψ : T ⋙ (Functor.whiskeringRight C P C).obj (e.functor ⋙ A) ≅ curriedTensor C :=
    NatIso.ofComponents
      (fun X => NatIso.ofComponents
        (fun Y => A.mapIso ((φ.app X).app Y) ≪≫ d.φ (X, mop Y) (𝟙_ C) ≪≫
          whiskerRightIso (ρ_ X) Y)
        (fun {Y Y'} g => by
          have h1 := congrArg A.map ((φ.app X).hom.naturality g)
          have h2 := d.φ_natural_left
            (Prod.mkHom (𝟙 X) ((mopFunctor C).map g) :
              ((X, mop Y) : C₀.carrier × C₀.mop.carrier) ⟶ (X, mop Y')) (𝟙_ C)
          simp only [Functor.map_comp] at h1
          change A.map (e.functor.map ((T.obj X).map g)) ≫
              A.map ((φ.hom.app X).app Y') ≫ (d.φ (X, mop Y') (𝟙_ C)).hom ≫ (ρ_ X).hom ▷ Y' =
            (A.map ((φ.hom.app X).app Y) ≫ (d.φ (X, mop Y) (𝟙_ C)).hom ≫ (ρ_ X).hom ▷ Y) ≫
              X ◁ g
          rw [← Category.assoc, show A.map (e.functor.map ((T.obj X).map g)) ≫
            A.map ((φ.hom.app X).app Y') = _ from h1, Category.assoc]
          simp only [Category.assoc]
          refine congrArg (fun t => _ ≫ t) ?_
          erw [← Category.assoc, h2]
          refine (Category.assoc _ _ _).trans
            ((congrArg (fun t => _ ≫ t) ?_).trans (Category.assoc _ _ _).symm)
          change (𝟙 X ▷ 𝟙_ C ⊗ₘ g) ≫ (ρ_ X).hom ▷ Y' = (ρ_ X).hom ▷ Y ≫ X ◁ g
          rw [id_whiskerRight, id_tensorHom, whisker_exchange]))
      (fun {X X'} f => by
        ext Y
        have h1 := congrArg A.map (congrArg (fun t => t.app Y) (φ.hom.naturality f))
        have h2 := d.φ_natural_left
          (Prod.mkHom f (𝟙 (mop Y)) :
            ((X, mop Y) : C₀.carrier × C₀.mop.carrier) ⟶ (X', mop Y)) (𝟙_ C)
        simp only [NatTrans.comp_app, Functor.map_comp] at h1
        change A.map (e.functor.map ((T.map f).app Y)) ≫
            A.map ((φ.hom.app X').app Y) ≫ (d.φ (X', mop Y) (𝟙_ C)).hom ≫ (ρ_ X').hom ▷ Y =
          (A.map ((φ.hom.app X).app Y) ≫ (d.φ (X, mop Y) (𝟙_ C)).hom ≫ (ρ_ X).hom ▷ Y) ≫ f ▷ Y
        rw [← Category.assoc, show A.map (e.functor.map ((T.map f).app Y)) ≫
          A.map ((φ.hom.app X').app Y) = _ from h1, Category.assoc]
        simp only [Category.assoc]
        refine congrArg (fun t => _ ≫ t) ?_
        erw [← Category.assoc, h2]
        refine (Category.assoc _ _ _).trans
          ((congrArg (fun t => _ ≫ t) ?_).trans (Category.assoc _ _ _).symm)
        change (f ▷ 𝟙_ C ⊗ₘ 𝟙 Y) ≫ (ρ_ X').hom ▷ Y = (ρ_ X).hom ▷ Y ≫ f ▷ Y
        rw [tensorHom_id, ← comp_whiskerRight, ← comp_whiskerRight, rightUnitor_naturality])
  refine ⟨e.functor ⋙ A, hM, hMlim, fun X hX => ?_, ⟨ψ⟩⟩
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  have : IsFiniteAbelian k P := hT.isFiniteAbelian
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) X
  induction hfl with
  | zero Y hY => exact hY
  | @step Y' Y Z i p w hi hp hY' hZ ih =>
    exfalso
    obtain ⟨hadd, -, hcol⟩ := hM
    obtain ⟨S, S', hS, hS', ⟨s⟩⟩ := hT.exists_simple_iso Z
    have : Epi p := epi_of_isColimit_cofork hp.some
    have hZ0 : IsZero ((e.functor ⋙ A).obj Z) := IsZero.of_epi ((e.functor ⋙ A).map p) hX
    have h0 : IsZero (S ⊗ S') :=
      hZ0.of_iso (((ψ.app S).app S').symm ≪≫ (e.functor ⋙ A).mapIso s)
    -- tensor products of nonzero objects of a rigid category with simple unit are nonzero
    obtain ⟨_⟩ := hrig
    exact not_isZero_tensor (Simple.not_isZero S) (Simple.not_isZero S') h0

/-- In the Deligne square of a finite tensor category over an algebraically closed field every
object embeds in the object of a pair. -/
theorem exists_mono [IsAlgClosed k] (hrig : Nonempty (RigidCategory C)) {T : C ⥤ C ⥤ P}
    (hT : IsDeligneTensorProduct k T) (X : P) :
    ∃ (x y : C) (i : X ⟶ (T.obj x).obj y), Mono i := by
  have hbil := isRightExactBilinear_curriedTensor_of_rigid k C hrig
  let C₀ : FinTensorCat.{v, v, v + 1} k :=
    { carrier := C, isFiniteAbelian := inferInstance, tensor_bilinear := hbil, rigid := hrig }
  obtain ⟨E, ⟨Q⟩⟩ := FinTensorCat.exists_product C₀ C₀
  obtain ⟨e, -, ⟨φ⟩⟩ := hT.exists_equivalence (N := C₀.carrier) Q.isDeligneTensorProduct
  obtain ⟨_⟩ := E.rigid
  obtain ⟨_⟩ := C₀.rigid
  obtain ⟨x, y, π, hπ⟩ :=
    Q.isDeligneTensorProduct.exists_epi (ᘁ(e.functor.obj X) : E.carrier)
  let x' : C₀.carrier := x
  let y' : C₀.carrier := y
  obtain ⟨pr⟩ := nonempty_exactPairing_prod x' (x'ᘁ) y' (y'ᘁ)
  let : Q.functor.Monoidal := Q.monoidal
  let : HasRightDual (Q.functor.obj (x', y')) :=
    { rightDual := Q.functor.obj ((x'ᘁ : C₀.carrier), (y'ᘁ : C₀.carrier))
      exact := Functor.Monoidal.mapExactPairing Q.functor (x', y')
        ((x'ᘁ : C₀.carrier), (y'ᘁ : C₀.carrier)) }
  let : HasRightDual (ᘁ(e.functor.obj X) : E.carrier) :=
    { rightDual := e.functor.obj X }
  let π' : Q.functor.obj (x', y') ⟶ (ᘁ(e.functor.obj X) : E.carrier) := π
  have : Epi π' := hπ
  have hmono : Mono (π'ᘁ) := mono_rightAdjointMate_of_epi_of_rigid π'
  refine ⟨x'ᘁ, y'ᘁ, e.fullyFaithfulFunctor.preimage (π'ᘁ ≫ ((φ.app (x'ᘁ)).app (y'ᘁ)).inv), ?_⟩
  refine e.functor.mono_of_mono_map ?_
  rw [Functor.FullyFaithful.map_preimage]
  exact mono_comp' hmono inferInstance

end IsDeligneTensorProduct


end TensorCat
