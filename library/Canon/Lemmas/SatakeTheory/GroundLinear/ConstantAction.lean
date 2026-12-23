import Canon.InfinityCat.Localization
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.PresentableTensor.Presented
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves
import Canon.Lemmas.SatakeTheory.GroundLinear.TotalQuasiIso
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingEdges
import Canon.Lemmas.SatakeTheory.GroundLinear.UniversalEdges

/-!
# The constant sheaves of the complexes beneath a tuple

Over a field of characteristic zero, sending each complex of a tuple to the constant sheaf of its
complex of vector spaces keeps tensor products and inverts quasi-isomorphisms.

## Main results

* `SatakeTheory.isSymMonFunctor_constant`
* `SatakeTheory.invertsEdge_constant`
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.DeRhamLine CobordismGeneral.Localisation

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- The quasi-isomorphisms of complexes of `A`-modules are ones of the complexes of vector spaces
beneath them. -/
theorem isQuasiIso_toComplexes_single {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    (hf : QuasiIso f) :
    ModuleTuple.IsQuasiIso
      ((ActionTuple.toComplexes k A).map ((ActionTuple.single k A).map f)).1 := by
  have hiso : ∀ {M N : DGModule (groundAlgebra k).obj} (e : M ≅ N),
      DGModule.quasiIsomorphisms (groundAlgebra k).obj e.hom := fun {M N} e => by
    have h₁ : ∀ x, e.inv.toLinearMap (e.hom.toLinearMap x) = x := fun x =>
      congrArg (fun h : M ⟶ M => h.toLinearMap x) e.hom_inv_id
    have h₂ : ∀ y, e.hom.toLinearMap (e.inv.toLinearMap y) = y := fun y =>
      congrArg (fun h : N ⟶ N => h.toLinearMap y) e.inv_hom_id
    exact DGModule.quasiIsomorphisms_of_bijective
      ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩
      fun n y hy => ⟨e.inv.toLinearMap y, e.inv.map_mem hy, h₂ y⟩
  let i : ∀ M : ChainComplex (ModuleCat.{u} A) ℤ, total k M ≅
      (ActionEntry.underlying (k := k) (.inr M)).toDGModule := fun M =>
    ActionEntry.underlyingIso (.inr M)
  let g := (i K).inv ≫ totalHom f ≫ (i L).hom
  have hg : DGModule.quasiIsomorphisms (groundAlgebra k).obj g :=
    (DGModule.quasiIsomorphisms _).comp_mem _ _ (hiso (i K).symm)
      ((DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_totalHom f) (hiso (i L)))
  have e : ((ActionTuple.toComplexes k A).map ((ActionTuple.single k A).map f)).1 =
      familyHom (n := FinPtd.of.{u} 1) fun _ => g :=
    (congrArg (familyHom (n := FinPtd.of.{u} 1) (fun _ => (i K).inv) ≫ ·)
      (familyHom_comp (n := FinPtd.of.{u} 1) (fun _ => totalHom f) fun _ => (i L).hom)).trans
        (familyHom_comp _ _)
  rw [e]
  exact isQuasiIso_unaryHom_id (n := FinPtd.of.{u} 1) (fun _ => g) fun _ => hg

/-- Constant forms invert the quasi-isomorphisms. -/
theorem invertsEdge_constantForms {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (hF : ModuleTuple.IsQuasiIso F.1) :
    InvertsEdge (constantForms (groundSemifree k)) (ComposableArrows.mk₁ F) := by
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_isQuasiIso (R := groundSemifree k) F hF
  have hinv : InfinityCat.IsInvertibleEdge e := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  rw [← nerveMap_operatorFunctor_toMod]
  refine isInvertibleEdge_of_edge_eq (f := e.map (toMod (groundSemifree k))) ?_ (hinv.map _)
  refine (congrArg ((toMod (groundSemifree k)).app _) he).trans ?_
  exact congrArg (fun x => (toMod (groundSemifree k)).app _ ((CoherentNerve.ofNerve _).app _ x))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

section Sheaves

variable [CharZero k]
  {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
  (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
    (constantForms (groundSemifree k)))
include hV

/-- The complexes on the point invert the quasi-isomorphisms. -/
theorem invertsEdge_complexesOnPoint {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (hF : ModuleTuple.IsQuasiIso F.1) : InvertsEdge V (ComposableArrows.mk₁ F) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have he : InfinityCat.IsEquivalence (evaluation (point k) (groundPoint k)) := isVectAtGround hq
  have := he.2.1
  have : Quasicategory (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) := he.2.1
  refine isInvertibleEdge_mk' (he.isInvertibleEdge_of_app ?_)
  exact invertsEdges_of_natEquiv (S := fun e => e = ComposableArrows.mk₁ F)
    (natEquiv_of_areNaturallyEquivalent
      (AreNaturallyEquivalentOver.areNaturallyEquivalent hV).symm)
    (by
      rintro _ rfl
      obtain ⟨I⟩ := (invertsEdge_constantForms F hF).nonempty_invStruct
      exact ⟨I.ofEq rfl⟩) _ rfl

/-- The complexes on the point keep the tensor products. -/
theorem isCoCartesianEdge_complexesOnPoint {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (hF : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F))) :
    IsCoCartesianEdge (qcohProj (point k)) (V.app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) NFin.{u + 1})
  have hm := isCoCartesianFibration_modProj (k := k) (algebraVertex (groundSemifree k))
  have hp : IsCoCartesianFibration (qcohProj (point k)) := hq.isCoCartesianFibration_familiesProj
  have he' : InfinityCat.IsEquivalence (evaluation (point k) (groundPoint k)) := isVectAtGround hq
  have := he'.1
  have := he'.2.1
  have he := he'.isEquivalenceOver hp hm (evaluation_proj _ _)
  exact he.isCoCartesianEdge_of_app (D := FinPtd.{u + 1}) hp
    ((hV.isCoCartesianEdge_app_iff hm _).2 hF)

/-- The complexes on the point keep the positions. -/
theorem complexesOnPoint_proj : V ≫ qcohProj (point k) = SemifreeOperators.toNFin _ := by
  have h := CatTransfer.comp_eq_of_areNaturallyEquivalentOver hV
  refine (congrArg (V ≫ ·) (evaluation_proj (point k) (groundPoint k)).symm).trans
    ((Category.assoc _ _ _).symm.trans (h.symm.trans ?_))
  change constantForms (groundSemifree k) ≫ modProj (algebraVertex (groundSemifree k)) = _
  rw [← constantSections_constantEval, Category.assoc, constantEval_proj, constantSections_proj]

variable (A) (Y : Prestack k)

/-- The constant sheaves of the underlying complexes form a symmetric monoidal functor on the
operator category of the action. -/
theorem isSymMonFunctor_constant : IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y)
    (nerveMap (ActionTuple.toComplexes k A) ≫ V ≫ pullback (toPoint Y)) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, Category.assoc, pullback_proj, complexesOnPoint_proj hV]
    ext d F
    exact congrArg (fun G => F ⋙ G) ActionTuple.toComplexes_toFinPtd
  · obtain ⟨_, _, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have := quasicategory_dgAlgebra k
    have h := (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y)).2 _
      (isCoCartesianEdge_complexesOnPoint hV _
        (ActionTuple.isUniversalMap_of_isCoCartesianEdge φ he).isCoCartesianEdge_toComplexes)
    refine (congrArg (fun x => IsCoCartesianEdge (qcohProj Y)
      ((pullback (toPoint Y)).app _ (V.app _ x))) ?_).mpr h
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit hV in
variable (V) in
/-- On complexes of vector spaces these are the constant sheaves themselves. -/
theorem areNaturallyEquivalentOver_constant : AreNaturallyEquivalentOver (qcohProj Y)
    (nerveMap (ActionTuple.ofComplexes k A) ≫
      nerveMap (ActionTuple.toComplexes k A) ≫ V ≫ pullback (toPoint Y))
    (V ≫ pullback (toPoint Y)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (qcohProj Y) := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  have h : nerveMap (ActionTuple.ofComplexes k A) ≫ nerveMap (ActionTuple.toComplexes k A) =
      𝟙 (nerve (SemifreeOperators (groundAlgebra k))) := by
    ext d F
    exact congrArg (fun G => F ⋙ G) ActionTuple.ofComplexes_toComplexes
  rw [← Category.assoc, h, Category.id_comp]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- Constant sheaves invert the quasi-isomorphisms of complexes of `A`-modules. -/
theorem invertsEdge_constant {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    (hf : QuasiIso f) :
    InvertsEdge (nerveMap (ActionTuple.toComplexes k A) ≫ V ≫ pullback (toPoint Y))
      (ComposableArrows.mk₁ ((ActionTuple.single k A).map f)) := by
  have h := InfinityCat.IsInvertibleEdge.map (invertsEdge_complexesOnPoint hV _
    (isQuasiIso_toComplexes_single (k := k) f hf)) (pullback (toPoint Y))
  refine isInvertibleEdge_of_edge_eq (congrArg (fun x => (pullback (toPoint Y)).app _ (V.app _ x))
    ?_) h
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Sheaves

end SatakeTheory
