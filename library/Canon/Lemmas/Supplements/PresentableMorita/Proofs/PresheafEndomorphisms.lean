/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainCells
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.RepresentablePoints

/-!
# The 2-endomorphisms of the algebra of presheaves in the part with duals

Let `C` be a rigid braided category in which all idempotents split.  The points with all iterated
adjoints of the algebra of presheaves on `C` are atomic, so they are the objects of `C` (Lurie,
On the classification of topological field theories, Warning 4.4.13).  So in the part with duals the
2-endomorphisms of the algebra are `C`.

## Main results

* `Supplements.PresheafObjects.mk_mem_range_b_of_mem_adjointableCells`
* `Supplements.PresheafObjects.areWeaklyEquivalent`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat CobordismLurie.DualizablePart
open CobordismProgram (AreWeaklyEquivalent)
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- The map to the space of marks with one mark. -/
def toOneMark (Z : SimplicialObject SSet.{u}) : Z ⟶ discreteSpace PUnit.{u + 1} where
  app _ := { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A simplicial space with contractible values has one mark. -/
theorem isWeakEquivalence_toOneMark {Z : SimplicialObject SSet.{u}} {b : SimplexCategoryᵒᵖ}
    (h : IsWeakEquivalence (toUnit (Z.obj b))) : IsWeakEquivalence ((toOneMark Z).app b) := by
  let i : (discreteSpace PUnit.{u + 1}).obj b ⟶ 𝟙_ SSet.{u} := toUnit _
  have : IsIso i := by
    have (d : SimplexCategoryᵒᵖ) : IsIso (i.app d) := (isIso_iff_bijective _).2
      ⟨fun (_ : PUnit) (_ : PUnit) _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app i
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso i)
    ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp h)

/-- Cells of the image of a map, under an equality of shapes. -/
theorem exists_map_eqToHom_eq {M N : NUpleSimplicialSpace.{u} 3} (b : M ⟶ N)
    {K L : Fin 3 → SimplexCategory} (h : K = L) (m : (M.obj (op K)) _⦋0⦌) :
    ∃ m' : (M.obj (op L)) _⦋0⦌,
      (N.map (eqToHom h).op).app _ ((b.app _).app _ m') = (b.app _).app _ m := by
  subst h
  refine ⟨m, ?_⟩
  rw [eqToHom_refl, op_id, N.map_id]
  rfl

/-- Maps keep identities. -/
theorem edgeOf_zero_map {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    (y : levelPoint Y 0) :
    edgeOf Y' (((φ.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y) 0 0 =
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y y 0 0) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (φ.naturality (SimplexCategory.mkOfLe (0 : Fin 1) (0 ⊔ 0) le_sup_left).op) (op ⦋0⦌))
      (op ⦋0⦌)) y).symm

section Atomic

variable {A : Type (u + 1)} [Category.{u} A] {V W : SSet.{u + 1}} [SSet.Quasicategory V]
  {F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V} {w : W ⟶ V} (hw : IsCoCartesianFibration w)
  {x : (nerve A) _⦋0⦌}

omit [SSet.Quasicategory V] in
/-- If the chains of points satisfy the Segal conditions and are trivial where the second direction
is, their 2-morphisms form a marked space with one mark. -/
theorem isMarked_chainShapes (hN : IsNUpleSegal ((chainLifts F w).obj ⟨op ⦋0⦌, x⟩))
    (h : ∀ K : Fin 3 → SimplexCategory, K 1 = ⦋0⦌ →
      IsWeakEquivalence (toUnit (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op K)))) :
    IsMarked (toOneMark (shapeLifts w (chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)) _⦋0⦌)) :=
  let Φ := chainCellsIso F w ⟨op ⦋0⦌, x⟩
  { row := fun a => (hN.isSegalSpace_cells_row (by decide : 2 < 3) a).of_iso (Φ.app a)
    column := fun b => (hN.isSegalSpace_cells_column (by decide) (by decide : 2 < 3) b).of_iso
      (Functor.isoWhiskerRight Φ _)
    mark := fun b => isWeakEquivalence_toOneMark ((congrArg IsWeakEquivalence
      (toUnit_unique _ _)).mp ((isWeakEquivalence_of_isIso ((Φ.inv.app (op ⦋0⦌)).app b)).comp
        (h ((cellIndexFunctor 2 3).obj (⦋0⦌, b.unop)) rfl))) }

/-- The identity, read in the spaces of lifts. -/
theorem exists_vertexPoint_unit {M : NUpleSimplicialSpace.{u + 1} 3}
    (b : M ⟶ (chainLifts F w).obj ⟨op ⦋0⦌, x⟩) {v : V _⦋0⦌}
    (hv : ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj (op ⦋1⦌)).unop.hom.app _
      (lastStart F x (op ⦋1⦌)) = v)
    (θ : (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) = ![⦋1⦌, ⦋1⦌, ⦋0⦌])
    (m₀ : (M.obj (op ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌)))) _⦋0⦌) :
    ∃ (m : (M.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) (u : (fibre w v : SSet.{u + 1}) _⦋0⦌)
      (y : levelPoint (shapeLifts w (chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements))) 0),
      u.1 = memberPoint F w x ((b.app _).app _ m) ∧
        ((atPoint hw _ hv).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf _ y 0 0) = vertexPoint u := by
  let Φ := chainCellsIso F w ⟨op ⦋0⦌, x⟩
  let β := HigherCat.Bridge.cellsMap 2 b
  let m₁ : levelPoint (M.cells 2) 1 := edgeOf (M.cells 2) m₀ 0 0
  obtain ⟨m, e₁⟩ := exists_map_eqToHom_eq b θ m₁
  obtain ⟨u, hu, hu'⟩ := exists_vertexPoint_chainCellsIso hw hv θ ((b.app _).app _ m)
  rw [e₁] at hu
  let z : levelPoint (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).cells 2) 0 :=
    ((β.app (op ⦋0⦌)).app (op ⦋0⦌)).app _ m₀
  have hz : edgeOf _ z 0 0 = ((β.app (op ⦋1⦌)).app (op ⦋0⦌)).app _ m₁ := edgeOf_zero_map β m₀
  refine ⟨m, u, ((Φ.hom.app (op ⦋0⦌)).app (op ⦋0⦌)).app _ z, hu', ?_⟩
  rw [edgeOf_zero_map Φ.hom z, hz]
  exact hu

include hw in
/-- **Points with all iterated adjoints are atomic**, with opposite arrows, if pairs of points have
composites that preserve small colimits. -/
theorem isAtomic_of_mem_adjointableCells
    (hm : IsMarked (toOneMark
      (shapeLifts w (chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)) _⦋0⦌)))
    {v : V _⦋0⦌} (hv : F.app _ (x, NDelta.pt ![⦋1⦌, ⦋1⦌]) = v)
    (hP : ∀ (v₂ : V _⦋0⦌) (f : Fin 3 → Fin 3 → SSet.Edge v₂ v), (∀ i j, (f i j).edge =
      (lift (SSet.const x) (𝟙 _) ≫ F).app _ (NDelta.shapeEdge (triangleSide i j)).edge) →
      ∀ g : Fin 3 → Fin 3 → ((fibre w v₂ : SSet.{u + 1}) ⟶ fibre w v),
        (∀ i j, IsAssociatedFunctor w (f i j) (g i j)) → ∀ y : (fibre w v : SSet.{u + 1}) _⦋0⦌,
          ∃ P : (fibre w v : SSet.{u + 1}) ⟶ fibre w v₂, AreNaturallyEquivalent (P ≫ g 0 1) (𝟙 _) ∧
            AreNaturallyEquivalent (P ≫ g 1 2) (SSet.const y) ∧
              SSet.PreservesSmallColimits.{v} (SSet.opFunctor.map (P ≫ g 0 2)))
    {M : NUpleSimplicialSpace.{u + 1} 3} (b : M ⟶ (chainLifts F w).obj ⟨op ⦋0⦌, x⟩)
    (hM : ∀ K, Nonempty ((M.obj (op K)) _⦋0⦌))
    (hb : ∀ (m : (M.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) (p : (fibre w v : SSet.{u + 1}) _⦋0⦌),
      p.1 = memberPoint F w x ((b.app _).app _ m) →
        IsAtomic.{v} (C := SSet.opFunctor.obj (fibre w v)) (SSet.opObjEquiv.symm p))
    {z : (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌}
    (hz : SSet.π₀.mk z ∈ adjointableCells _ _) :
    ∃ p : (fibre w v : SSet.{u + 1}) _⦋0⦌, p.1 = memberPoint F w x z ∧
      IsAtomic.{v} (C := SSet.opFunctor.obj (fibre w v)) (SSet.opObjEquiv.symm p) := by
  have hI : (lastShape 2).obj ⦋1⦌ = ![⦋1⦌, ⦋1⦌] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hv₁ : ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj (op ⦋1⦌)).unop.hom.app _
      (lastStart F x (op ⦋1⦌)) = v :=
    (chainShapes_hom_lastStart (op ⦋1⦌)).trans
      ((congrArg (fun I => F.app (op ⦋0⦌) (x, NDelta.pt I)) hI).trans hv)
  have hv₂ := chainShapes_hom_lastStart (F := F) (x := x) (op ⦋2⦌)
  choose e he using exists_sideEdge F x
  have θ : (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) = ![⦋1⦌, ⦋1⦌, ⦋0⦌] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨m₀⟩ := hM ((cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌))
  obtain ⟨m, u, y, hu, hy⟩ := exists_vertexPoint_unit hw b hv₁ θ m₀
  obtain ⟨r, hr, hr'⟩ := exists_vertexPoint_chainCellsIso hw hv₁ θ z
  let f (i j : Fin 3) := ((e i j).map ((chainShapes F
    (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj (op ⦋2⦌)).unop.hom).ofEq hv₂
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ((chainShapes F ⟨op ⦋0⦌, x⟩).map
        (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).unop) (op ⦋0⦌)) _).trans hv₁)
  exact ⟨r, hr', isAtomic_of_mem_adjointable hw hm (leftAnodyne_shapeStart _)
    (leftAnodyne_shapeStart _) hv₁ hv₂ e f (fun _ _ => rfl) (hP _ f he)
    (mapπ₀_mem_adjointable (chainCellsIso F w ⟨op ⦋0⦌, x⟩).hom (hz (eqToHom θ).op)) hr y
    (congrArg SSet.π₀.mk hy) (hb m u hu)⟩

end Atomic

namespace PresheafObjects

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} {P : PresentableMorita S T}
  (hT : IsOpposite T) (X : PresheafObjects P)

/-- The rigid braided categories have cells of all shapes. -/
theorem nonempty_M (x) (K : Fin 3 → SimplexCategory) :
    Nonempty (((X.M.obj x).obj (op K)) _⦋0⦌) := by
  let C := (firstObject RigidBraided).obj x
  let L := (freezeFunctor (1 : Fin 3) fun _ => ⦋1⦌).obj (zeroIndex 3)
  obtain ⟨c, -⟩ := (C.property.1.2 1 rfl 1 rfl (zeroIndex 3)).bijective_mapπ₀.2
    (SSet.π₀.mk PUnit.unit)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨m, -⟩ := (X.isWeakEquivalence_a x (op L)).bijective_mapπ₀.2
    (SSet.π₀.mk (⟨c⟩ : ((liftedDiagram.obj C).obj (op L)) _⦋0⦌))
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective m
  let g : K ⟶ L := fun i => SimplexCategory.const (K i) (L i) 0
  exact ⟨((X.M.obj x).map g.op).app _ m⟩

include hT

/-- **The points with all iterated adjoints are the objects of the category**, if its idempotents
split. -/
theorem mk_mem_range_b_of_mem_adjointableCells (C : RigidBraided) (hC : splitIdempotents C)
    (z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj
      ⟨op ⦋0⦌, C.vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌)
    (hz : SSet.π₀.mk z ∈ adjointableCells _ _) :
    SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := by
  have hP := S.isPointing hT
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  have hA := P.values_algebra hP one_le_two (X.r.app _ C.vertex)
  have eA : lift (SSet.const (X.r.app _ C.vertex)) (𝟙 (NDelta.{1} 2)) ≫ P.values =
      lift (SSet.const C.vertex) (𝟙 _) ≫ X.r ▷ _ ≫ P.values := by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
  rw [eA] at hA
  obtain ⟨p, hp, ha⟩ := isAtomic_of_mem_adjointableCells hP.isCoCartesianFibration
    (isMarked_chainShapes (P.isNUpleSegal_chainLifts hP X.r _)
      fun _ hK => P.isWeakEquivalence_toUnit_chainLifts hP X.r _ (.inr hK)) rfl
    (fun _ _ hf g hg => S.exists_pairing hT hA.1 hA.2 hf g hg) (X.b.app ⟨op ⦋0⦌, C.vertex⟩)
    (X.nonempty_M _) (X.isAtomic hT rfl) hz
  exact X.mk_mem_range_b_of_isAtomic hT rfl hC z p hp ha

/-- **In the part with duals the 2-endomorphisms of the algebra of presheaves are the
category**, when its idempotents split. -/
theorem areWeaklyEquivalent
    (θ : nerve splitIdempotents.FullSubcategory ⟶ (P.E.obj (1 : ℕ)).core)
    (hθ : θ ≫ ((dualPartIncl P.source).app (1 : ℕ)).app _ =
      nerveMap splitIdempotents.ι ≫ X.r ≫ P.completion.app _) :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (CategoryOfElements.map θ ⋙ twoEndomorphismFamilies (P.π.app (1 : ℕ))))
      (Functor.uncurry.obj (CategoryOfElements.map (nerveMap splitIdempotents.ι) ⋙
        firstObject RigidBraided ⋙ liftedDiagram)) :=
  X.areWeaklyEquivalent_of_representable hT (X.mk_mem_range_b_of_mem_adjointableCells hT) θ hθ

end PresheafObjects

end Supplements

end
