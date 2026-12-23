import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ChainStarts
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ShapeLifts

/-!
# The chains of a member of a family

A member of a family of diagrams has a value at every object of `Δ²`.  The lifts of the member to
chains, as a simplicial space in the length of the chains, are the classifying diagram of the fibre
over this value.

## Main definitions

* `Supplements.lastShapes I J`: the shapes `(I, J, k)`.
* `Supplements.memberChains`: the map to the classifying diagram.

## Main results

* `Supplements.isWeakEquivalence_memberChains`
* `Supplements.memberChains_value`: the objects of the chains.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace Supplements

/-- A map of triples of simplices. -/
def entriesMap {I J K I' J' K' : SimplexCategory} (f : I ⟶ I') (g : J ⟶ J') (h : K ⟶ K') :
    (![I, J, K] : Fin 3 → SimplexCategory) ⟶ ![I', J', K'] :=
  fun i => match i with
    | 0 => f
    | 1 => g
    | 2 => h

/-- The shapes with two given entries. -/
def lastShapes (I J : SimplexCategory) : SimplexCategory ⥤ (Fin 3 → SimplexCategory) where
  obj k := ![I, J, k]
  map f := entriesMap (𝟙 I) (𝟙 J) f
  map_id _ := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  map_comp _ _ := funext fun i => match i with
    | 0 => (Category.comp_id (𝟙 I)).symm
    | 1 => (Category.comp_id (𝟙 J)).symm
    | 2 => rfl

/-- Their first entries are the given ones. -/
theorem initFunctor_obj_lastShapes (I J k : SimplexCategory) :
    (initFunctor 2).obj ((lastShapes I J).obj k) = ![I, J] :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

variable {A : Type (u + 1)} [Category.{u} A]

/-- Maps that are identities keep the start of a shape. -/
theorem familyShapes_map_shapeStart (a : (nerve A).Elements) {I I' : Fin 2 → SimplexCategory}
    (g : I' ⟶ I) (h : I' = I) (hg : ∀ i, HEq (g i) (𝟙 (I i))) :
    ((familyShapes (nerve A) 2).map ((𝟙 a, g.op) : (a, op I) ⟶ (a, op I'))).unop.left.app _
      (shapeStart (a, op I')) = shapeStart (a, op I) := by
  subst h
  obtain rfl : g = 𝟙 _ := funext fun i => eq_of_heq (hg i)
  exact congrArg (fun t => t.unop.left.app (op ⦋0⦌) (shapeStart (a, op I')))
    ((familyShapes (nerve A) 2).map_id (a, op I'))

variable {V W : SSet.{u + 1}} (F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V) (x : (nerve A) _⦋0⦌)

/-- The shape of a member of a family, over the base. -/
abbrev memberShape (I : Fin 2 → SimplexCategory) : Over V :=
  (Over.map F).obj ((familyShapes (nerve A) 2).obj ((⟨op ⦋0⦌, x⟩ : (nerve A).Elements), op I)).unop

/-- The start of the shape lies over the value of the member. -/
theorem memberShape_hom_shapeStart (I : Fin 2 → SimplexCategory) :
    (memberShape F x I).hom.app _ (shapeStart (⟨op ⦋0⦌, x⟩, op I)) =
      F.app _ (x, NDelta.pt I) := by
  refine congrArg (F.app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  exact (congrArg ((SSet.yonedaEquiv.symm x).app (op ⦋0⦌))
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).trans
      (SSet.yonedaEquiv_symm_app_id x)

variable {F x} {w : W ⟶ V} [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)
  {I J : SimplexCategory} {v : V _⦋0⦌} (hv : F.app _ (x, NDelta.pt ![I, J]) = v)

omit [SSet.Quasicategory V] in
include hv in
/-- The shapes with two given entries start over one value. -/
theorem memberShape_hom_lastShapes (k : SimplexCategory) :
    (memberShape F x ((initFunctor 2).obj ((lastShapes I J).obj k))).hom.app _
      (shapeStart (⟨op ⦋0⦌, x⟩, op ((initFunctor 2).obj ((lastShapes I J).obj k)))) = v :=
  (memberShape_hom_shapeStart F x _).trans ((congrArg (fun I => F.app (op ⦋0⦌) (x, NDelta.pt I))
    (initFunctor_obj_lastShapes I J k)).trans hv)

/-- **The lifts of a member of a family to chains**, as chains in the fibre over its value. -/
def memberChains : (lastShapes I J).op ⋙ (chainLifts F w).obj ⟨op ⦋0⦌, x⟩ ⟶
    classifyingDiagram (fibre w v : SSet.{u + 1}) where
  app k := atPointApp hw _ (memberShape_hom_lastShapes hv k.unop) k.unop
  naturality k k' θ := by
    refine (cancel_mono (coreToChains k'.unop hw v)).1 ?_
    let a : (nerve A).Elements := ⟨op ⦋0⦌, x⟩
    let G := Functor.prod' ((𝟭 _).prod (initFunctor 2).op ⋙ familyShapes (nerve A) 2 ⋙
      (Over.map F).op) (CategoryTheory.Prod.snd _ _ ⋙
        (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙ fibreChainsOver w)
    have h := spacesOver_map_atPoint (G.map ((𝟙 a, ((lastShapes I J).map θ.unop).op) :
      (a, op ((lastShapes I J).obj k.unop)) ⟶ (a, op ((lastShapes I J).obj k'.unop))))
        (shapeStart (a, op ((initFunctor 2).obj ((lastShapes I J).obj k'.unop))))
        (familyShapes_map_shapeStart a ((initFunctor 2).map ((lastShapes I J).map θ.unop))
          ((initFunctor_obj_lastShapes I J _).trans (initFunctor_obj_lastShapes I J _).symm)
          (Fin.forall_fin_two.2 ⟨HEq.rfl, HEq.rfl⟩))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atPointApp_comp hw _ _ _)).trans
      (h.trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (classifyingDiagram_map_coreToChains hw v θ).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ _) (atPointApp_comp hw _ (memberShape_hom_lastShapes hv k.unop) _).symm

/-- The lifts of a shape are the chains at its start. -/
theorem isWeakEquivalence_atPointApp (s : Over V) {p : s.left _⦋0⦌}
    (hp : SSet.leftAnodyne (SSet.const p : Δ[0] ⟶ s.left)) (hv : s.hom.app _ p = v)
    (l : SimplexCategory) : IsWeakEquivalence (atPointApp hw s hv l) :=
  isWeakEquivalence_atPoint hw (S := (Functor.const SimplexCategoryᵒᵖ).obj (op s)) (b := op ⦋0⦌)
    hp hv (op l)

/-- **The lifts are all chains** in the fibre. -/
theorem isWeakEquivalence_memberChains (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((memberChains hw hv).app k) :=
  isWeakEquivalence_atPointApp hw
    (memberShape F x ((initFunctor 2).obj ((lastShapes I J).obj k.unop)))
    (leftAnodyne_shapeStart (⟨op ⦋0⦌, x⟩, op ((initFunctor 2).obj ((lastShapes I J).obj k.unop))))
    (memberShape_hom_lastShapes hv k.unop) k.unop

/-- The object of a chain of length zero is the point of the lift. -/
theorem memberChains_value {v : V _⦋0⦌} (hv : F.app _ (x, NDelta.pt ![⦋1⦌, ⦋1⦌]) = v)
    (z : (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) :
    ((SSet.evalAt (fibre w v : SSet.{u + 1}) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (((memberChains hw hv).app (op ⦋0⦌)).app _ z).1).1 = memberPoint F w x z := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (atPointApp_comp hw _ (memberShape_hom_lastShapes hv ⦋0⦌) ⦋0⦌) (op ⦋0⦌)) z
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.NerveCube.ihom_map_evalAt
    (fibre w v).ι (SSet.stdSimplex.obj₀Equiv.symm 0)) _) _).symm.trans
      ((congrArg (fun c => (SSet.evalAt W _).app _ c.1.1) h).trans ?_)
  exact congrArg (fun t => (SSet.evalAt W _).app _
    (z.1.app (op ⦋0⦌) (shapeStart (⟨op ⦋0⦌, x⟩, (initFunctor 2).op.obj _), t)).1.1)
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

end Supplements

end
