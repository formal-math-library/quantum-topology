import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Lemmas.Links3.Proofs.HigherCategory.EdgesBetween
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.MorphismFamilies

/-!
# Families of edges and mapping spaces

For two objects `x` and `y` of a simplicial space, the families of edges from `x` to `y` that are
parametrised by a simplex `⦋p⦌` form a simplicial space in `p`, and for a space of more indices a
diagram of such spaces. At `p = 0` they are the mapping space `Published3.SegalSpace.mappingSpace`,
compatibly with the maps that a map of spaces induces. An arrow also gives a constant family for
every `p`; in a fibrant Segal space this is a weak equivalence.

## Main definitions

* `Published3.Links.EdgeFamilies.toFamilies`: arrows as constant families, in a simplicial space.
* `Published3.Links.EdgeFamilies.mappingSpaceToFamilies`: the same in a space of several indices.

## Main results

* `Published3.Links.EdgeFamilies.isIso_toFamilies_app_zero`
* `Published3.Links.EdgeFamilies.isWeakEquivalence_toFamilies_app`
* `Published3.Links.EdgeFamilies.toFamilies_comp_endsFixedPostcomp`
* `Published3.Links.EdgeFamilies.isIso_mappingSpaceToFamilies_app_zero`
* `Published3.Links.EdgeFamilies.isWeakEquivalence_mappingSpaceToFamilies_app`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace Published3.SegalSpace

namespace Published3.Links.EdgeFamilies

section Line

variable {S T : SimplicialObject SSet.{u}} (x y : (S _⦋0⦌) _⦋0⦌)

/-- The value of a family parametrised by a point, an edge between the two objects. -/
private noncomputable def pointValue :
    (Canon.SimplicialSpace.endsFixedSpace x y).obj (op ⦋0⦌) ⟶
      (Canon.SimplicialSpace.edgesBetween x y : SSet.{u}) :=
  SSet.Subcomplex.lift ((Canon.SimplicialSpace.endsFixed x y _).ι ≫
      Canon.SimplicialSpace.edgeValue S) (by
    rintro l _ ⟨φ, rfl⟩
    exact (Canon.SimplicialSpace.edgeValue_mem_iff φ.1).1 φ.2)

private theorem constFamily_comp_pointValue :
    Canon.SimplicialSpace.constFamily x y (op ⦋0⦌) ≫ pointValue x y = 𝟙 _ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun e ↦ Subtype.ext ?_
  refine (Canon.SimplicialSpace.constFamily_app (op ⦋0⦌) e
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) _ (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))).trans ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id (op ⦋1⦌)) l) _).trans
    (ConcreteCategory.congr_hom ((S _⦋1⦌).map_id l) _)

private theorem mono_pointValue : Mono (pointValue x y) := by
  have h : Canon.SimplicialSpace.edgeValue S ≫ (Canon.SimplicialSpace.evalStd ⦋1⦌ S).inv ≫
      Canon.mapSpace.precomp (Canon.discreteSpaceMap
        Canon.SimplicialSpace.intervalTensorIso.inv) S = 𝟙 _ := by
    rw [Canon.SimplicialSpace.edgeValue, Category.assoc, Iso.hom_inv_id_assoc,
      ← Canon.mapSpace.precomp_comp, ← Functor.whiskerRight_comp, Iso.inv_hom_id,
      Functor.whiskerRight_id']
    rfl
  have : Mono (Canon.SimplicialSpace.edgeValue S) := mono_of_mono_fac h
  have : Mono (pointValue x y ≫ (Canon.SimplicialSpace.edgesBetween x y).ι) :=
    inferInstanceAs (Mono ((Canon.SimplicialSpace.endsFixed x y _).ι ≫
      Canon.SimplicialSpace.edgeValue S))
  exact mono_of_mono (pointValue x y) (Canon.SimplicialSpace.edgesBetween x y).ι

/-- A family parametrised by a point is an edge: the constant families are an isomorphism there. -/
private theorem isIso_constFamily :
    IsIso (Canon.SimplicialSpace.constFamily x y (op ⦋0⦌)) := by
  have := mono_pointValue x y
  refine ⟨pointValue x y, constFamily_comp_pointValue x y, ?_⟩
  rw [← cancel_mono (pointValue x y), Category.assoc, constFamily_comp_pointValue]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A constant family stays constant when it is restricted along a map of simplices. -/
private theorem constFamily_comp_map {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q) :
    Canon.SimplicialSpace.constFamily x y p ≫ (Canon.SimplicialSpace.endsFixedSpace x y).map g =
      Canon.SimplicialSpace.constFamily x y q := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Canon.SimplicialSpace.endsFixedRestrict_comp _ _).symm.trans ?_))
  exact congrArg Canon.SimplicialSpace.endsFixedRestrict
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {x y}

/-- A map of simplicial spaces carries the constant family at an edge to the one at its image. -/
private theorem endsFixedPostcomp_constFamily (F : S ⟶ T) {x' y' : (T _⦋0⦌) _⦋0⦌}
    (hx : (F.app (op ⦋0⦌)).app _ x = x') (hy : (F.app (op ⦋0⦌)).app _ y = y')
    (p : SimplexCategoryᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (e : (Canon.SimplicialSpace.edgesBetween x y : SSet.{u}).obj l)
    (e' : (Canon.SimplicialSpace.edgesBetween x' y' : SSet.{u}).obj l)
    (h : (F.app (op ⦋1⦌)).app l e.1 = e'.1) :
    ((Canon.SimplicialSpace.endsFixedPostcomp F hx hy).app p).app l
        ((Canon.SimplicialSpace.constFamily x y p).app l e) =
      (Canon.SimplicialSpace.constFamily x' y' p).app l e' := by
  refine Subtype.ext (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ ?_))
  rintro ⟨⟨f, t⟩, s⟩
  refine (congrArg ((F.app a).app m) (Canon.SimplicialSpace.constFamily_app p e f t s)).trans ?_
  refine Eq.trans ?_ (Canon.SimplicialSpace.constFamily_app p e' f t s).symm
  rw [← h, ← NatTrans.naturality_apply (F.app (op ⦋1⦌))]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.naturality (SSet.stdSimplex.objEquiv f).op) m) _

variable (x y) (k : (Fin 0 → SimplexCategory)ᵒᵖ)

/-- The mapping space from `x` to `y`, constant in the simplex that serves as parameter, goes to the
families of edges by the constant families. -/
noncomputable def toFamilies :
    (Functor.const SimplexCategoryᵒᵖ).obj ((mappingSpace (ofSimplicial.obj S) x y).obj k) ⟶
      Canon.SimplicialSpace.endsFixedSpace x y where
  app p := (EdgesBetween.edgesIso k x y).inv ≫ Canon.SimplicialSpace.constFamily x y p
  naturality _ _ g := (Category.id_comp _).trans ((congrArg ((EdgesBetween.edgesIso k x y).inv ≫ ·)
    (constFamily_comp_map x y g).symm).trans (Category.assoc _ _ _).symm)

/-- The families parametrised by a point are the mapping space. -/
instance isIso_toFamilies_app_zero : IsIso ((toFamilies x y k).app (op ⦋0⦌)) := by
  have := isIso_constFamily x y
  exact inferInstanceAs (IsIso ((EdgesBetween.edgesIso k x y).inv ≫
    Canon.SimplicialSpace.constFamily x y (op ⦋0⦌)))

/-- In a discretely fibrant Segal space the families parametrised by a simplex are weakly equivalent
to the mapping space. -/
theorem isWeakEquivalence_toFamilies_app (hF : Canon.SimplicialSpace.IsDiscretelyFibrant S)
    (hS : Canon.SimplicialSpace.IsSegalSpace S) (p : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence ((toFamilies x y k).app p) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.SimplicialSpace.isWeakEquivalence_constFamily hF hS x y p)

/-- The map of families induced by a map `F` of simplicial spaces is the map of mapping spaces. -/
theorem toFamilies_comp_endsFixedPostcomp (F : S ⟶ T) {x' y' : (T _⦋0⦌) _⦋0⦌}
    (hx : (F.app (op ⦋0⦌)).app _ x = x') (hy : (F.app (op ⦋0⦌)).app _ y = y') :
    toFamilies x y k ≫ Canon.SimplicialSpace.endsFixedPostcomp F hx hy =
      (Functor.const SimplexCategoryᵒᵖ).map ((chainSpace.map (X := ofSimplicial.obj S)
        (Y := ofSimplicial.obj T) (ofSimplicial.map F) (a := 1) (x := ![x, y]) (y := ![x', y'])
          (Fin.forall_fin_two.2 ⟨hx, hy⟩)).app k) ≫ toFamilies x' y' k :=
  NatTrans.ext (funext fun p ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    endsFixedPostcomp_constFamily F hx hy p _ _ rfl)

end Line

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (x y : X.Obj)

/-- The mapping space from `x` to `y`, constant in the simplex that serves as parameter, goes to the
diagram of families of edges by the constant families. -/
noncomputable def mappingSpaceToFamilies :
    mappingSpace X x y ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Canon.MultiSimplicialSpace.edgeFamilies (X := X) x y where
  app k :=
    { app p := (MappingSpace.homIso x y).inv.app k ≫
        Canon.MultiSimplicialSpace.homEdges (X := X) x y k ≫
          Canon.SimplicialSpace.constFamily
            (X := (Canon.MultiSimplicialSpace.slice X).flip.obj k) _ _ p
      naturality _ _ g := by
        refine (Category.id_comp _).trans ?_
        rw [← constFamily_comp_map _ _ g]
        rfl }
  naturality k k' f := NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun e : ((mappingSpace X x y).obj k).obj l ↦
      (endsFixedPostcomp_constFamily ((Canon.MultiSimplicialSpace.slice X).flip.map f)
        (Canon.MultiSimplicialSpace.objectSimplex_map (X := X) x f.unop)
        (Canon.MultiSimplicialSpace.objectSimplex_map (X := X) y f.unop) p _ _
        (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((MappingSpace.homIso x y).inv.naturality f) l) e)).symm).symm)

private theorem isIso_homEdges {Z : Canon.MultiSimplicialSpace.{u} (n + 1)} (a b : Z.Object)
    (k : (Canon.MultiSimplex n)ᵒᵖ) : IsIso (Canon.MultiSimplicialSpace.homEdges a b k) :=
  inferInstance

/-- The families parametrised by a point are the mapping space. -/
instance isIso_mappingSpaceToFamilies_app_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (((mappingSpaceToFamilies x y).app k).app (op ⦋0⦌)) := by
  have := isIso_constFamily (S := (Canon.MultiSimplicialSpace.slice X).flip.obj k)
    (Canon.MultiSimplicialSpace.objectSimplex (X := X) x k.unop)
    (Canon.MultiSimplicialSpace.objectSimplex (X := X) y k.unop)
  have := isIso_homEdges (Z := X) x y k
  exact inferInstanceAs (IsIso ((MappingSpace.homIso x y).inv.app k ≫
    Canon.MultiSimplicialSpace.homEdges (X := X) x y k ≫ Canon.SimplicialSpace.constFamily
      (X := (Canon.MultiSimplicialSpace.slice X).flip.obj k) _ _ (op ⦋0⦌)))

/-- In an injectively fibrant space that is Segal in the first direction, the families parametrised
by a simplex are weakly equivalent to the mapping space. -/
theorem isWeakEquivalence_mappingSpaceToFamilies_app (hX : Canon.IsInjectivelyFibrant X)
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hS : Canon.SimplicialSpace.IsSegalSpace ((Canon.MultiSimplicialSpace.slice X).flip.obj k))
    (p : SimplexCategoryᵒᵖ) :
    Canon.IsWeakEquivalence (((mappingSpaceToFamilies x y).app k).app p) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    ((@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_homEdges (Z := X) x y k)).comp
    (Canon.SimplicialSpace.isWeakEquivalence_constFamily
      (Canon.MultiSimplicialSpace.isDiscretelyFibrant_slice hX k) hS _ _ p))

end Published3.Links.EdgeFamilies
