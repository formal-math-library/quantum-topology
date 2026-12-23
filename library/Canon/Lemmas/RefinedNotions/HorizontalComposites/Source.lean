import Canon.HigherCat.Adjoints
import Canon.HigherCat.SegalHorizontalComposition

/-!
# Horizontal composition of 2-morphisms with fixed ends

Let `X` be an (n+2)-fold Segal space. Its 2-morphisms from an arrow `f : x ⟶ y` to an arrow
`f' : x ⟶ y` are the morphisms of the category `ArrowCat X x y`, and
`HigherCat.NUpleSimplicialSpace.horizontalComp` composes them horizontally, as a functor on
pairs. Here these 2-morphisms are read as arrows of the homotopy category of the cells of `X`,
where horizontal composition is the relation `HigherCat.AdmitsAdjoints.IsHorizontalComposite`, and
the composite given by the functor is shown to satisfy the relation.

## Main results

* `RefinedNotions.HorizontalComposites.cellArrow`, `cellArrow_faceFunctor`: a 2-morphism as an arrow
  of the cells, compatibly with the simplicial operators.
* `RefinedNotions.HorizontalComposites.existsUnique_edges`: two 2-morphisms between the short edges
  of two triangles are the short edges of exactly one 2-morphism of triangles with fixed vertices,
  whose long edge is their composite.
* `RefinedNotions.HorizontalComposites.isHorizontalComposite_horizontalComp`: the composite satisfies
  the relation.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace RefinedNotions.HorizontalComposites

section Classes

variable {n : ℕ} {W V : NUpleSimplicialSpace.{u} (n + 1)}

/-- A morphism of the category of components of a fold Segal space, together with its ends, as an
arrow of the homotopy category of the simplicial space of the levels `(j, 0, …, 0)`. -/
def arrowClass (hW : IsNFoldSegal W) {f g : ComponentCat W} (a : f ⟶ g) : HoArrow W.zeroSlice :=
  ⟨(ofSimplicial.obj W.zeroSlice).objZero (W.objZero f),
    (ofSimplicial.obj W.zeroSlice).objZero (W.objZero g), (componentHomEquiv hW f g).symm a⟩

/-- The class of a morphism starts at the image of its source. -/
theorem arrowClass_src (hW : IsNFoldSegal W) {f g : ComponentCat W} (a : f ⟶ g) :
    (arrowClass hW a).src = W.objZero f :=
  ofSimplicial_objZero _ _

/-- The class of a morphism ends at the image of its target. -/
theorem arrowClass_tgt (hW : IsNFoldSegal W) {f g : ComponentCat W} (a : f ⟶ g) :
    (arrowClass hW a).tgt = W.objZero g :=
  ofSimplicial_objZero _ _

/-- The class of a morphism given by a point of the homotopy fibre is the component of the
point. -/
theorem arrowClass_eq (hW : IsNFoldSegal W) {f g : ComponentCat W}
    {x y : (W.zeroSlice _⦋0⦌) _⦋0⦌} (hx : x = W.objZero f) (hy : y = W.objZero g)
    (q : ((ofSimplicial.obj W.zeroSlice).homSpace x y).Obj) :
    arrowClass hW (InducedCategory.homMk (eqToHom (congrArg hoCat.mk hx.symm) ≫
      hoCat.homMk q ≫ eqToHom (congrArg hoCat.mk hy)) : f ⟶ g) =
      ⟨(ofSimplicial.obj W.zeroSlice).objZero x, (ofSimplicial.obj W.zeroSlice).objZero y,
        SSet.π₀.mk q⟩ := by
  subst hx hy
  have h : (InducedCategory.homMk (eqToHom rfl ≫ hoCat.homMk q ≫ eqToHom rfl) : f ⟶ g) =
      componentHomEquiv hW f g (SSet.π₀.mk q) :=
    InducedCategory.hom_ext ((Category.id_comp _).trans (Category.comp_id _))
  unfold arrowClass
  rw [h, Equiv.symm_apply_apply]
  rfl

/-- A map on spaces of arrows with the components of the map of a map of simplicial spaces, for
any names of the images of the ends, sends a class to the image of its arrow. -/
theorem hoArrow_map_eq {Z Z' : SimplicialObject SSet.{u}} (ψ : Z ⟶ Z')
    {x y : (Z _⦋0⦌) _⦋0⦌} {x' y' : (Z' _⦋0⦌) _⦋0⦌}
    (hx : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (hf : lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      ψ.app (op ⦋1⦌) ≫ lift (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hg : lift (SSet.const x) (SSet.const y) ≫ (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) =
      𝟙 Δ[0] ≫ lift (SSet.const x') (SSet.const y'))
    (M : mapSpace Z x y ⟶ mapSpace Z' x' y')
    (hM : M = hoPullback.map (ψ.app (op ⦋1⦌)) (𝟙 Δ[0]) (ψ.app (op ⦋0⦌) ⊗ₘ ψ.app (op ⦋0⦌)) hf hg)
    (p : (mapSpace Z x y) _⦋0⦌) :
    (⟨x', y', SSet.π₀.mk (M.app (op ⦋0⦌) p)⟩ : HoArrow Z') =
      HoArrow.map ψ (⟨x, y, SSet.π₀.mk p⟩ : HoArrow Z) := by
  subst hx hy hM
  rfl

/-- The class of the image of an arrow. -/
theorem homSpaceMap_class {Z Z' : SimplicialObject SSet.{u}} (ψ : Z ⟶ Z')
    (x y : (Z _⦋0⦌) _⦋0⦌) (p : ((ofSimplicial.obj Z).homSpace x y).Obj) :
    (⟨(ofSimplicial.obj Z').objZero ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x),
      (ofSimplicial.obj Z').objZero ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y),
      SSet.π₀.mk (objMap (homSpaceMap (ofSimplicial.map ψ) x y) p)⟩ : HoArrow Z') =
      HoArrow.map ψ (⟨(ofSimplicial.obj Z).objZero x, (ofSimplicial.obj Z).objZero y,
        SSet.π₀.mk p⟩ : HoArrow Z) := by
  have e : ∀ x : (Z _⦋0⦌) _⦋0⦌, (ψ.app (op ⦋0⦌)).app (op ⦋0⦌)
      ((ofSimplicial.obj Z).objZero x) = (ofSimplicial.obj Z').objZero
        ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x) := fun x => by
    rw [ofSimplicial_objZero, ofSimplicial_objZero]
  exact hoArrow_map_eq ψ (e _) (e _)
    (by rw [lift_map, comp_lift, ← ψ.naturality, ← ψ.naturality])
    ((lift_map _ _ _ _).trans ((congrArg₂ lift
      ((SSet.const_comp _ _).trans (congrArg SSet.const (e _)))
      ((SSet.const_comp _ _).trans (congrArg SSet.const (e _)))).trans (Category.id_comp _).symm))
    ((homSpaceMap (ofSimplicial.map ψ) x y).app (op (zeroIndex 0))) rfl p

/-- The classes of morphisms are natural. -/
theorem arrowClass_map (hW : IsNFoldSegal W) (hV : IsNFoldSegal V) (φ : W ⟶ V)
    {f g : ComponentCat W} (a : f ⟶ g) :
    arrowClass hV ((componentMap φ).map a) = (arrowClass hW a).map (zeroSliceHom φ) := by
  obtain ⟨c, rfl⟩ := (componentHomEquiv hW f g).surjective a
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  have h : (componentMap φ).map (componentHomEquiv hW f g (SSet.π₀.mk p)) =
      (InducedCategory.homMk (eqToHom (hoCat_map_zeroSliceHom_obj φ f).symm ≫
        hoCat.homMk (objMap (homSpaceMap (ofSimplicial.map (zeroSliceHom φ)) _ _) p) ≫
          eqToHom (hoCat_map_zeroSliceHom_obj φ g)) :
        (componentMap φ).obj f ⟶ (componentMap φ).obj g) :=
    InducedCategory.hom_ext (congrArg (fun t => eqToHom (hoCat_map_zeroSliceHom_obj φ f).symm ≫ t ≫
      eqToHom (hoCat_map_zeroSliceHom_obj φ g)) (hoCat.map_map_homMk _ p))
  rw [h]
  refine (arrowClass_eq hV (zeroSliceHom_objZero φ f) (zeroSliceHom_objZero φ g) _).trans ?_
  refine (homSpaceMap_class (zeroSliceHom φ) _ _ p).trans ?_
  unfold arrowClass
  rw [Equiv.symm_apply_apply]
  rfl

end Classes

section Cells

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The indices of the 1-cells and 2-cells in the two descriptions. -/
def cellIndexIso (n : ℕ) (a b : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, b) ≅
      (consFunctor (n + 1)).obj (a, (consFunctor n).obj (b, zeroIndex n)) :=
  Pi.isoMk fun i => Fin.cases (Iso.refl a) (fun j => Fin.cases (Iso.refl b)
    (fun _ => Iso.refl _) j) i

/-- The simplices of the first direction with given vertices, seen among all simplices: the
paths at the vertices are forgotten. -/
def toCells {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    (X.vertexFibre a).zeroSlice ⟶ (X.cells 1) _⦋m⦌ where
  app b := hoPullback.fst _ _ ≫ X.map (cellIndexIso n ⦋m⦌ b.unop).hom.op
  naturality b b' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ X.map (cellIndexIso n ⦋m⦌ b'.unop).hom.op) (hoPullback.map_fst _ _ _
        ((X.vertices m).naturality _).symm ((X.vertexPoint a).naturality _).symm)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm)
    refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
    refine Quiver.Hom.unop_inj (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    all_goals rfl

/-- The map of fibres given by a map of vertices covers the simplicial operator. -/
theorem vertexFibreMap_fst {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (X.vertexFibreMap φ h).app k ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (X.curry.map φ.op).app k := by
  dsimp only [vertexFibreMap, hoPullbackFunctor.map]
  exact hoPullback.map_fst _ _ _ _ _

/-- Forgetting the paths is compatible with the simplicial operators. -/
theorem toCells_naturality {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) :
    zeroSliceHom (X.vertexFibreMap φ h) ≫ toCells X b = toCells X a ≫ (X.cells 1).map φ.op := by
  refine NatTrans.ext (funext fun c => ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ X.map (cellIndexIso n ⦋l⦌ c.unop).hom.op) (vertexFibreMap_fst X φ h _)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm)
  refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
  refine Quiver.Hom.unop_inj (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  all_goals rfl

variable {X} (hX : IsNFoldSegal X)

/-- A 2-morphism between simplices of the first direction with given vertices, as an arrow of the
homotopy category of the cells. -/
def cellArrow {m : ℕ} {a : Fin (m + 1) → X.Obj} {f g : FibreCat X a} (u : f ⟶ g) :
    HoArrow ((X.cells 1) _⦋m⦌) :=
  (arrowClass (hX.vertexFibre a) u).map (toCells X a)

/-- The simplicial operators of the first direction act on 2-morphisms with given vertices as on
all arrows. -/
theorem cellArrow_faceFunctor {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) {f g : FibreCat X a}
    (u : f ⟶ g) :
    cellArrow hX ((X.faceFunctor φ h).map u) = (cellArrow hX u).map ((X.cells 1).map φ.op) := by
  unfold cellArrow faceFunctor
  rw [arrowClass_map (hX.vertexFibre a) (hX.vertexFibre b), HoArrow.map_map, HoArrow.map_map,
    toCells_naturality]

/-- A simplex of the first direction with given vertices, as a point of the cells. -/
def cellPoint {m : ℕ} {a : Fin (m + 1) → X.Obj} (f : FibreCat X a) :
    (((X.cells 1) _⦋m⦌) _⦋0⦌) _⦋0⦌ :=
  ((toCells X a).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexFibre a).objZero f)

/-- The arrow of a 2-morphism starts at its source. -/
theorem cellArrow_src {m : ℕ} {a : Fin (m + 1) → X.Obj} {f g : FibreCat X a} (u : f ⟶ g) :
    (cellArrow hX u).src = cellPoint f :=
  congrArg (fun p => ((toCells X a).app (op ⦋0⦌)).app (op ⦋0⦌) p)
    (arrowClass_src (hX.vertexFibre a) u)

/-- The arrow of a 2-morphism ends at its target. -/
theorem cellArrow_tgt {m : ℕ} {a : Fin (m + 1) → X.Obj} {f g : FibreCat X a} (u : f ⟶ g) :
    (cellArrow hX u).tgt = cellPoint g :=
  congrArg (fun p => ((toCells X a).app (op ⦋0⦌)).app (op ⦋0⦌) p)
    (arrowClass_tgt (hX.vertexFibre a) u)

variable {x y z : X.Obj} {s t : FibreCat X ![x, y, z]}

/-- The long edge of a 2-morphism of triangles with fixed vertices is a horizontal composite of
its two short edges. -/
theorem isHorizontalComposite_edges (u : s ⟶ t) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
      (cellArrow hX ((X.firstEdge x y z).map u)) (cellArrow hX ((X.secondEdge x y z).map u))
      (cellArrow hX ((X.longEdge x y z).map u)) := by
  refine ⟨cellArrow hX u, cellArrow_src hX u, cellArrow_tgt hX u, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (cellArrow_faceFunctor hX _ _ u).symm
    exact congrArg (fun θ => (cellArrow hX u).map ((X.cells 1).map (Quiver.Hom.op θ)))
      (by ext i; fin_cases i <;> rfl)
  · refine Eq.trans ?_ (cellArrow_faceFunctor hX _ _ u).symm
    exact congrArg (fun θ => (cellArrow hX u).map ((X.cells 1).map (Quiver.Hom.op θ)))
      (by ext i; fin_cases i <;> rfl)
  · refine Eq.trans ?_ (cellArrow_faceFunctor hX _ _ u).symm
    exact congrArg (fun θ => (cellArrow hX u).map ((X.cells 1).map (Quiver.Hom.op θ)))
      (by ext i; fin_cases i <;> rfl)

/-- Two 2-morphisms between the short edges of two triangles are the short edges of exactly one
2-morphism of triangles with fixed vertices, and its long edge is their composite
(`HigherCat.NUpleSimplicialSpace.horizontalComp`), moved along the cells of the two triangles. -/
theorem existsUnique_edges (a : (X.firstEdge x y z).obj s ⟶ (X.firstEdge x y z).obj t)
    (b : (X.secondEdge x y z).obj s ⟶ (X.secondEdge x y z).obj t) :
    ∃! u : s ⟶ t, (X.firstEdge x y z).map u = a ∧ (X.secondEdge x y z).map u = b ∧
      (X.longEdge x y z).map u = (triangleCell hX x y z).hom.app s ≫
        (horizontalComp hX x y z).map (X := (X.twoEdges x y z).obj s)
          (Y := (X.twoEdges x y z).obj t) (a, b) ≫ (triangleCell hX x y z).inv.app t := by
  have := isEquivalence_twoEdges hX x y z
  obtain ⟨u, hu⟩ := (X.twoEdges x y z).map_surjective
    ((a, b) : (X.twoEdges x y z).obj s ⟶ (X.twoEdges x y z).obj t)
  refine ⟨u, ⟨congrArg Prod.fst hu, congrArg Prod.snd hu, ?_⟩, fun v hv =>
    (X.twoEdges x y z).map_injective ((Prod.ext hv.1 hv.2.1).trans hu.symm)⟩
  rw [← hu]
  exact (NatIso.naturality_2 (triangleCell hX x y z) u).symm

/-- The horizontal composite of two 2-morphisms with fixed ends
(`HigherCat.NUpleSimplicialSpace.horizontalComp`), moved along the cells of any two triangles on
their ends, is a horizontal composite in the cells of `X`. -/
theorem isHorizontalComposite_horizontalComp
    (a : (X.firstEdge x y z).obj s ⟶ (X.firstEdge x y z).obj t)
    (b : (X.secondEdge x y z).obj s ⟶ (X.secondEdge x y z).obj t) :
    AdmitsAdjoints.IsHorizontalComposite (X.cells 1) (cellPoint s) (cellPoint t)
      (cellArrow hX a) (cellArrow hX b) (cellArrow hX ((triangleCell hX x y z).hom.app s ≫
        (horizontalComp hX x y z).map (X := (X.twoEdges x y z).obj s)
          (Y := (X.twoEdges x y z).obj t) (a, b) ≫ (triangleCell hX x y z).inv.app t)) := by
  obtain ⟨u, ⟨ha, hb, hc⟩, -⟩ := existsUnique_edges hX a b
  rw [← hc]
  subst ha hb
  exact isHorizontalComposite_edges hX u

end Cells

end RefinedNotions.HorizontalComposites
