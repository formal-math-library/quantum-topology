import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Diagrams of invertible paths

A map of diagrams `φ : F ⟶ G` factors through the diagram of invertible paths in `G` starting at
images of `F`: the first map has a retraction and the second is a trivial fibration at an object
where relative lifts along `φ` up to invertible homotopy exist.

## Main definitions

* `SSet.PathSimplex`, `SSet.pathDiagram`

## Main results

* `SSet.rlp_pathEnd`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u v w

namespace SSet

variable {X Y X' Y' : SSet.{u}}

/-- Relative lifts along a map up to invertible homotopy. -/
def HasHomotopyLifts (f : X ⟶ Y) : Prop :=
  ∀ ⦃A B : SSet.{u}⦄ (i : A ⟶ B) [Mono i] (a : A ⟶ X) (b : B ⟶ Y)
    (H : Homotopy (a ≫ f) (i ≫ b)), H.IsInvertible →
      ∃ (z : B ⟶ X) (K : Homotopy (z ≫ f) b), K.IsInvertible ∧ i ≫ z = a ∧ i ▷ Δ[1] ≫ K.h = H.h

/-- A simplex of the invertible paths of a map: a simplex of the source and a path from its image,
invertible at every vertex. -/
@[ext]
structure PathSimplex (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) where
  /-- The simplex at the start. -/
  start : X.obj m
  /-- The path. -/
  path : stdSimplex.obj m.unop ⊗ Δ[1] ⟶ Y
  path_zero : ι₀ ≫ path = yonedaEquiv.symm start ≫ f
  invertible : ∀ x : (stdSimplex.obj m.unop : SSet.{u}) _⦋0⦌,
    IsEquivalenceEdge_o (Edge.mk' (path.app _ ((Edge.id x).edge, stdSimplex.objMk₁ 1)))

/-- The simplicial set of invertible paths of a map. -/
def pathSpace_o (f : X ⟶ Y) : SSet.{u} where
  obj m := PathSimplex f m
  map {m m'} g := ↾fun s ↦
    { start := X.map g s.start
      path := stdSimplex.map g.unop ▷ _ ≫ s.path
      path_zero := by
        rw [ι₀_comp_assoc, s.path_zero, ← Category.assoc]
        exact congrArg (· ≫ f) (yonedaEquiv_symm_naturality_left g.unop s.start)
      invertible := fun x ↦ isEquivalenceEdge_of_edge_eq (congrArg (s.path.app _)
        (Prod.ext (congrArg Edge.edge (Edge.map_id x (stdSimplex.map g.unop))).symm rfl))
        (s.invertible ((stdSimplex.map g.unop).app _ x)) }
  map_id m := ConcreteCategory.hom_ext _ _ fun s ↦ PathSimplex.ext (X.map_id_apply _ _)
    ((congrArg (fun t ↦ t ▷ Δ[1] ≫ s.path) (stdSimplex.map_id m.unop)).trans (by simp))
  map_comp g h := ConcreteCategory.hom_ext _ _ fun s ↦ PathSimplex.ext (X.map_comp_apply _ _ _)
    ((congrArg (fun t ↦ t ▷ Δ[1] ≫ s.path) (stdSimplex.map_comp h.unop g.unop)).trans (by simp))

/-- The start of a path. -/
def pathStart (f : X ⟶ Y) : pathSpace_o f ⟶ X where
  app m := ↾fun s ↦ s.start

/-- The end of a path. -/
noncomputable def pathEnd (f : X ⟶ Y) : pathSpace_o f ⟶ Y where
  app m := ↾fun s ↦ yonedaEquiv (n := m.unop) (ι₁ ≫ s.path)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun s ↦ by
    show yonedaEquiv (ι₁ ≫ stdSimplex.map g.unop ▷ _ ≫ s.path) = Y.map g (yonedaEquiv (ι₁ ≫ s.path))
    rw [ι₁_comp_assoc]
    refine yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
    refine Eq.trans ?_ (yonedaEquiv_symm_naturality_left g.unop (yonedaEquiv (ι₁ ≫ s.path)))
    rw [Equiv.symm_apply_apply]

/-- The constant paths. -/
def constPath (f : X ⟶ Y) : X ⟶ pathSpace_o f where
  app m := ↾fun a ↦
    { start := a
      path := fst _ _ ≫ yonedaEquiv.symm a ≫ f
      path_zero := by simp
      invertible := fun x ↦ isEquivalenceEdge_of_edge_eq
        (e := (Homotopy.constant (yonedaEquiv.symm a ≫ f)).track x) rfl
        (Homotopy.isInvertible_constant (yonedaEquiv.symm a ≫ f) x) }
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine PathSimplex.ext rfl ?_
    show fst _ _ ≫ yonedaEquiv.symm (X.map g a) ≫ f = stdSimplex.map g.unop ▷ _ ≫ fst _ _ ≫ _
    rw [whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) ((congrArg (· ≫ f)
      (yonedaEquiv_symm_naturality_left g.unop a).symm).trans (Category.assoc _ _ _))

/-- Constant paths end where they start. -/
theorem constPath_pathEnd (f : X ⟶ Y) : constPath f ≫ pathEnd f = f := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  show yonedaEquiv (ι₁ ≫ fst _ _ ≫ yonedaEquiv.symm a ≫ f) = f.app m a
  rw [ι₁_fst_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The map of paths given by a square. -/
def pathMap {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    pathSpace_o f ⟶ pathSpace_o f' where
  app m := ↾fun s ↦
    { start := a.app m s.start
      path := s.path ≫ b
      path_zero := by
        rw [← Category.assoc, s.path_zero, Category.assoc, w, ← Category.assoc,
          yonedaEquiv_symm_comp]
      invertible := fun x ↦ isEquivalenceEdge_mk'_app (s.invertible x) b }
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun s ↦
    PathSimplex.ext (NatTrans.naturality_apply a g s.start) (Category.assoc _ _ _)

/-- A map into the invertible paths gives an invertible homotopy from the image of its starts to
its ends, of which the paths are the restrictions. -/
theorem exists_homotopy_pathSpace {A : SSet.{u}} {f : X ⟶ Y} (a : A ⟶ pathSpace_o f) :
    ∃ H : Homotopy (a ≫ pathStart f ≫ f) (a ≫ pathEnd f), H.IsInvertible ∧
      ∀ m (w : A.obj m), yonedaEquiv.symm w ▷ _ ≫ H.h = (a.app m w).path := by
  let h : A ⊗ Δ[1] ⟶ Y :=
    { app := fun m ↦ ↾fun z ↦
        (a.app m z.1).path.app m (stdSimplex.objEquiv.symm (𝟙 _), z.2)
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        show (a.app m' (A.map g z.1)).path.app m' (_, _) = Y.map g _
        rw [NatTrans.naturality_apply a g z.1]
        let q : (stdSimplex.obj m.unop ⊗ Δ[1]).obj m := (stdSimplex.objEquiv.symm (𝟙 m.unop), z.2)
        refine Eq.trans ?_ (NatTrans.naturality_apply (a.app m z.1).path g q)
        refine congrArg ((a.app m z.1).path.app m') (Prod.ext ?_ rfl)
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
        rfl }
  refine ⟨
    { h := h
      rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
      h₀ := by
        ext m z
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (a.app m z).path_zero m)
          (stdSimplex.objEquiv.symm (𝟙 m.unop))).trans ?_
        refine congrArg (f.app m) ?_
        refine (yonedaEquiv_symm_app_objEquiv_symm (a.app m z).start (𝟙 _)).trans ?_
        exact X.map_id_apply _ _
      h₁ := by ext m z; rfl }, fun x ↦ ?_, fun m w ↦ ?_⟩
  · refine isEquivalenceEdge_of_edge_eq ?_ ((a.app _ x).invertible (stdSimplex.obj₀Equiv.symm 0))
    show (a.app _ x).path.app _ (_, _) = (a.app (op ⦋1⦌) ((Edge.id x).edge)).path.app _ (_, _)
    rw [show a.app (op ⦋1⦌) (Edge.id x).edge = (pathSpace_o f).map (SimplexCategory.σ 0).op
      (a.app _ x) from NatTrans.naturality_apply a (SimplexCategory.σ 0).op x]
    refine congrArg ((a.app _ x).path.app _) (Prod.ext ?_ rfl)
    exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · ext m' ⟨x, e⟩
    show (a.app m' ((yonedaEquiv.symm w).app m' x)).path.app m' (_, e) =
      (a.app m w).path.app m' (x, e)
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    rw [yonedaEquiv_symm_app_objEquiv_symm, NatTrans.naturality_apply a g.op w]
    refine congrArg ((a.app m w).path.app m') (Prod.ext ?_ rfl)
    refine stdSimplex.objEquiv.{u}.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ g).symm)
    show stdSimplex.objEquiv.{u} ((stdSimplex.map g).app m'
        (stdSimplex.objEquiv.{u}.symm (𝟙 _))) = g
    exact (Equiv.apply_symm_apply _ _).trans (Category.id_comp g)

/-- An invertible homotopy starting at an image gives a map into the invertible paths. -/
theorem exists_hom_pathSpace {B : SSet.{u}} {f : X ⟶ Y} (z : B ⟶ X) {b : B ⟶ Y}
    (K : Homotopy (z ≫ f) b) (hK : K.IsInvertible) :
    ∃ l : B ⟶ pathSpace_o f, l ≫ pathStart f = z ∧ l ≫ pathEnd f = b ∧
      ∀ m (w : B.obj m), (l.app m w).path = yonedaEquiv.symm w ▷ _ ≫ K.h := by
  let l : B ⟶ pathSpace_o f :=
    { app := fun m ↦ ↾fun w ↦
        { start := z.app m w
          path := yonedaEquiv.symm w ▷ _ ≫ K.h
          path_zero := by
            rw [ι₀_comp_assoc, K.h₀, ← Category.assoc, yonedaEquiv_symm_comp]
          invertible := fun x ↦ by
            refine isEquivalenceEdge_of_edge_eq ?_ (hK ((yonedaEquiv.symm w).app _ x))
            exact congrArg (fun p ↦ K.h.app (op ⦋1⦌) p)
              (Prod.ext (congrArg Edge.edge (Edge.map_id x (yonedaEquiv.symm w))).symm rfl) }
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        PathSimplex.ext (NatTrans.naturality_apply z g w) (by
          show yonedaEquiv.symm (B.map g w) ▷ _ ≫ K.h =
            stdSimplex.map g.unop ▷ _ ≫ yonedaEquiv.symm w ▷ _ ≫ K.h
          rw [← comp_whiskerRight_assoc]
          exact congrArg (fun t ↦ t ▷ Δ[1] ≫ K.h)
            (yonedaEquiv_symm_naturality_left g.unop w).symm) }
  refine ⟨l, rfl, ?_, fun _ _ ↦ rfl⟩
  ext m w
  show yonedaEquiv (ι₁ ≫ yonedaEquiv.symm w ▷ _ ≫ K.h) = b.app m w
  rw [ι₁_comp_assoc, K.h₁, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- With relative lifts up to invertible homotopy the ends of paths form a trivial fibration. -/
theorem rlp_pathEnd {f : X ⟶ Y} (hf : HasHomotopyLifts f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd f) := by
  intro A B i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace a
  let H' : Homotopy ((a ≫ pathStart f) ≫ f) (i ≫ b) :=
    { h := H.h
      rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
      h₀ := H.h₀.trans (Category.assoc _ _ _).symm
      h₁ := H.h₁.trans sq.w }
  obtain ⟨z, K, hK, hz, hKh⟩ :=
    hf i (a ≫ pathStart f) b H' fun x ↦
      isEquivalenceEdge_of_edge_eq (e := H.track x) rfl (hH x)
  obtain ⟨l, hl, hlb, hlp⟩ := exists_hom_pathSpace z K hK
  refine ⟨⟨⟨l, ?_, hlb⟩⟩⟩
  ext m w
  refine PathSimplex.ext ?_ ?_
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((congrArg (i ≫ ·) hl).trans hz) m) w
  · show (l.app m (i.app m w)).path = (a.app m w).path
    rw [hlp, ← yonedaEquiv_symm_comp, comp_whiskerRight_assoc, hKh]
    exact hHw m w

variable {J : Type v} [Category.{w} J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)

/-- The diagram of invertible paths of a map of diagrams. -/
def pathDiagram : J ⥤ SSet.{u} where
  obj j := pathSpace_o (φ.app j)
  map g := pathMap (F.map g) (G.map g) (φ.naturality g).symm
  map_id j := by
    ext m s
    refine PathSimplex.ext ?_ ?_
    · show (F.map (𝟙 j)).app m s.start = _
      rw [F.map_id]
      rfl
    · show s.path ≫ G.map (𝟙 j) = _
      rw [G.map_id, Category.comp_id]
      rfl
  map_comp g h := by
    ext m s
    refine PathSimplex.ext ?_ ?_
    · show (F.map (g ≫ h)).app m s.start = _
      rw [F.map_comp]
      rfl
    · show s.path ≫ G.map (g ≫ h) = _
      rw [G.map_comp, ← Category.assoc]
      rfl

/-- The starts of paths, as a map of diagrams. -/
def pathDiagramStart : pathDiagram φ ⟶ F where
  app j := pathStart (φ.app j)

/-- The ends of paths, as a map of diagrams. -/
noncomputable def pathDiagramEnd : pathDiagram φ ⟶ G where
  app j := pathEnd (φ.app j)
  naturality j j' g := by
    ext m s
    show yonedaEquiv (ι₁ ≫ s.path ≫ G.map g) = (G.map g).app m (yonedaEquiv (ι₁ ≫ s.path))
    rw [← Category.assoc, yonedaEquiv_comp]

/-- The constant paths, as a map of diagrams. -/
def pathDiagramConst : F ⟶ pathDiagram φ where
  app j := constPath (φ.app j)
  naturality j j' g := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    refine PathSimplex.ext rfl ?_
    show fst _ _ ≫ yonedaEquiv.symm ((F.map g).app m a) ≫ φ.app j' =
      (fst _ _ ≫ yonedaEquiv.symm a ≫ φ.app j) ≫ G.map g
    rw [← yonedaEquiv_symm_comp, Category.assoc, Category.assoc, Category.assoc, φ.naturality]

end SSet
