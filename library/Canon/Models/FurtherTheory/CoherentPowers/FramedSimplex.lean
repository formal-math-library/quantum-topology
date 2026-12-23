import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection
import Canon.Models.FurtherTheory.CoherentPowers.SimplexVertex

/-!
# Simplices with a frame

The simplices of a simplicial set `A` with a frame, that is with a vertex and a dimension, form a
category over the category of simplices. Maps on the nerves of the frames of the simplices of `A`
that are natural in the simplex are the same as a map on its nerve: the frames of a chain move to
its last simplex.

## Main definitions

* `FurtherTheory.FramedSimplex`, with the map `FurtherTheory.FramedSimplex.toSimplicialSet` to `A`
* `FurtherTheory.FramedSimplex.ofFamily`, `FurtherTheory.FramedSimplex.ofFrames`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace FurtherTheory

open InfinityCat

variable {A V K : SSet.{u}}

/-- A simplex of `A` with a frame. -/
structure FramedSimplex (A : SSet.{u}) : Type u extends SimplexOf A where
  /-- The frame. -/
  frame : Frame.{u} len.len

namespace FramedSimplex

/-- An operator that carries the second simplex to the first, with a morphism of frames in the
second simplex. -/
structure Hom (x y : FramedSimplex A) : Type u
    extends SimplexOf.Hom x.toSimplexOf y.toSimplexOf where
  /-- The morphism of frames. -/
  frame : (Frame.map operator.toOrderHom).obj x.frame ⟶ y.frame

/-- Morphisms are given by the operators and the paths. -/
theorem Hom.ext' {x y : FramedSimplex A} {f g : Hom x y} (h : f.operator = g.operator)
    (hf : f.frame.operator = g.frame.operator) (hp : ∀ t, f.frame.path t = g.frame.path t) :
    f = g := by
  obtain ⟨⟨θ, hθ⟩, f⟩ := f
  obtain ⟨⟨θ', hθ'⟩, g⟩ := g
  obtain rfl : θ = θ' := h
  obtain rfl : f = g := Frame.hom_ext hf hp
  rfl

instance category : SmallCategory (FramedSimplex A) where
  Hom := Hom
  id x := ⟨𝟙 x.toSimplexOf, 𝟙 x.frame⟩
  comp f g := ⟨f.toHom.comp g.toHom, (Frame.map g.operator.toOrderHom).map f.frame ≫ g.frame⟩
  id_comp f := Hom.ext' (Category.id_comp _) (Category.comp_id _) fun t =>
    (congrArg (· ∪ _) Set.image_singleton).trans
      (Set.union_eq_right.2 (Set.singleton_subset_iff.2 (f.frame.left_mem t)))
  comp_id f := Hom.ext' (Category.comp_id _) (Category.id_comp _) fun t =>
    (congrArg (· ∪ _) (Set.image_id _)).trans
      (Set.union_eq_left.2 (Set.singleton_subset_iff.2 (f.frame.right_mem t)))
  assoc f g h := Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _).symm fun t => by
    refine (congrArg (· ∪ _) (Set.image_union _ _ _)).trans ((Set.union_assoc _ _ _).trans ?_)
    exact congrArg (· ∪ _) (Set.image_image _ _ _)

/-- The vertex of the frame. -/
def toSimplexVertex (A : SSet.{u}) : FramedSimplex A ⥤ SimplexVertex A where
  obj x := ⟨x.toSimplexOf, x.frame.index⟩
  map f := ⟨f.toHom, Frame.Hom.le f.frame⟩

/-- The map that sends a chain of simplices with frames to the simplex spanned by the vertices. -/
def toSimplicialSet (A : SSet.{u}) : nerve (FramedSimplex A) ⟶ A :=
  nerveMap (toSimplexVertex A) ≫ SimplexVertex.toSimplicialSet A

/-- The morphisms that carry the vertex to the vertex. -/
def fixesIndex (A : SSet.{u}) : MorphismProperty (FramedSimplex A) :=
  (SimplexVertex.fixesVertex A).inverseImage (toSimplexVertex A)

/-- A morphism of frames out of a frame with an equal vertex. -/
def withSource {n : ℕ} {x y : Frame.{u} n} (f : x ⟶ y) {i : Fin (n + 1)} (h : x.index = i) :
    (⟨x.len, i⟩ : Frame.{u} n) ⟶ y where
  operator := f.operator
  path := f.path
  monotone := f.monotone
  left_mem := h ▸ f.left_mem
  right_mem := f.right_mem
  subset_Icc := h ▸ f.subset_Icc

variable {l : SimplexCategory}

/-- The operators of a chain compose. -/
theorem operator_apply (c : ComposableArrows (FramedSimplex A) l.len) {i j k : Fin (l.len + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (t : Fin ((c.obj i).len.len + 1)) :
    (c.map (homOfLE hjk)).operator.toOrderHom ((c.map (homOfLE hij)).operator.toOrderHom t) =
      (c.map (homOfLE (hij.trans hjk))).operator.toOrderHom t := by
  rw [show homOfLE (hij.trans hjk) = homOfLE hij ≫ homOfLE hjk from rfl, c.map_comp]
  rfl

/-- The frames of a chain, in its last simplex. -/
def frames (c : ComposableArrows (FramedSimplex A) l.len) :
    ComposableArrows (Frame.{u} (c.obj (Fin.last _)).len.len) l.len where
  obj j := (Frame.map (c.map (homOfLE (Fin.le_last j))).operator.toOrderHom).obj (c.obj j).frame
  map {i j} h := withSource ((Frame.map (c.map (homOfLE (Fin.le_last j))).operator.toOrderHom).map
    (c.map h).frame) (operator_apply c (leOfHom h) (Fin.le_last j) _)
  map_id i := by
    refine Frame.hom_ext ?_ fun t => ?_
    · change (c.map (𝟙 i)).frame.operator = 𝟙 _
      rw [c.map_id]
      rfl
    · change _ '' (c.map (𝟙 i)).frame.path _ = _
      rw [c.map_id]
      exact Set.image_singleton
  map_comp {i j k} f g := by
    refine Frame.hom_ext ?_ fun t => ?_
    · change (c.map (f ≫ g)).frame.operator = _
      rw [c.map_comp]
      rfl
    · change _ '' (c.map (f ≫ g)).frame.path _ = _
      rw [c.map_comp]
      refine (Set.image_union _ _ _).trans (congrArg (· ∪ _) ?_)
      refine (Set.image_image _ _ _).trans (Set.image_congr fun s _ => ?_)
      exact operator_apply c (leOfHom g) (Fin.le_last k) s

/-- Morphisms of frames with equal ends agree when the operators and the paths do. -/
theorem frame_heq {n : ℕ} {x y x' y' : Frame.{u} n} {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (ho : f.operator ≍ g.operator) (hp : f.path ≍ g.path) : f ≍ g := by
  subst hx hy
  exact heq_of_eq (Frame.Hom.ext' (eq_of_heq ho) (eq_of_heq hp))

/-- The frames of a restricted chain, moved to the last simplex of the chain. -/
theorem frames_whiskerLeft (c : ComposableArrows (FramedSimplex A) l.len) {m : SimplexCategory}
    (θ : m ⟶ l) :
    frames (c.whiskerLeft θ.toOrderHom.monotone.functor) ⋙
        Frame.map (c.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))).operator.toOrderHom =
      (frames c).whiskerLeft θ.toOrderHom.monotone.functor := by
  have h : ∀ j t, (c.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))).operator.toOrderHom
      ((c.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last j)))).operator.toOrderHom t) =
        (c.map (homOfLE (Fin.le_last (θ.toOrderHom j)))).operator.toOrderHom t := fun j t =>
    operator_apply c _ _ t
  have hobj : ∀ j, (Frame.map (c.map (homOfLE
      (Fin.le_last (θ.toOrderHom (Fin.last _))))).operator.toOrderHom).obj
        ((frames (c.whiskerLeft θ.toOrderHom.monotone.functor)).obj j) =
          (frames c).obj (θ.toOrderHom j) := fun j =>
    congrArg (Frame.mk (c.obj (θ.toOrderHom j)).frame.len) (h j _)
  refine CategoryTheory.Functor.hext hobj fun i j f =>
    frame_heq (hobj i) (hobj j) HEq.rfl (heq_of_eq (funext fun t => ?_))
  exact (Set.image_image _ _ _).trans (Set.image_congr fun s _ => h j s)

/-- Maps on the nerves of frames, natural in the simplex, give a map on the nerve of simplices with
frames. -/
def ofFamily (φ : ∀ n : SimplexCategory, A.obj (op n) → (nerve (Frame.{u} n.len) ⊗ K ⟶ V))
    (hφ : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (s : A.obj (op n)),
      nerveMap (Frame.map θ.toOrderHom) ▷ K ≫ φ n s = φ m (A.map θ.op s)) :
    nerve (FramedSimplex A) ⊗ K ⟶ V where
  app l := ↾fun q =>
    (φ _ ((q.1 : ComposableArrows (FramedSimplex A) l.unop.len).obj (Fin.last _)).simplex).app l
      (frames (l := l.unop) q.1, q.2)
  naturality l m θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨c, k⟩ => ?_
    change ComposableArrows (FramedSimplex A) l.unop.len at c
    let f := c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))
    change (φ _ (c.obj (θ.unop.toOrderHom (Fin.last _))).simplex).app m
      (frames (l := m.unop) (c.whiskerLeft θ.unop.toOrderHom.monotone.functor), K.map θ k) =
        V.map θ ((φ _ (c.obj (Fin.last _)).simplex).app l (frames (l := l.unop) c, k))
    refine Eq.trans ?_ (NatTrans.naturality_apply (φ _ (c.obj (Fin.last _)).simplex) θ _)
    refine (congrArg (fun ψ : nerve (Frame.{u} _) ⊗ K ⟶ V => ψ.app m (frames (l := m.unop)
      (c.whiskerLeft θ.unop.toOrderHom.monotone.functor), K.map θ k))
        ((congrArg (φ _) f.map_simplex.symm).trans (hφ f.operator _).symm)).trans ?_
    exact congrArg (fun z => (φ _ (c.obj (Fin.last _)).simplex).app m (z, K.map θ k))
      (frames_whiskerLeft (l := l.unop) c θ.unop)

/-- Maps on the nerves of frames, natural in the simplex, give a map on the nerve of simplices with
frames. -/
def ofFrames (φ : ∀ n : SimplexCategory, A.obj (op n) → (nerve (Frame.{u} n.len) ⟶ V))
    (hφ : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (s : A.obj (op n)),
      nerveMap (Frame.map θ.toOrderHom) ≫ φ n s = φ m (A.map θ.op s)) :
    nerve (FramedSimplex A) ⟶ V :=
  (ρ_ _).inv ≫ ofFamily (K := 𝟙_ SSet.{u}) (fun n s => (ρ_ _).hom ≫ φ n s) fun θ s => by
    rw [rightUnitor_naturality_assoc, hφ]

end FramedSimplex

end FurtherTheory
