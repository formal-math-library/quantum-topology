import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Models.FurtherTheory.CoherentPowers.LastVertex
import Canon.Models.FurtherTheory.CoherentPowers.Simplices

/-!
# Simplices with a vertex

A chain of simplices of a simplicial set `A`, each with one of its vertices, gives the simplex that
the vertices span in the last simplex of the chain. For a quasicategory `A` this is a localization
of the nerve of the category of simplices with a vertex, at the operators that keep the vertex: the
face up to the vertex compares it with the last vertex map.

## Main definitions and results

* `FurtherTheory.SimplexVertex`, with `FurtherTheory.SimplexVertex.toSimplicialSet`
* `FurtherTheory.SimplexVertex.isLocalizationAt_toSimplicialSet`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace FurtherTheory

open InfinityCat LocalizationExistence CobordismGeneral.Localisation

variable {A : SSet.{u}}

/-- A simplex of `A` with one of its vertices. -/
structure SimplexVertex (A : SSet.{u}) : Type u extends SimplexOf A where
  /-- The vertex. -/
  vertex : Fin (len.len + 1)

namespace SimplexVertex

/-- An operator that carries the simplex to the simplex and the vertex to one before the vertex. -/
structure Hom (x y : SimplexVertex A) : Type u
    extends SimplexOf.Hom x.toSimplexOf y.toSimplexOf where
  map_vertex_le : operator.toOrderHom x.vertex ≤ y.vertex

/-- Morphisms are given by their operators. -/
@[ext]
theorem Hom.ext' {x y : SimplexVertex A} {f g : Hom x y} (h : f.operator = g.operator) :
    f = g := by
  obtain ⟨⟨f, _⟩, _⟩ := f
  obtain ⟨⟨g, _⟩, _⟩ := g
  obtain rfl : f = g := h
  rfl

instance category : SmallCategory (SimplexVertex A) where
  Hom := Hom
  id x := ⟨𝟙 x.toSimplexOf, le_rfl⟩
  comp f g := ⟨f.toHom.comp g.toHom,
    (g.operator.toOrderHom.monotone f.map_vertex_le).trans g.map_vertex_le⟩
  id_comp _ := Hom.ext' (Category.id_comp _)
  comp_id _ := Hom.ext' (Category.comp_id _)
  assoc _ _ _ := Hom.ext' (Category.assoc _ _ _)

/-- Morphisms are given by their operators. -/
theorem hom_ext {x y : SimplexVertex A} {f g : x ⟶ y} (h : f.operator = g.operator) : f = g :=
  Hom.ext' h

/-- The operators that carry the vertex to the vertex. -/
def fixesVertex (A : SSet.{u}) : MorphismProperty (SimplexVertex A) :=
  fun x y f => f.operator.toOrderHom x.vertex = y.vertex

/-- The vertices of a chain, as vertices of its last simplex. -/
def vertexMap {l : SimplexCategory} (c : ComposableArrows (SimplexVertex A) l.len) :
    l ⟶ (c.obj (Fin.last _)).len :=
  SimplexCategory.Hom.mk
    { toFun := fun i => (c.map (homOfLE (Fin.le_last i))).operator.toOrderHom (c.obj i).vertex
      monotone' := fun i j hij => by
        dsimp only
        rw [show homOfLE (Fin.le_last i) = homOfLE hij ≫ homOfLE (Fin.le_last j) from rfl,
          c.map_comp]
        exact (c.map (homOfLE (Fin.le_last j))).operator.toOrderHom.monotone
          (c.map (homOfLE hij)).map_vertex_le }

/-- The map that sends a chain of simplices with vertices to the simplex spanned by these. -/
def toSimplicialSet (A : SSet.{u}) : nerve (SimplexVertex A) ⟶ A where
  app l := ↾fun c => A.map (vertexMap (l := l.unop) c).op (c.obj (Fin.last _)).simplex
  naturality l l' h := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change A.map (vertexMap (l := l'.unop) (c.whiskerLeft h.unop.toOrderHom.monotone.functor)).op
        (c.obj (h.unop.toOrderHom (Fin.last _))).simplex =
      A.map h (A.map (vertexMap (l := l.unop) c).op (c.obj (Fin.last _)).simplex)
    rw [← (c.map (homOfLE (Fin.le_last (h.unop.toOrderHom (Fin.last _))))).map_simplex]
    refine (A.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (A.map_comp_apply _ _ _))
    refine congrArg (fun f => A.map f (c.obj (Fin.last _)).simplex)
      (congrArg Quiver.Hom.op (?_ : _ ≫ _ = h.unop ≫ vertexMap c))
    ext i : 3
    change (c.map (homOfLE _)).operator.toOrderHom ((c.map _).operator.toOrderHom _) =
      (c.map (homOfLE _)).operator.toOrderHom _
    rw [show homOfLE (Fin.le_last (h.unop.toOrderHom i)) =
      homOfLE (h.unop.toOrderHom.monotone (Fin.le_last i)) ≫
        homOfLE (Fin.le_last (h.unop.toOrderHom (Fin.last _))) from rfl, c.map_comp]
    rfl

/-- The inclusion of the initial segment up to a vertex. -/
def segment (n : SimplexCategory) (i : Fin (n.len + 1)) : ⦋i.val⦌ ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun := fun t => ⟨t.val, t.isLt.trans_le (Nat.succ_le_of_lt i.isLt)⟩
      monotone' := fun _ _ h => h }

/-- An operator between initial segments. -/
def restrictSegment {m n : SimplexCategory} (θ : m ⟶ n) {i : Fin (m.len + 1)}
    {j : Fin (n.len + 1)} (h : θ.toOrderHom i ≤ j) : ⦋i.val⦌ ⟶ ⦋j.val⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => ⟨(θ.toOrderHom ((segment m i).toOrderHom t)).val,
        Nat.lt_succ_of_le (Fin.le_def.1
          ((θ.toOrderHom.monotone (Fin.le_def.2 (Nat.lt_succ_iff.1 t.isLt))).trans h))⟩
      monotone' := fun _ _ h => θ.toOrderHom.monotone h }

/-- The restricted operator commutes with the inclusions. -/
theorem restrictSegment_segment {m n : SimplexCategory} (θ : m ⟶ n) {i : Fin (m.len + 1)}
    {j : Fin (n.len + 1)} (h : θ.toOrderHom i ≤ j) :
    restrictSegment θ h ≫ segment n j = segment m i ≫ θ :=
  rfl

/-- Pulling back to the initial segments commutes with the operators. -/
theorem map_segment {x y : SimplexVertex A} (f : x ⟶ y) :
    A.map (restrictSegment f.operator f.map_vertex_le).op
        (A.map (segment _ y.vertex).op y.simplex) = A.map (segment _ x.vertex).op x.simplex := by
  rw [← f.map_simplex]
  exact (A.map_comp_apply _ _ _).symm.trans (A.map_comp_apply f.operator.op _ _)

/-- A simplex with a vertex goes to the face up to the vertex. -/
def toLast (A : SSet.{u}) : SimplexVertex A ⥤ ReversedSimplices A where
  obj x := ULiftHom.objUp
    (op ⟨op ⦋x.vertex.val⦌, opObjEquiv.symm (A.map (segment _ x.vertex).op x.simplex)⟩)
  map {x y} f := ULift.up (Quiver.Hom.op ⟨(SimplexCategory.rev.map
      (restrictSegment f.operator f.map_vertex_le)).op, by
    rw [op_map]
    refine congrArg opObjEquiv.symm (Eq.trans ?_ (map_segment f))
    change A.map (SimplexCategory.rev.map (SimplexCategory.rev.map _)).op (A.map _ _) = _
    rw [SimplexCategory.rev_map_rev_map]⟩)
  map_id x := ULift.ext _ _ (Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj
    (SimplexCategory.rev.map_id _))))
  map_comp f g := ULift.ext _ _ (Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj
    (SimplexCategory.rev.map_comp (restrictSegment f.operator f.map_vertex_le)
      (restrictSegment g.operator g.map_vertex_le)))))

/-- A simplex goes to its last vertex. -/
def fromLast (A : SSet.{u}) : ReversedSimplices A ⥤ SimplexVertex A where
  obj d := ⟨⟨(ULiftHom.objDown d).unop.1.unop, opObjEquiv (ULiftHom.objDown d).unop.2⟩,
    Fin.last _⟩
  map f := ⟨⟨SimplexCategory.rev.map f.down.unop.1.unop, congrArg opObjEquiv f.down.unop.2⟩,
    Fin.le_last _⟩
  map_id _ := hom_ext (SimplexCategory.rev.map_id _)
  map_comp _ _ := hom_ext (SimplexCategory.rev.map_comp _ _)

/-- The face up to the vertex, with its last vertex, maps to the simplex with the vertex. -/
def fromFace (A : SSet.{u}) : toLast A ⋙ fromLast A ⟶ 𝟭 _ where
  app x := ⟨⟨segment _ x.vertex, rfl⟩, le_rfl⟩
  naturality x y f := hom_ext (by
    change SimplexCategory.rev.map (SimplexCategory.rev.map _) ≫ _ = _
    rw [SimplexCategory.rev_map_rev_map]
    exact restrictSegment_segment _ _)

/-- The face up to the last vertex maps to the simplex. -/
def fromLastFace (A : SSet.{u}) : fromLast A ⋙ toLast A ⟶ 𝟭 _ where
  app d := ULift.up (Quiver.Hom.op ⟨(SimplexCategory.rev.map
      (segment (ULiftHom.objDown d).unop.1.unop (Fin.last _))).op,
    congrArg (fun φ => opObjEquiv.symm (A.map (Quiver.Hom.op φ)
        (opObjEquiv (ULiftHom.objDown d).unop.2)))
      (SimplexCategory.rev_map_rev_map (segment (ULiftHom.objDown d).unop.1.unop (Fin.last _)))⟩)
  naturality x y f := by
    have h := congrArg SimplexCategory.rev.map (restrictSegment_segment
      (SimplexCategory.rev.map f.down.unop.1.unop)
      (i := Fin.last (ULiftHom.objDown x).unop.1.unop.len)
      (Fin.le_last (n := (ULiftHom.objDown y).unop.1.unop.len) _))
    rw [Functor.map_comp, Functor.map_comp, SimplexCategory.rev_map_rev_map] at h
    exact ULift.ext _ _ (Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj h)))

/-- The map to the simplex keeps the vertex. -/
theorem fixesVertex_fromFace (x : SimplexVertex A) : fixesVertex A ((fromFace A).app x) :=
  Fin.ext rfl

/-- The map to the simplex keeps the last vertex. -/
theorem fixesLast_fromLastFace (d : ReversedSimplices A) :
    fixesLast A ((fromLastFace A).app d) := by
  refine Fin.ext ?_
  change (Fin.rev (⟨(Fin.rev (0 : Fin ((ULiftHom.objDown d).unop.1.unop.len + 1))).val, _⟩ :
    Fin ((ULiftHom.objDown d).unop.1.unop.len + 1))).val = 0
  simp

/-- The spanned simplex is the one spanned by the last vertices of the faces. -/
theorem nerveMap_toLast_lastVertex :
    nerveMap (toLast A) ≫ lastVertex A = toSimplicialSet A := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows _ _) => ?_
  let c' : ComposableArrows A.op.Elements l.unop.len :=
    reversedChain (𝟭 (A.op.Elements)ᵒᵖ) (c ⋙ toLast A ⋙ ULiftHom.down)
  change A.map (SimplexCategory.rev.map
      (CobordismGeneral.FirstVertex.vertexMap (l := l.unop) c')).op
    (A.map (segment _ (c.obj (Fin.last _)).vertex).op (c.obj (Fin.last _)).simplex) =
      A.map (vertexMap (l := l.unop) c).op (c.obj (Fin.last _)).simplex
  refine (A.map_comp_apply _ _ _).symm.trans ?_
  refine congrArg (fun f : l.unop ⟶ (c.obj (Fin.last _)).len =>
    A.map f.op (c.obj (Fin.last _)).simplex) ?_
  ext i : 3
  have key : ∀ i', i' = i → (c.map (homOfLE (Fin.le_last i'))).operator.toOrderHom
      (c.obj i').vertex = (vertexMap (l := l.unop) c).toOrderHom i := by
    rintro _ rfl
    rfl
  refine Eq.trans (Fin.ext ?_) (key i.rev.rev (Fin.rev_rev i))
  let r := restrictSegment (c.map (homOfLE (Fin.le_last i.rev.rev))).operator
    (c.map (homOfLE (Fin.le_last i.rev.rev))).map_vertex_le
  refine (congrArg Fin.val (Fin.rev_rev (r.toOrderHom (Fin.rev 0)))).trans ?_
  refine congrArg (fun t => ((c.map (homOfLE (Fin.le_last i.rev.rev))).operator.toOrderHom t).val)
    (Fin.ext ?_)
  change (Fin.rev (0 : Fin ((c.obj i.rev.rev).vertex.val + 1))).val = _
  simp

/-- The map that sends a chain of simplices with vertices to the simplex spanned by these is a
localization at the operators that keep the vertex. -/
theorem isLocalizationAt_toSimplicialSet [Quasicategory A] :
    IsLocalizationAt (nerveEdges (fixesVertex A)) (toSimplicialSet A) := by
  rw [← nerveMap_toLast_lastVertex]
  refine isLocalizationAt_nerveMap_comp_of_natEquiv (isLocalizationAt_lastVertex A) (toLast A)
    (fromLast A) (fun x y f hf => ?_) (fun x y f hf => ?_) (fun L _ i hi => ?_) ?_
  · let r := restrictSegment f.operator f.map_vertex_le
    have h : (r.toOrderHom (Fin.rev 0)).val = y.vertex.val := by
      refine Eq.trans ?_ (congrArg Fin.val hf)
      refine congrArg (fun t => (f.operator.toOrderHom t).val) (Fin.ext ?_)
      change (Fin.rev (0 : Fin (x.vertex.val + 1))).val = _
      simp
    refine Fin.ext ?_
    change (Fin.rev (r.toOrderHom (Fin.rev 0))).val = 0
    rw [Fin.val_rev, h]
    exact Nat.sub_self _
  · change Fin.rev (f.down.unop.1.unop.toOrderHom (Fin.rev (Fin.last _))) = Fin.last _
    rw [Fin.rev_last]
    exact (congrArg Fin.rev hf).trans (Fin.rev_zero _)
  · have h := natEquiv_symm
      (natEquiv_nerveMap_comp_of_app (loc := i) hi (fromFace A) fixesVertex_fromFace)
    exact h
  · have h := natEquiv_symm (natEquiv_nerveMap_comp_of_app (loc := lastVertex A)
      (isLocalizationAt_lastVertex A).1 (fromLastFace A) fixesLast_fromLastFace)
    exact h

end SimplexVertex

end FurtherTheory
