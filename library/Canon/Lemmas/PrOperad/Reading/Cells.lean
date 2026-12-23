/-
The edges and triangles of data on a part of an operadic nerve cut out by its families.
-/
import Canon.Lemmas.InfinityCat.PathComposition
import Canon.Lemmas.PrOperad.CellMap.Cells
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Reading data on a part of an operadic nerve

A part of an operadic nerve is given by a topological category over the families, here the
families with a property or the morphisms of a class: it contains the vertices, edges and
triangles that come from the category and the 3-simplices whose faces it contains.  Data on it
are read at objects, morphisms and paths of this category.

* `NervePart`, `fullPart`, `familyPart`: the parts; the part spanned by families with a property.
* `readObj`, `readHom`, `readCell`: the readings.
* `readHom_id`, `readCell_id_left`, `readCell_id_right`: the readings of degenerate simplices.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

set_option linter.checkUnivs false in
/-- A part of an operadic nerve given by a topological category over the families and a property
of its objects. -/
structure NervePart (U : C ⥤ Type (w + 1))
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (C' : Type (w + 2)) [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] where
  /-- The family of an object and the morphism of families of a morphism. -/
  toFam : C' ⥤ OperadicNerve.Fam U hC
  continuous_map : ∀ X Y : C', Continuous fun f : X ⟶ Y => toFam.map f
  continuous_comp : ContinuousComp C'
  /-- The objects with values. -/
  mem : C' → Prop
  /-- The simplices of the part. -/
  sub : (OperadicNerve U hC).Subcomplex
  vertex_mem : ∀ {X : C'}, mem X → OperadicNerve.vertex (toFam.obj X) ∈ sub.obj (op ⦋0⦌)
  edge_mem : ∀ {X Y : C'}, mem X → mem Y →
    ∀ f : X ⟶ Y, OperadicNerve.edge (toFam.map f) ∈ sub.obj (op ⦋1⦌)
  triangle_mem : ∀ {X Y Z : C'}, mem X → mem Y → mem Z → ∀ (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (γ : Path (toFam.map h) (toFam.map f ≫ toFam.map g)),
      OperadicNerve.triangle (toFam.map f) (toFam.map g) γ ∈ sub.obj (op ⦋2⦌)
  tetrahedron_mem : ∀ s : (OperadicNerve U hC) _⦋3⦌,
    (∀ l : Fin 4, (OperadicNerve U hC).δ l s ∈ sub.obj (op ⦋2⦌)) → s ∈ sub.obj (op ⦋3⦌)

theorem exists_face_vertex (a : Fin 4) : ∃ (l : Fin 4) (b : Fin 3), l.succAbove b = a := by
  revert a
  decide

/-- The part of an operadic nerve spanned by the families with a property. -/
abbrev fullPart (Q : OperadicNerve.Fam U hC → Prop) :
    NervePart U hC (OperadicNerve.Fam U hC) where
  toFam := 𝟭 _
  continuous_map _ _ := continuous_id
  continuous_comp := OperadicNerve.Fam.continuous_comp_hom
  mem := Q
  sub := fullSubcomplex (OperadicNerve U hC) {S | Q (OperadicNerve.family S)}
  vertex_mem {X} hX v := by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id]
    exact hX
  edge_mem {X Y} hX hY f v := by
    rcases OperadicNerve.family_map_edge f v with h | h
    · exact Eq.mpr (congrArg Q h) hX
    · exact Eq.mpr (congrArg Q h) hY
  triangle_mem {X Y Z} hX hY hZ f g h γ v := by
    rcases OperadicNerve.family_map_triangle f g γ v with e | e | e
    · exact Eq.mpr (congrArg Q e) hX
    · exact Eq.mpr (congrArg Q e) hY
    · exact Eq.mpr (congrArg Q e) hZ
  tetrahedron_mem s hs v := by
    obtain ⟨l, b, hb⟩ := exists_face_vertex (v.toOrderHom 0)
    have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ b ≫ SimplexCategory.δ l = v := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      exact hb
    have h := hs l (SimplexCategory.const ⦋0⦌ ⦋2⦌ b)
    change Q _ at h
    rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp, e] at h
    exact h

/-- The subcomplex spanned by the families with a property. -/
abbrev familyPart (Q : OperadicNerve.Fam U hC → Prop) : (OperadicNerve U hC).Subcomplex :=
  (fullPart Q).sub

variable {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'}

/-- The vertex of an object of the part. -/
def partVertex (X : {X : C' // P.mem X}) : (P.sub : SSet) _⦋0⦌ :=
  ⟨OperadicNerve.vertex (P.toFam.obj X.1), P.vertex_mem X.2⟩

/-- The edge of a morphism of the part. -/
def partEdge {X Y : {X : C' // P.mem X}} (f : X.1 ⟶ Y.1) :
    SSet.Edge (partVertex X) (partVertex Y) :=
  SSet.Edge.mk ⟨OperadicNerve.edge (P.toFam.map f), P.edge_mem X.2 Y.2 f⟩
    (Subtype.ext (OperadicNerve.δ_one_edge _)) (Subtype.ext (OperadicNerve.δ_zero_edge _))

/-- The path of morphisms of families of a path to a composite. -/
def NervePart.mapPath (P : NervePart U hC C') {X Y Z : C'} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : Path (P.toFam.map h) (P.toFam.map f ≫ P.toFam.map g) :=
  (γ.map (P.continuous_map X Z)).cast rfl (P.toFam.map_comp f g).symm

theorem NervePart.mapPath_of_forall_eq {X Y Z : C'} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    {γ : Path h (f ≫ g)} (hγ : ∀ t, γ t = f ≫ g) (t : unitInterval) :
    P.mapPath γ t = P.toFam.map f ≫ P.toFam.map g :=
  (congrArg P.toFam.map (hγ t)).trans (P.toFam.map_comp f g)

/-- The triangle of two morphisms of the part and a path to their composite. -/
def partTriangle {X Y Z : {X : C' // P.mem X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g)) :
    SSet.Edge.CompStruct (partEdge f) (partEdge g) (partEdge h) :=
  SSet.Edge.CompStruct.mk
    ⟨OperadicNerve.triangle (P.toFam.map f) (P.toFam.map g) (P.mapPath γ),
      P.triangle_mem X.2 Y.2 Z.2 f g h _⟩
    (Subtype.ext (OperadicNerve.δ_two_triangle _ _ _))
    (Subtype.ext (OperadicNerve.δ_zero_triangle _ _ _))
    (Subtype.ext (OperadicNerve.δ_one_triangle _ _ _))

/-- A constant path gives the constant edge. -/
theorem pathEdge_eq_constSimplex {X Y : OperadicNerve.Fam U hC} {h m : X ⟶ Y} (γ : Path h m)
    (hγ : ∀ t, γ t = m) :
    OperadicNerve.Fam.pathEdge γ = CoherentNerve.constSimplex m (op ⦋1⦌) :=
  OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun t =>
    (hγ _).trans (OperadicNerve.Fam.simplexMap_constSimplex m _ t).symm)

/-- The triangle of a constant path is the simplex of the two morphisms. -/
theorem triangle_eq_ofNerve {X Y Z : OperadicNerve.Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z)
    {h : X ⟶ Z} (γ : Path h (f ≫ g)) (hγ : ∀ t, γ t = f ≫ g) :
    OperadicNerve.triangle f g γ =
      (CoherentNerve.ofNerve (OperadicNerve.Fam U hC)).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) :=
  CoherentNerve.triangle_constSimplex f g (pathEdge_eq_constSimplex γ hγ) _

theorem triangle_id_left {X Y : OperadicNerve.Fam U hC} {f : X ⟶ X} (hf : f = 𝟙 X) (g : X ⟶ Y)
    {h : X ⟶ Y} (γ : Path h (f ≫ g)) (hγ : ∀ t, γ t = f ≫ g) :
    OperadicNerve.triangle f g γ = (OperadicNerve U hC).σ 0 (OperadicNerve.edge g) := by
  subst hf
  have key : (show ComposableArrows (OperadicNerve.Fam U hC) 2 from
      (nerve (OperadicNerve.Fam U hC)).σ (0 : Fin 2) (ComposableArrows.mk₁ g)) =
        ComposableArrows.mk₂ (𝟙 X) g :=
    ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ((triangle_eq_ofNerve (𝟙 X) g γ hγ).trans (congrArg _ key.symm)).trans ?_
  exact SSet.σ_naturality_apply (CoherentNerve.ofNerve (OperadicNerve.Fam U hC)) (0 : Fin 2)
    (ComposableArrows.mk₁ g)

theorem triangle_id_right {X Y : OperadicNerve.Fam U hC} (f : X ⟶ Y) {g : Y ⟶ Y} (hg : g = 𝟙 Y)
    {h : X ⟶ Y} (γ : Path h (f ≫ g)) (hγ : ∀ t, γ t = f ≫ g) :
    OperadicNerve.triangle f g γ = (OperadicNerve U hC).σ 1 (OperadicNerve.edge f) := by
  subst hg
  have key : (show ComposableArrows (OperadicNerve.Fam U hC) 2 from
      (nerve (OperadicNerve.Fam U hC)).σ (1 : Fin 2) (ComposableArrows.mk₁ f)) =
        ComposableArrows.mk₂ f (𝟙 Y) :=
    ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ((triangle_eq_ofNerve f (𝟙 Y) γ hγ).trans (congrArg _ key.symm)).trans ?_
  exact SSet.σ_naturality_apply (CoherentNerve.ofNerve (OperadicNerve.Fam U hC)) (1 : Fin 2)
    (ComposableArrows.mk₁ f)

theorem edge_id (X : OperadicNerve.Fam U hC) :
    OperadicNerve.edge (𝟙 X) = (OperadicNerve U hC).σ 0 (OperadicNerve.vertex X) := by
  have key : (show ComposableArrows (OperadicNerve.Fam U hC) 1 from
      (nerve (OperadicNerve.Fam U hC)).σ (0 : Fin 1) (nerveEquiv.symm X)) =
        ComposableArrows.mk₁ (𝟙 X) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg _ key.symm).trans ?_
  exact SSet.σ_naturality_apply (CoherentNerve.ofNerve (OperadicNerve.Fam U hC)) (0 : Fin 1)
    (nerveEquiv.symm X)

variable {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))
  {X Y Z : {X : C' // P.mem X}}

/-- The categories of an object. -/
abbrev readObj (X : {X : C' // P.mem X}) : PrOp.Fam.{w} k :=
  D.obj (partVertex X)

/-- The morphism of families of categories of a morphism. -/
def readHom (f : X.1 ⟶ Y.1) : readObj D X ⟶ readObj D Y :=
  D.map (partEdge f)

/-- The isomorphism of two morphisms and a path to their composite. -/
def readCell (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g)) :
    readHom D h ⟶ readHom D f ≫ readHom D g :=
  D.cell (partTriangle f g γ)

theorem readHom_id : readHom D (𝟙 X.1) = 𝟙 (readObj D X) :=
  D.map_eq_id _ (Subtype.ext
    ((congrArg OperadicNerve.edge (P.toFam.map_id X.1)).trans (edge_id (P.toFam.obj X.1))))

theorem readCell_id_left (g : X.1 ⟶ Y.1) {h : X.1 ⟶ Y.1} (γ : Path h (𝟙 X.1 ≫ g))
    (hγ : ∀ t, γ t = 𝟙 X.1 ≫ g) (e : readHom D h = readHom D (𝟙 X.1) ≫ readHom D g) :
    readCell D (𝟙 X.1) g γ = eqToHom e :=
  D.cell_eq_eqToHom_of_simplex (partTriangle (𝟙 X.1) g γ) (SSet.Edge.CompStruct.idComp (partEdge g))
    (Subtype.ext (triangle_id_left (P.toFam.map_id X.1) _ _ (P.mapPath_of_forall_eq hγ)))
    ((Tri.isUnit_mk_iff _).2 (D.cell_idComp _)) e

theorem readCell_id_right (f : X.1 ⟶ Y.1) {h : X.1 ⟶ Y.1} (γ : Path h (f ≫ 𝟙 Y.1))
    (hγ : ∀ t, γ t = f ≫ 𝟙 Y.1) (e : readHom D h = readHom D f ≫ readHom D (𝟙 Y.1)) :
    readCell D f (𝟙 Y.1) γ = eqToHom e :=
  D.cell_eq_eqToHom_of_simplex (partTriangle f (𝟙 Y.1) γ) (SSet.Edge.CompStruct.compId (partEdge f))
    (Subtype.ext (triangle_id_right _ (P.toFam.map_id Y.1) _ (P.mapPath_of_forall_eq hγ)))
    ((Tri.isUnit_mk_iff _).2 (D.cell_compId _)) e

end FactorizationHomology.Bridge

end
