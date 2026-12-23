import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeCone
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Iterated cones and cubes

A list of maps between endofunctors of an additive category gives iterated cones. They are the
complex of the cube whose vertices apply one side of each of the maps, one after the other.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.Edge.vertex`: the cube of a list of letters.
* `StatementNotions.WebsterWilliamson.Edge.iteratedCone`: the iterated cones.
* `StatementNotions.WebsterWilliamson.Edge.nonempty_iteratedCone_iso`: both agree.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {D : Type u} [Category.{v} D] {m : ℕ}

variable (D) in
/-- A letter: a map between two endofunctors, the two sides of its edge in a cube, and a shift of
the positions. -/
structure Letter where
  /-- The side without the letter. -/
  source : D ⥤ D
  /-- The side with the letter. -/
  target : D ⥤ D
  /-- The edge. -/
  edge : source ⟶ target
  /-- The shift of the positions. -/
  shift : ℤ

/-- The sides of a letter as a functor. -/
def Letter.side (l : Letter D) : Bool ⥤ D ⥤ D where
  obj b := bif b then l.target else l.source
  map {b b'} h := match b, b', h with
    | false, false, _ => 𝟙 _
    | false, true, _ => l.edge
    | true, true, _ => 𝟙 _
    | true, false, h => absurd (leOfHom h) (by decide)
  map_id b := by cases b <;> rfl
  map_comp {b b' b''} h h' := by
    cases b <;> cases b' <;> cases b'' <;>
      first
      | exact absurd (leOfHom h) (by decide)
      | exact absurd (leOfHom h') (by decide)
      | simp

/-- The elements of a set of letters after the first letter. -/
def tail : Finset (Fin (m + 1)) ⥤ Finset (Fin m) :=
  Monotone.functor (f := fun T ↦ T.preimage Fin.succ (Fin.succ_injective m).injOn)
    fun _ _ h ↦ Finset.monotone_preimage (Fin.succ_injective m) h

/-- Whether the first letter belongs to a set. -/
def head : Finset (Fin (m + 1)) ⥤ Bool :=
  Monotone.functor (f := fun T ↦ decide (0 ∈ T)) fun T T' h ↦ by
    by_cases h0 : 0 ∈ T
    · simp [h0, h h0]
    · simp [h0]

/-- The sides of a letter before the vertices of a cube. -/
def Letter.before (l : Letter D) (W : Finset (Fin m) ⥤ D ⥤ D) :
    Bool × Finset (Fin m) ⥤ D ⥤ D where
  obj p := l.side.obj p.1 ⋙ W.obj p.2
  map h := l.side.map h.1 ◫ W.map h.2
  map_id p := by simp
  map_comp h h' := by ext; simp

/-- The cube of a list of letters: the vertex `T` applies the sides of the letters, one after the
other. -/
def vertex : ∀ L : List (Letter D), Finset (Fin L.length) ⥤ D ⥤ D
  | [] => (Functor.const _).obj (𝟭 D)
  | l :: L => head.prod' tail ⋙ l.before (vertex L)

/-- The vertices of a cube with a given first letter. -/
def face (b : Bool) : Finset (Fin m) ⥤ Bool × Finset (Fin m) :=
  ((Functor.const _).obj b).prod' (𝟭 _)

theorem head_lower (T : Finset (Fin m)) : head.obj (lower.obj T) = false :=
  decide_eq_false (zero_notMem_lower T)

theorem head_upper (T : Finset (Fin m)) : head.obj (upper.obj T) = true :=
  decide_eq_true (Finset.mem_insert_self _ _)

theorem tail_lower (T : Finset (Fin m)) : tail.obj (lower.obj T) = T := by
  ext a
  simp [tail, Monotone.functor, succ_mem_lower]

theorem tail_upper (T : Finset (Fin m)) : tail.obj (upper.obj T) = T := by
  ext a
  simp [tail, Monotone.functor, succ_mem_upper]

/-- The face without the first letter. -/
def lowerIso : face (m := m) false ≅ lower ⋙ head.prod' tail :=
  NatIso.ofComponents (fun T ↦ eqToIso (Prod.ext (head_lower T).symm (tail_lower T).symm))
    fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The face with the first letter. -/
def upperIso : face (m := m) true ≅ upper ⋙ head.prod' tail :=
  NatIso.ofComponents (fun T ↦ eqToIso (Prod.ext (head_upper T).symm (tail_upper T).symm))
    fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The edges of the first letter. -/
def faceEdge : face (m := m) false ⟶ face true where
  app T := ⟨homOfLE (Bool.false_le true), 𝟙 T⟩
  naturality _ _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem faceEdge_comp :
    faceEdge (m := m) ≫ upperIso.hom = lowerIso.hom ≫ Functor.whiskerRight lowerToUpper _ :=
  NatTrans.ext (funext fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

variable (l : Letter D) (W : Finset (Fin m) ⥤ D ⥤ D)

/-- The face without the first letter starts with the source of the letter. -/
def sourceIso : l.source ⋙ W.flip ≅ (face false ⋙ l.before W).flip :=
  NatIso.ofComponents (fun E ↦ NatIso.ofComponents (fun T ↦ Iso.refl _) fun {T T'} f ↦ by
    simp [face, Letter.before, Letter.side]) fun {E E'} f ↦ by
    ext T
    simp [face, Letter.before, Letter.side]

/-- The face with the first letter starts with the target of the letter. -/
def targetIso : l.target ⋙ W.flip ≅ (face true ⋙ l.before W).flip :=
  NatIso.ofComponents (fun E ↦ NatIso.ofComponents (fun T ↦ Iso.refl _) fun {T T'} f ↦ by
    simp [face, Letter.before, Letter.side]) fun {E E'} f ↦ by
    ext T
    simp [face, Letter.before, Letter.side]

theorem before_map_faceEdge (T : Finset (Fin m)) (E : D) :
    ((l.before W).map (faceEdge.app T)).app E = (W.obj T).map (l.edge.app E) := by
  simp [faceEdge, face, Letter.before, Letter.side]

/-- The vertices of the cube without the first letter. -/
def lowerFaceIso : l.source ⋙ W.flip ≅
    (head.prod' tail ⋙ l.before W).flip ⋙ (Functor.whiskeringLeft _ _ D).obj lower :=
  sourceIso l W ≪≫ (flipFunctor _ _ _).mapIso (Functor.isoWhiskerRight lowerIso (l.before W))

/-- The vertices of the cube with the first letter. -/
def upperFaceIso : l.target ⋙ W.flip ≅
    (head.prod' tail ⋙ l.before W).flip ⋙ (Functor.whiskeringLeft _ _ D).obj upper :=
  targetIso l W ≪≫ (flipFunctor _ _ _).mapIso (Functor.isoWhiskerRight upperIso (l.before W))

theorem edge_upperFaceIso (E : D) :
    W.flip.map (l.edge.app E) ≫ (upperFaceIso l W).hom.app E = (lowerFaceIso l W).hom.app E ≫
      ((Functor.whiskeringLeft _ _ D).map lowerToUpper).app
        ((head.prod' tail ⋙ l.before W).flip.obj E) := by
  ext T
  have h := congrArg (fun f ↦ ((l.before W).map (f.app T)).app E) (faceEdge_comp (m := m))
  simp only [NatTrans.comp_app, Functor.map_comp, before_map_faceEdge] at h
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (h.trans
    (congrArg (· ≫ _) (Category.id_comp _).symm))

section Single

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- A cube of dimension zero has one vertex. -/
@[reducible]
def uniqueLayer : Unique (Layer 0 0) where
  default := ⟨∅, rfl⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

attribute [local instance] uniqueLayer

theorem isEmpty_layer {c : ℤ} (hc : c ≠ 0) : IsEmpty (Layer 0 c) :=
  ⟨fun T ↦ hc (T.2.symm.trans (by simp [Finset.eq_empty_of_isEmpty]))⟩

theorem isIso_ι_default (E : D) : IsIso (biproduct.ι (fun _ : Layer 0 0 ↦ E) default) :=
  ⟨biproduct.π (fun _ : Layer 0 0 ↦ E) default, biproduct.ι_π_self _ _,
    biproduct.hom_ext' _ _ fun T ↦ by
      obtain rfl := Unique.eq_default T
      rw [← Category.assoc, biproduct.ι_π_self, Category.id_comp, Category.comp_id]⟩

variable [HasZeroObject D]

/-- A functor to complexes with one term. -/
def singleIso {F : D ⥤ CochainComplex D ℤ} (i : ∀ E, E ⟶ (F.obj E).X 0) (hi : ∀ E, IsIso (i E))
    (n : ∀ {E E' : D} (f : E ⟶ E'), f ≫ i E' = i E ≫ (F.map f).f 0)
    (h : ∀ E c, c ≠ 0 → IsZero ((F.obj E).X c)) :
    HomologicalComplex.single D (ComplexShape.up ℤ) 0 ≅ F :=
  let g (E : D) : (HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj E ⟶ F.obj E :=
    HomologicalComplex.mkHomFromSingle (i E) fun c hc ↦
      (h E c (by rintro rfl; simp at hc)).eq_of_tgt _ _
  have hg (E : D) : IsIso (g E) := by
    have (c : ℤ) : IsIso ((g E).f c) := by
      by_cases hc : c = 0
      · subst hc
        rw [HomologicalComplex.mkHomFromSingle_f]
        infer_instance
      · exact ⟨0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hc).eq_of_src _ _,
          (h E c hc).eq_of_src _ _⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  NatIso.ofComponents (fun E ↦ @asIso _ _ _ _ (g E) (hg E)) fun {E E'} f ↦
    HomologicalComplex.from_single_hom_ext (by
      simp only [asIso_hom, g, HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
        HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      rw [n])

/-- The complex of a cube with one vertex. -/
def singleCubeIso [HasFiniteBiproducts D] : HomologicalComplex.single D (ComplexShape.up ℤ) 0 ≅
    (vertex (D := D) []).flip ⋙ cubeComplex :=
  singleIso (fun E ↦ biproduct.ι (fun _ : Layer 0 0 ↦ E) default) isIso_ι_default
    (fun {E E'} f ↦ (biproduct.ι_map (fun _ : Layer 0 0 ↦ f) default).symm)
    fun E c hc ↦ by
      have := isEmpty_layer hc
      exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun T ↦ isEmptyElim T)

end Single

variable [Preadditive D] [HasBinaryBiproducts D]

open _root_.WebsterWilliamson (coneFunctor coneFunctorIso coneShiftIso)

/-- The iterated cones of a list of letters. -/
def iteratedCone [HasZeroObject D] : List (Letter D) → D ⥤ CochainComplex D ℤ
  | [] => HomologicalComplex.single _ _ 0
  | l :: L => coneFunctor (Functor.whiskerRight l.edge (iteratedCone L)) ⋙ shiftFunctor _ l.shift

variable [HasFiniteBiproducts D]

/-- The cone of a letter on the complexes of a cube is the complex of the cube with this letter. -/
def coneCubeIso : coneFunctor (Functor.whiskerRight l.edge (W.flip ⋙ cubeComplex)) ≅
    (head.prod' tail ⋙ l.before W).flip ⋙ cubeComplex ⋙ shiftFunctor _ (1 : ℤ) :=
  coneFunctorIso (φ' := Functor.whiskerLeft (head.prod' tail ⋙ l.before W).flip
      (Functor.whiskerRight ((Functor.whiskeringLeft _ _ D).map lowerToUpper) cubeComplex))
    (Functor.isoWhiskerRight (lowerFaceIso l W) cubeComplex)
    (Functor.isoWhiskerRight (upperFaceIso l W) cubeComplex) (fun E ↦
      (cubeComplex.map_comp _ _).symm.trans ((congrArg cubeComplex.map
        (edge_upperFaceIso l W E)).trans (cubeComplex.map_comp _ _))) ≪≫
  Functor.isoWhiskerLeft _ (cubeComplexIso D m)

/-- The iterated cones of a list of letters are the complex of its cube. -/
theorem nonempty_iteratedCone_iso [HasZeroObject D] (L : List (Letter D)) :
    Nonempty (iteratedCone L ≅ (vertex L).flip ⋙ cubeComplex ⋙
      shiftFunctor _ (L.length + (L.map Letter.shift).sum)) := by
  induction L with
  | nil => exact ⟨singleCubeIso ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft ((vertex []).flip ⋙ cubeComplex)
        (shiftFunctorZero' (CochainComplex D ℤ) (0 : ℤ) rfl).symm⟩
  | cons l L ih =>
    obtain ⟨e⟩ := ih
    let N : ℤ := L.length + (L.map Letter.shift).sum
    let e₁ : coneFunctor (Functor.whiskerRight l.edge (iteratedCone L)) ≅
        coneFunctor (Functor.whiskerRight (Functor.whiskerRight l.edge ((vertex L).flip ⋙
          cubeComplex)) (shiftFunctor (CochainComplex D ℤ) N)) :=
      coneFunctorIso (Functor.isoWhiskerLeft l.source e) (Functor.isoWhiskerLeft l.target e)
        fun E ↦ e.hom.naturality (l.edge.app E)
    let e₂ : shiftFunctor (CochainComplex D ℤ) (1 : ℤ) ⋙ shiftFunctor _ N ⋙ shiftFunctor _ l.shift ≅
        shiftFunctor _ (((l :: L).length : ℤ) + ((l :: L).map Letter.shift).sum) :=
      Functor.isoWhiskerLeft _ (shiftFunctorAdd' _ N l.shift _ rfl).symm ≪≫
        (shiftFunctorAdd' _ 1 (N + l.shift) _ (by
          rw [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add]
          ring)).symm
    exact ⟨Functor.isoWhiskerRight (e₁ ≪≫ coneShiftIso _ N ≪≫ Functor.isoWhiskerRight
      (coneCubeIso l (vertex L)) _) _ ≪≫ Functor.isoWhiskerLeft ((vertex (l :: L)).flip ⋙
        cubeComplex) e₂⟩

end StatementNotions.WebsterWilliamson.Edge
