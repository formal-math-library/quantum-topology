/-
Data of maps out of a cylinder into the simplicial set of locally presentable linear categories.
-/
import Canon.Lemmas.PrOperad.CellMap.Comap
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Data on a cylinder

A map from `X ⊗ Δ[1]` to `PrOp k` amounts, up to isomorphisms of the morphisms on the slanted
edges, to its two ends, a morphism of families at every vertex of `X` and an isomorphism at every
edge, with one equation for every triangle.

* `FactorizationHomology.Bridge.Transf D`: these data between `D 0` and `D 1`;
* `Transf.toCellMap`: the data on the cylinder that they give;
* `CellMap.transf`: the data read off from data on a cylinder;
* `CellMap.toCellMap_transf`: replacing the slanted edges gives back what was read.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- The inclusion of the end of a cylinder over a vertex of the interval. -/
def endAt (X : SSet.{w + 2}) (ε : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm ε))

/-- The position of a vertex of a cylinder. -/
def pos {X : SSet.{w + 2}} (v : (X ⊗ Δ[1]) _⦋0⦌) : Fin 2 :=
  stdSimplex.obj₀Equiv v.2

theorem exists_endAt_eq {X : SSet.{w + 2}} (v : (X ⊗ Δ[1]) _⦋0⦌) :
    ∃ (a : X _⦋0⦌) (ε : Fin 2), (endAt X ε).app _ a = v := by
  obtain ⟨a, y⟩ := v
  obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  exact ⟨a, ε, rfl⟩

/-- An edge of a cylinder does not go down. -/
theorem pos_le_pos {X : SSet.{w + 2}} {v v' : (X ⊗ Δ[1]) _⦋0⦌} (e : SSet.Edge v v') :
    pos v ≤ pos v' := by
  exact le_of_eq_of_le (congrArg pos e.src_eq).symm (le_of_le_of_eq
    (SSet.stdSimplex.monotone_apply e.edge.2 (Fin.zero_le (1 : Fin 2))) (congrArg pos e.tgt_eq))

/-- The slanted edge over an edge. -/
def slant {X : SSet.{w + 2}} {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    SSet.Edge ((endAt X 0).app _ a) ((endAt X 1).app _ b) :=
  SSet.Edge.mk
    ((e.edge, stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)))
      : (X ⊗ Δ[1]).obj (op ⦋1⦌))
    (Prod.ext e.src_eq (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    (Prod.ext e.tgt_eq (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- The edge of the cylinder over an edge with the ends in given positions. -/
def cylEdge {X : SSet.{w + 2}} {a b : X _⦋0⦌} {ε ε' : Fin 2} (h : ε ≤ ε') (e : SSet.Edge a b) :
    SSet.Edge ((endAt X ε).app _ a) ((endAt X ε').app _ b) :=
  match ε, ε', h with
  | 0, 0, _ => e.map (endAt X 0)
  | 0, 1, _ => slant e
  | 1, 1, _ => e.map (endAt X 1)
  | 1, 0, h => absurd h (by decide)

/-- A monotone list of three positions, as a simplex of the interval. -/
def segment {ε₀ ε₁ ε₂ : Fin 2} (h : ε₀ ≤ ε₁) (h' : ε₁ ≤ ε₂) :
    (Δ[1] : SSet.{w + 2}).obj (op ⦋2⦌) :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp ε₀ ε₁ ε₂ h h')

/-- The triangle of the cylinder over a triangle with vertices in given positions. -/
def cylTri {X : SSet.{w + 2}} {a b c : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {ε₀ ε₁ ε₂ : Fin 2}
    (h : ε₀ ≤ ε₁) (h' : ε₁ ≤ ε₂) :
    SSet.Edge.CompStruct (cylEdge h e₀₁) (cylEdge h' e₁₂) (cylEdge (h.trans h') e₀₂) :=
  SSet.Edge.CompStruct.mk ((t.simplex, segment h h') : (X ⊗ Δ[1]).obj (op ⦋2⦌))
    (by
      fin_cases ε₀ <;> fin_cases ε₁ <;>
        first
        | exact absurd h (by decide)
        | exact Prod.ext t.d₂ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (by
      fin_cases ε₁ <;> fin_cases ε₂ <;>
        first
        | exact absurd h' (by decide)
        | exact Prod.ext t.d₀ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (by
      fin_cases ε₀ <;> fin_cases ε₂ <;>
        first
        | exact absurd (h.trans h') (by decide)
        | exact Prod.ext t.d₁ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

/-! ### The data between the two ends -/

/-- Morphisms between two data on `X` at the vertices, with isomorphisms at the edges and one
equation at every triangle. -/
structure Transf {X : SSet.{w + 2}} (D : Fin 2 → CellMap k X) where
  /-- The morphism at a vertex. -/
  app : ∀ a, (D 0).obj a ⟶ (D 1).obj a
  /-- The isomorphism at an edge. -/
  nat : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), app a ≫ (D 1).map e ⟶ (D 0).map e ≫ app b
  comp : ∀ {a b c : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (x : ((D 0).obj a).total),
    cellApp (nat e₀₂) x ≫ (Hom.functor (app c)).map (cellApp ((D 0).cell t) x) =
      cellApp ((D 1).cell t) ((Hom.functor (app a)).obj x) ≫
        (Hom.functor ((D 1).map e₁₂)).map (cellApp (nat e₀₁) x) ≫
          cellApp (nat e₁₂) ((Hom.functor ((D 0).map e₀₁)).obj x)

namespace Transf

variable {X : SSet.{w + 2}} {D : Fin 2 → CellMap k X}

theorem eq_eqToHom_of_idem {P Q : PrOp.Fam.{w} k} {i : P ⟶ P} {j : Q ⟶ Q} (hi : i = 𝟙 P)
    (hj : j = 𝟙 Q) {L : P ⟶ Q} (n : L ≫ j ⟶ i ≫ L) {u : i ⟶ i ≫ i} {v : j ⟶ j ≫ j}
    {eu : i = i ≫ i} (hu : u = eqToHom eu) {ev : j = j ≫ j} (hv : v = eqToHom ev)
    (h : ∀ x, cellApp n x ≫ (Hom.functor L).map (cellApp u x) =
      cellApp v ((Hom.functor L).obj x) ≫ (Hom.functor j).map (cellApp n x) ≫
        cellApp n ((Hom.functor i).obj x)) (e : L ≫ j = i ≫ L) : n = eqToHom e := by
  subst hi hj hu hv
  refine cell_ext fun x => ?_
  have key : ∀ {C : Type (w + 1)} [Category.{w} C] {A : C} (p : A ⟶ A), IsIso p →
      p ≫ 𝟙 A = 𝟙 A ≫ p ≫ p → p = 𝟙 A := fun {C} _ {A} p hp hpp =>
    ((cancel_epi p).1 (hpp.trans (Category.id_comp _))).symm
  have h' : cellApp n x ≫ (Hom.functor L).map (𝟙 x) = 𝟙 _ ≫ cellApp n x ≫ cellApp n x := h x
  exact key (A := (Hom.functor L).obj x) (cellApp n x) (Iso.isIso_hom (n.1.app x))
    ((congrArg (cellApp n x ≫ ·) ((Hom.functor L).map_id x)).symm.trans h')

theorem nat_id (τ : Transf D) (a : X _⦋0⦌) :
    τ.nat (SSet.Edge.id a) = eqToHom (by
      rw [(D 0).map_id, (D 1).map_id, Category.id_comp, Category.comp_id]) :=
  eq_eqToHom_of_idem ((D 0).map_id a) ((D 1).map_id a) _
    ((D 0).cell_eq_eqToHom_of_simplex (SSet.Edge.CompStruct.idCompId a)
      (SSet.Edge.CompStruct.idComp (SSet.Edge.id a)) (by simp)
      ((Tri.isUnit_mk_iff _).2 ((D 0).cell_idComp _)) (by rw [(D 0).map_id, Category.id_comp]))
    ((D 1).cell_eq_eqToHom_of_simplex (SSet.Edge.CompStruct.idCompId a)
      (SSet.Edge.CompStruct.idComp (SSet.Edge.id a)) (by simp)
      ((Tri.isUnit_mk_iff _).2 ((D 1).cell_idComp _)) (by rw [(D 1).map_id, Category.id_comp]))
    (τ.comp _) _

/-- The restriction along a map. -/
def comap (τ : Transf D) {Y : SSet.{w + 2}} (f : Y ⟶ X) :
    Transf (fun ε => (D ε).comap f) where
  app a := τ.app (f.app _ a)
  nat e := τ.nat (e.map f)
  comp t x := τ.comp (t.map f) x

end Transf

/-- Naturality and the equation of four vertices on the upper end. -/
theorem push_cocycle {A B C : Type*} [Category A] [Category B] [Category C] {F₁₂ : A ⥤ B}
    {F₁₃ : A ⥤ C} {G : B ⥤ C} (t : F₁₃ ⟶ F₁₂ ⋙ G) {y y' : A} (u : y ⟶ y') {P : C} {q : B}
    (c : P ⟶ G.obj q) (a : q ⟶ F₁₂.obj y) (d : P ⟶ F₁₃.obj y)
    (h : c ≫ G.map a = d ≫ t.app y) :
    c ≫ G.map (a ≫ F₁₂.map u) = (d ≫ F₁₃.map u) ≫ t.app y' := by
  rw [Functor.map_comp, ← Category.assoc c, h, Category.assoc, Category.assoc, t.naturality]
  rfl

/-- The equation of four vertices of which the last is on the upper end. -/
theorem top_cocycle {A B C : Type*} [Category A] [Category B] [Category C] {F₁₂ : A ⥤ B}
    {F₁₃ : A ⥤ C} {G : B ⥤ C} (t : F₁₃ ⟶ F₁₂ ⋙ G) {y y' : A} (u : y ⟶ y') {P : C} {q r s : B}
    (c : P ⟶ G.obj q) (a : q ⟶ F₁₂.obj y) (d : P ⟶ F₁₃.obj y)
    (h : c ≫ G.map a = d ≫ t.app y) (n : q ⟶ r) (l : r ⟶ s) (n' : F₁₂.obj y' ⟶ s)
    (e : n ≫ l = a ≫ F₁₂.map u ≫ n') :
    (c ≫ G.map n) ≫ G.map l = (d ≫ F₁₃.map u) ≫ t.app y' ≫ G.map n' := by
  rw [← Category.assoc (d ≫ F₁₃.map u), ← push_cocycle t u c a d h, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e, Category.assoc]

theorem fin_two_cases (ε : Fin 2) : ε = 0 ∨ ε = 1 := by omega

theorem whiskerLeft_eqToHom {P Q R : PrOp.Fam.{w} k} (f : P ⟶ Q) {g g' : Q ⟶ R} (h : g = g') :
    PrOp.Fam.whiskerLeft f (eqToHom h) = eqToHom (congrArg (f ≫ ·) h) := by
  subst h
  exact hcomp_id f g

theorem whiskerRight_eqToHom {P Q R : PrOp.Fam.{w} k} {f f' : P ⟶ Q} (h : f = f') (g : Q ⟶ R) :
    PrOp.Fam.whiskerRight (eqToHom h) g = eqToHom (congrArg (· ≫ g) h) := by
  subst h
  exact hcomp_id f g

namespace Transf

variable {X : SSet.{w + 2}} {D : Fin 2 → CellMap k X} (τ : Transf D)

/-- The morphism at an edge of the cylinder. -/
def cylMap {ε ε' : Fin 2} (h : ε ≤ ε') {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    (D ε).obj a ⟶ (D ε').obj b :=
  match ε, ε', h with
  | 0, 0, _ => (D 0).map e
  | 0, 1, _ => τ.app a ≫ (D 1).map e
  | 1, 1, _ => (D 1).map e
  | 1, 0, h => absurd h (by decide)

/-- The isomorphism at a triangle of the cylinder. -/
def cylCell {ε₀ ε₁ ε₂ : Fin 2} (h : ε₀ ≤ ε₁) (h' : ε₁ ≤ ε₂) {a b c : X _⦋0⦌}
    {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    τ.cylMap (h.trans h') e₀₂ ⟶ τ.cylMap h e₀₁ ≫ τ.cylMap h' e₁₂ :=
  match ε₀, ε₁, ε₂, h, h' with
  | 0, 0, 0, _, _ => (D 0).cell t
  | 0, 0, 1, _, _ =>
    PrOp.Fam.whiskerLeft (τ.app a) ((D 1).cell t) ≫
      PrOp.Fam.whiskerRight (τ.nat e₀₁) ((D 1).map e₁₂)
  | 0, 1, 1, _, _ => PrOp.Fam.whiskerLeft (τ.app a) ((D 1).cell t)
  | 1, 1, 1, _, _ => (D 1).cell t
  | 1, 0, _, h, _ => absurd h (by decide)
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

theorem cylMap_id {a : X _⦋0⦌} (i : SSet.Edge a a) (hi : i = SSet.Edge.id a) :
    ∀ {ε : Fin 2} (h : ε ≤ ε), τ.cylMap h i = 𝟙 _ := by
  subst hi
  intro ε h
  rcases fin_two_cases ε with rfl | rfl
  · exact (D 0).map_id a
  · exact (D 1).map_id a

theorem cylCell_idComp {a b : X _⦋0⦌} {e : SSet.Edge a b} {i : SSet.Edge a a}
    (hi : i = SSet.Edge.id a) (t : SSet.Edge.CompStruct i e e)
    (ht : t.simplex = (SSet.Edge.CompStruct.idComp e).simplex) :
    ∀ {ε ε' : Fin 2} (h : ε ≤ ε') (he : τ.cylMap h e = τ.cylMap le_rfl i ≫ τ.cylMap h e),
      τ.cylCell le_rfl h t = eqToHom he := by
  subst hi
  obtain rfl : t = SSet.Edge.CompStruct.idComp e := SSet.Edge.CompStruct.ext ht
  intro ε ε' h he
  rcases fin_two_cases ε with rfl | rfl <;> rcases fin_two_cases ε' with rfl | rfl
  · exact (D 0).cell_idComp e
  · change PrOp.Fam.whiskerLeft (τ.app a) ((D 1).cell (SSet.Edge.CompStruct.idComp e)) ≫
      PrOp.Fam.whiskerRight (τ.nat (SSet.Edge.id a)) ((D 1).map e) = _
    rw [(D 1).cell_idComp, τ.nat_id, whiskerLeft_eqToHom, whiskerRight_eqToHom]
    exact eqToHom_trans _ _
  · exact absurd h (by decide)
  · exact (D 1).cell_idComp e

theorem cylCell_compId {a b : X _⦋0⦌} {e : SSet.Edge a b} {i : SSet.Edge b b}
    (hi : i = SSet.Edge.id b) (t : SSet.Edge.CompStruct e i e)
    (ht : t.simplex = (SSet.Edge.CompStruct.compId e).simplex) :
    ∀ {ε ε' : Fin 2} (h : ε ≤ ε') (he : τ.cylMap h e = τ.cylMap h e ≫ τ.cylMap le_rfl i),
      τ.cylCell h le_rfl t = eqToHom he := by
  subst hi
  obtain rfl : t = SSet.Edge.CompStruct.compId e := SSet.Edge.CompStruct.ext ht
  intro ε ε' h he
  rcases fin_two_cases ε with rfl | rfl <;> rcases fin_two_cases ε' with rfl | rfl
  · exact (D 0).cell_compId e
  · change PrOp.Fam.whiskerLeft (τ.app a) ((D 1).cell (SSet.Edge.CompStruct.compId e)) = _
    rw [(D 1).cell_compId, whiskerLeft_eqToHom]
    rfl
  · exact absurd h (by decide)
  · exact (D 1).cell_compId e

theorem cylCell_cocycle {a b c d : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₂₃ : SSet.Edge c d} {e₀₂ : SSet.Edge a c} {e₁₃ : SSet.Edge b d} {e₀₃ : SSet.Edge a d}
    (h₃ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀ : SSet.Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (h₁ : SSet.Edge.CompStruct e₀₂ e₂₃ e₀₃) (h₂ : SSet.Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (σ : X _⦋3⦌) (s₀ : X.δ 0 σ = h₀.simplex) (s₁ : X.δ 1 σ = h₁.simplex)
    (s₂ : X.δ 2 σ = h₂.simplex) (s₃ : X.δ 3 σ = h₃.simplex) :
    ∀ {ε₀ ε₁ ε₂ ε₃ : Fin 2} (k₁ : ε₀ ≤ ε₁) (k₂ : ε₁ ≤ ε₂) (k₃ : ε₂ ≤ ε₃)
      (x : ((D ε₀).obj a).total),
      cellApp (τ.cylCell (k₁.trans k₂) k₃ h₁) x ≫
          (Hom.functor (τ.cylMap k₃ e₂₃)).map (cellApp (τ.cylCell k₁ k₂ h₃) x) =
        cellApp (τ.cylCell k₁ (k₂.trans k₃) h₂) x ≫
          cellApp (τ.cylCell k₂ k₃ h₀) ((Hom.functor (τ.cylMap k₁ e₀₁)).obj x) := by
  intro ε₀ ε₁ ε₂ ε₃ k₁ k₂ k₃ x
  rcases fin_two_cases ε₀ with rfl | rfl <;> rcases fin_two_cases ε₁ with rfl | rfl <;>
    rcases fin_two_cases ε₂ with rfl | rfl <;> rcases fin_two_cases ε₃ with rfl | rfl
  all_goals first
    | exact absurd k₁ (by decide)
    | exact absurd k₂ (by decide)
    | exact absurd k₃ (by decide)
    | skip
  · exact (D 0).cocycle h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ x
  · simp only [cylCell, cylMap, cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
    exact top_cocycle ((D 1).cell h₀).1.hom (cellApp (τ.nat e₀₁) x) _ _ _
      ((D 1).cocycle h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ _) _ _ _ (τ.comp h₃ x)
  · simp only [cylCell, cylMap, cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
    exact push_cocycle ((D 1).cell h₀).1.hom (cellApp (τ.nat e₀₁) x) _ _ _
      ((D 1).cocycle h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ _)
  · simp only [cylCell, cylMap, cellApp_whiskerLeft]
    exact (D 1).cocycle h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ _
  · exact (D 1).cocycle h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ x

/-- The data on the cylinder. -/
def toCellMap : CellMap k (X ⊗ Δ[1]) where
  obj v := (D (pos v)).obj v.1
  map e := τ.cylMap (pos_le_pos e) (e.map (fst X Δ[1]))
  cell {_ _ _ e₀₁ e₁₂ _} t :=
    τ.cylCell (pos_le_pos e₀₁) (pos_le_pos e₁₂) (t.map (fst X Δ[1]))
  map_id v := τ.cylMap_id _ (SSet.Edge.map_id v _) _
  cell_idComp {v _} e := τ.cylCell_idComp (SSet.Edge.map_id v _)
    ((SSet.Edge.CompStruct.idComp e).map (fst X Δ[1])) rfl _ _
  cell_compId {_ v'} e := τ.cylCell_compId (SSet.Edge.map_id v' _)
    ((SSet.Edge.CompStruct.compId e).map (fst X Δ[1])) rfl _ _
  cocycle {_ _ _ _ e₀₁ e₁₂ e₂₃ _ _ _} h₃ h₀ h₁ h₂ σ s₀ s₁ s₂ s₃ x :=
    τ.cylCell_cocycle (h₃.map (fst X Δ[1])) (h₀.map (fst X Δ[1])) (h₁.map (fst X Δ[1]))
      (h₂.map (fst X Δ[1])) σ.1 (congrArg Prod.fst s₀) (congrArg Prod.fst s₁)
      (congrArg Prod.fst s₂) (congrArg Prod.fst s₃) (pos_le_pos e₀₁) (pos_le_pos e₁₂)
      (pos_le_pos e₂₃) x

theorem comap_endAt_toCellMap (ε : Fin 2) : τ.toCellMap.comap (endAt X ε) = D ε := by
  rcases fin_two_cases ε with rfl | rfl <;> exact CellMap.ext_of_tri fun _ => rfl

theorem toCellMap_comap {Y : SSet.{w + 2}} (f : Y ⟶ X) :
    τ.toCellMap.comap (f ▷ Δ[1]) = (τ.comap f).toCellMap := by
  refine CellMap.ext_of_tri fun {v₀ v₁ v₂ e₀₁ e₁₂ e₀₂} t => ?_
  obtain ⟨a, ε₀, rfl⟩ := exists_endAt_eq v₀
  obtain ⟨b, ε₁, rfl⟩ := exists_endAt_eq v₁
  obtain ⟨c, ε₂, rfl⟩ := exists_endAt_eq v₂
  rcases fin_two_cases ε₀ with rfl | rfl <;> rcases fin_two_cases ε₁ with rfl | rfl <;>
    rcases fin_two_cases ε₂ with rfl | rfl
  all_goals rfl

end Transf

/-- The conjugates of the equations of three tetrahedra over a triangle. -/
theorem transf_comp_aux {B C : Type*} [Category B] [Category C] (F : B ⥤ C) {P₀ P₁ Q₀ U W Z : C}
    {q₀ q₁ q₂ : B} (S : P₀ ⟶ Q₀) (Si : Q₀ ⟶ P₀) (hS : Si ≫ S = 𝟙 _) (g : P₀ ⟶ F.obj q₀)
    (g' : P₀ ⟶ P₁) (γ : Q₀ ⟶ F.obj q₁) (s : q₀ ⟶ q₁) (si : q₁ ⟶ q₀) (hs : s ≫ si = 𝟙 _)
    (s' : P₁ ⟶ F.obj q₂) (si' : F.obj q₂ ⟶ P₁) (hs' : s' ≫ si' = 𝟙 _) (u : q₀ ⟶ q₂)
    (T : P₀ ⟶ U) (l : U ⟶ W) (T' : P₁ ⟶ Z) (hWZ : W = Z) (h₁ : g ≫ F.map s = S ≫ γ)
    (h₂ : g ≫ F.map u = g' ≫ s') (h₃ : (T ≫ l) ≫ eqToHom hWZ = g' ≫ T') :
    ((Si ≫ T) ≫ l) ≫ eqToHom hWZ = γ ≫ F.map (si ≫ u) ≫ si' ≫ T' := by
  have hg : γ ≫ F.map si = Si ≫ g := by
    rw [← Category.id_comp γ, ← hS, Category.assoc Si S, ← h₁, Category.assoc, Category.assoc,
      ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [Category.assoc Si T, Category.assoc Si, h₃, Functor.map_comp, Category.assoc,
    reassoc_of% hg, reassoc_of% h₂, reassoc_of% hs']

/-- A monotone list of four positions, as a simplex of the interval. -/
def segment₄ {ε₀ ε₁ ε₂ ε₃ : Fin 2} (h₁ : ε₀ ≤ ε₁) (h₂ : ε₁ ≤ ε₂) (h₃ : ε₂ ≤ ε₃) :
    (Δ[1] : SSet.{w + 2}).obj (op ⦋3⦌) :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    (⟨![ε₀, ε₁, ε₂, ε₃], OrderData.monotone_four h₁ h₂ h₃⟩ : Fin 4 →o Fin 2))

namespace CellMap

variable {X : SSet.{w + 2}} (G : CellMap k (X ⊗ Δ[1]))

/-- The equation of four vertices over a 3-simplex with vertices in given positions. -/
theorem cocycle_cyl {a b c d : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₂₃ : SSet.Edge c d} {e₀₂ : SSet.Edge a c} {e₁₃ : SSet.Edge b d} {e₀₃ : SSet.Edge a d}
    (h₃ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀ : SSet.Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (h₁ : SSet.Edge.CompStruct e₀₂ e₂₃ e₀₃) (h₂ : SSet.Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (σ : X _⦋3⦌) (s₀ : X.δ 0 σ = h₀.simplex) (s₁ : X.δ 1 σ = h₁.simplex)
    (s₂ : X.δ 2 σ = h₂.simplex) (s₃ : X.δ 3 σ = h₃.simplex) {ε₀ ε₁ ε₂ ε₃ : Fin 2}
    (k₁ : ε₀ ≤ ε₁) (k₂ : ε₁ ≤ ε₂) (k₃ : ε₂ ≤ ε₃) (x : (G.obj ((endAt X ε₀).app _ a)).total) :
    cellApp (G.cell (cylTri h₁ (k₁.trans k₂) k₃)) x ≫
        (Hom.functor (G.map (cylEdge k₃ e₂₃))).map (cellApp (G.cell (cylTri h₃ k₁ k₂)) x) =
      cellApp (G.cell (cylTri h₂ k₁ (k₂.trans k₃))) x ≫
        cellApp (G.cell (cylTri h₀ k₂ k₃)) ((Hom.functor (G.map (cylEdge k₁ e₀₁))).obj x) :=
  G.cocycle (cylTri h₃ k₁ k₂) (cylTri h₀ k₂ k₃) (cylTri h₁ (k₁.trans k₂) k₃)
    (cylTri h₂ k₁ (k₂.trans k₃)) ((σ, segment₄ k₁ k₂ k₃) : (X ⊗ Δ[1]).obj (op ⦋3⦌))
    (Prod.ext s₀ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (Prod.ext s₁ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (Prod.ext s₂ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (Prod.ext s₃ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)) x

variable {a b c : X _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}

theorem cylTri_zero (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    cylTri t (le_refl (0 : Fin 2)) (le_refl 0) = t.map (endAt X 0) :=
  SSet.Edge.CompStruct.ext
    (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

theorem cylTri_one (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    cylTri t (le_refl (1 : Fin 2)) (le_refl 1) = t.map (endAt X 1) :=
  SSet.Edge.CompStruct.ext
    (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

/-- The isomorphism from a slanted edge to the vertical edge followed by the upper edge. -/
def upIso (e : SSet.Edge a b) :
    G.map (slant e) ⟶ G.map (slant (SSet.Edge.id a)) ≫ G.map (e.map (endAt X 1)) :=
  G.cell (cylTri (SSet.Edge.CompStruct.idComp e) (ε₀ := 0) (ε₁ := 1) (ε₂ := 1) (by decide)
    (by decide))

/-- The isomorphism from a slanted edge to the lower edge followed by the vertical edge. -/
def downIso (e : SSet.Edge a b) :
    G.map (slant e) ⟶ G.map (e.map (endAt X 0)) ≫ G.map (slant (SSet.Edge.id b)) :=
  G.cell (cylTri (SSet.Edge.CompStruct.compId e) (ε₀ := 0) (ε₁ := 0) (ε₂ := 1) (by decide)
    (by decide))

/-- The equation of the triangle over a triangle with the first vertex below. -/
theorem cell_cylTri_up (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (x : (G.obj ((endAt X 0).app _ a)).total) :
    cellApp (G.cell (cylTri t (show (0 : Fin 2) ≤ 1 by decide) (le_refl 1))) x ≫
        (Hom.functor (G.map (e₁₂.map (endAt X 1)))).map (cellApp (G.upIso e₀₁) x) =
      cellApp (G.upIso e₀₂) x ≫ cellApp (G.cell (t.map (endAt X 1)))
        ((Hom.functor (G.map (slant (SSet.Edge.id a)))).obj x) := by
  have h := G.cocycle_cyl (SSet.Edge.CompStruct.idComp e₀₁) t t
    (SSet.Edge.CompStruct.idComp e₀₂) (X.σ 0 t.simplex) (SSet.δ_comp_σ_self_apply 0 _)
    (SSet.δ_comp_σ_succ_apply 0 _)
    ((SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t.simplex).trans
      (congrArg (X.σ 0) t.d₁))
    ((SSet.δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) t.simplex).trans
      (congrArg (X.σ 0) t.d₂))
    (show (0 : Fin 2) ≤ 1 by decide) (le_refl 1) (le_refl 1) x
  exact h.trans (congrArg
    (fun s => cellApp (G.upIso e₀₂) x ≫
      cellApp (G.cell s) ((Hom.functor (G.map (slant (SSet.Edge.id a)))).obj x))
    (cylTri_one t))

/-- The equation between the two triangles over a triangle with the second vertex below or
above. -/
theorem cell_cylTri_middle (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (x : (G.obj ((endAt X 0).app _ a)).total) :
    cellApp (G.cell (cylTri t (show (0 : Fin 2) ≤ 1 by decide) (le_refl 1))) x ≫
        (Hom.functor (G.map (e₁₂.map (endAt X 1)))).map (cellApp (G.downIso e₀₁) x) =
      cellApp (G.cell (cylTri t (le_refl 0) (show (0 : Fin 2) ≤ 1 by decide))) x ≫
        cellApp (G.upIso e₁₂) ((Hom.functor (G.map (e₀₁.map (endAt X 0)))).obj x) := by
  have h := G.cocycle_cyl (SSet.Edge.CompStruct.compId e₀₁) (SSet.Edge.CompStruct.idComp e₁₂) t t
    (X.σ 1 t.simplex)
    ((SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) t.simplex).trans
      (congrArg (X.σ 0) t.d₀))
    (SSet.δ_comp_σ_self_apply 1 _) (SSet.δ_comp_σ_succ_apply 1 _)
    ((SSet.δ_comp_σ_of_gt_apply (i := 2) (j := 1) (by decide) t.simplex).trans
      (congrArg (X.σ 1) t.d₂))
    (le_refl 0) (show (0 : Fin 2) ≤ 1 by decide) (le_refl 1) x
  exact h

/-- The equation of the triangle over a triangle with the last vertex above. -/
theorem cell_cylTri_down (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (x : (G.obj ((endAt X 0).app _ a)).total) :
    cellApp (G.downIso e₀₂) x ≫ (Hom.functor (G.map (slant (SSet.Edge.id c)))).map
        (cellApp (G.cell (t.map (endAt X 0))) x) =
      cellApp (G.cell (cylTri t (le_refl 0) (show (0 : Fin 2) ≤ 1 by decide))) x ≫
        cellApp (G.downIso e₁₂) ((Hom.functor (G.map (e₀₁.map (endAt X 0)))).obj x) := by
  have h := G.cocycle_cyl t (SSet.Edge.CompStruct.compId e₁₂) (SSet.Edge.CompStruct.compId e₀₂) t
    (X.σ 2 t.simplex)
    ((SSet.δ_comp_σ_of_le_apply (i := 0) (j := 1) (by decide) t.simplex).trans
      (congrArg (X.σ 1) t.d₀))
    ((SSet.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) t.simplex).trans
      (congrArg (X.σ 1) t.d₁))
    (SSet.δ_comp_σ_self_apply 2 _) (SSet.δ_comp_σ_succ_apply 2 _)
    (le_refl 0) (le_refl 0) (show (0 : Fin 2) ≤ 1 by decide) x
  exact (congrArg (fun s => cellApp (G.downIso e₀₂) x ≫
    (Hom.functor (G.map (slant (SSet.Edge.id c)))).map (cellApp (G.cell s) x))
    (cylTri_zero t)).symm.trans h

/-- The data between the ends read off from data on a cylinder. -/
def transf : Transf (fun ε => G.comap (endAt X ε)) where
  app a := G.map (slant (SSet.Edge.id a))
  nat e := Groupoid.inv (G.upIso e) ≫ G.downIso e
  comp {a b c e₀₁ e₁₂ e₀₂} t x := by
    have h := transf_comp_aux (Hom.functor (G.map (e₁₂.map (endAt X 1))))
      (cellApp (G.upIso e₀₂) x) (cellApp (Groupoid.inv (G.upIso e₀₂)) x)
      (inv_hom_comp_cellApp _ x) _ _ _ (cellApp (G.upIso e₀₁) x)
      (cellApp (Groupoid.inv (G.upIso e₀₁)) x) (hom_inv_comp_cellApp _ x)
      (cellApp (G.upIso e₁₂) ((Hom.functor (G.map (e₀₁.map (endAt X 0)))).obj x))
      (cellApp (Groupoid.inv (G.upIso e₁₂)) ((Hom.functor (G.map (e₀₁.map (endAt X 0)))).obj x))
      (hom_inv_comp_cellApp _ _) (cellApp (G.downIso e₀₁) x) (cellApp (G.downIso e₀₂) x) _
      (cellApp (G.downIso e₁₂) _) rfl (G.cell_cylTri_up t x) (G.cell_cylTri_middle t x)
      ((Category.comp_id _).trans (G.cell_cylTri_down t x))
    exact (Category.comp_id _).symm.trans h

/-- The isomorphism from the morphism of an edge of the cylinder to the morphism that the data
between the ends give. -/
def crossIso {ε ε' : Fin 2} (h : ε ≤ ε') (e : SSet.Edge a b) :
    G.map (cylEdge h e) ⟶ G.transf.cylMap h e :=
  match ε, ε', h with
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => G.upIso e
  | 1, 1, _ => 𝟙 _
  | 1, 0, h => absurd h (by decide)

theorem conj_id_aux {B C : Type*} [Category B] [Category C] (F : B ⥤ C) {P : C} {q : B}
    (γ : P ⟶ F.obj q) : 𝟙 P ≫ γ ≫ 𝟙 _ ≫ F.map (𝟙 q) = γ := by
  simp

theorem conj_up_aux {B C : Type*} [Category B] [Category C] (F : B ⥤ C) {P R : C} {q q' : B}
    (S : P ⟶ R) (g : P ⟶ F.obj q) (γ : R ⟶ F.obj q') (s : q ⟶ q') (si : q' ⟶ q)
    (hs : s ≫ si = 𝟙 _) (h : g ≫ F.map s = S ≫ γ) : g = S ≫ γ ≫ 𝟙 _ ≫ F.map si := by
  rw [Category.id_comp, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, hs,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem conj_middle_aux {A B C : Type*} [Category A] [Category B] [Category C] (F : B ⥤ C)
    (F' : A ⥤ C) {P R : C} {q q' q'' : B} {z : A} (S : P ⟶ R) (g : P ⟶ F.obj q)
    (g' : P ⟶ F'.obj z) (γ : R ⟶ F.obj q') (s : q ⟶ q') (si : q' ⟶ q) (hs : s ≫ si = 𝟙 _)
    (s' : F'.obj z ⟶ F.obj q'') (si' : F.obj q'' ⟶ F'.obj z) (hs' : s' ≫ si' = 𝟙 _)
    (u : q ⟶ q'') (h : g ≫ F.map s = S ≫ γ) (h' : g ≫ F.map u = g' ≫ s') :
    g' = S ≫ (γ ≫ F.map (si ≫ u)) ≫ si' ≫ F'.map (𝟙 z) := by
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, ← reassoc_of% h,
    ← Functor.map_comp_assoc, ← Category.assoc s si, hs, Category.id_comp, reassoc_of% h', hs',
    Category.comp_id]

theorem cell_cylTri (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {ε₀ ε₁ ε₂ : Fin 2} (h : ε₀ ≤ ε₁)
    (h' : ε₁ ≤ ε₂) :
    G.crossIso (h.trans h') e₀₂ ≫ G.transf.cylCell h h' t ≫
        hcomp (Groupoid.inv (G.crossIso h e₀₁)) (Groupoid.inv (G.crossIso h' e₁₂)) =
      G.cell (cylTri t h h') := by
  refine cell_ext fun x => ?_
  rcases fin_two_cases ε₀ with rfl | rfl <;> rcases fin_two_cases ε₁ with rfl | rfl <;>
    rcases fin_two_cases ε₂ with rfl | rfl
  all_goals first
    | exact absurd h (by decide)
    | exact absurd h' (by decide)
    | skip
  · exact (conj_id_aux (Hom.functor (G.map (e₁₂.map (endAt X 0))))
      (cellApp (G.cell (t.map (endAt X 0))) x)).trans
      (congrArg (fun s => cellApp (G.cell s) x) (cylTri_zero t).symm)
  · change cellApp (G.upIso e₀₂) x ≫
      cellApp (PrOp.Fam.whiskerLeft (G.transf.app a) ((G.comap (endAt X 1)).cell t) ≫
        PrOp.Fam.whiskerRight (G.transf.nat e₀₁) ((G.comap (endAt X 1)).map e₁₂)) x ≫ _ = _
    rw [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
    exact (conj_middle_aux (Hom.functor (G.map (e₁₂.map (endAt X 1))))
      (Hom.functor (G.map (slant e₁₂))) (cellApp (G.upIso e₀₂) x) _
      (cellApp (G.cell (cylTri t h h')) x) _ (cellApp (G.upIso e₀₁) x) _
      (hom_inv_comp_cellApp _ x)
      (cellApp (G.upIso e₁₂) ((Hom.functor (G.map (e₀₁.map (endAt X 0)))).obj x)) _
      (hom_inv_comp_cellApp _ _) (cellApp (G.downIso e₀₁) x) (G.cell_cylTri_up t x)
      (G.cell_cylTri_middle t x)).symm
  · change cellApp (G.upIso e₀₂) x ≫
      cellApp (PrOp.Fam.whiskerLeft (G.transf.app a) ((G.comap (endAt X 1)).cell t)) x ≫ _ = _
    rw [cellApp_whiskerLeft]
    exact (conj_up_aux (Hom.functor (G.map (e₁₂.map (endAt X 1)))) (cellApp (G.upIso e₀₂) x)
      (cellApp (G.cell (cylTri t h h')) x) _ _ _ (hom_inv_comp_cellApp _ x)
      (G.cell_cylTri_up t x)).symm
  · exact (conj_id_aux (Hom.functor (G.map (e₁₂.map (endAt X 1))))
      (cellApp (G.cell (t.map (endAt X 1))) x)).trans
      (congrArg (fun s => cellApp (G.cell s) x) (cylTri_one t).symm)

theorem crossIso_self (ε : Fin 2) (h : ε ≤ ε) (e : SSet.Edge a b) :
    ∃ he, G.crossIso h e = eqToHom he := by
  rcases fin_two_cases ε with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- An edge of the cylinder is determined by its projection and the positions of its ends. -/
theorem cylEdge_map_fst {ε ε' : Fin 2}
    (e : SSet.Edge ((endAt X ε).app _ a) ((endAt X ε').app _ b)) (h : ε ≤ ε') :
    cylEdge h (e.map (fst X Δ[1])) = e := by
  have h₀ : e.edge.2 0 = ε := congrArg pos e.src_eq
  have h₁ : e.edge.2 1 = ε' := congrArg pos e.tgt_eq
  refine SSet.Edge.ext ?_
  rcases fin_two_cases ε with rfl | rfl <;> rcases fin_two_cases ε' with rfl | rfl
  all_goals first
    | exact absurd h (by decide)
    | exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        · exact h₀.symm
        · exact h₁.symm)

theorem tri_cylTri {ε₀ ε₁ ε₂ : Fin 2}
    {f₀₁ : SSet.Edge ((endAt X ε₀).app _ a) ((endAt X ε₁).app _ b)}
    {f₁₂ : SSet.Edge ((endAt X ε₁).app _ b) ((endAt X ε₂).app _ c)}
    {f₀₂ : SSet.Edge ((endAt X ε₀).app _ a) ((endAt X ε₂).app _ c)}
    (t : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (h : ε₀ ≤ ε₁) (h' : ε₁ ≤ ε₂) :
    G.tri (cylTri (t.map (fst X Δ[1])) h h') = G.tri t := by
  refine G.tri_congr (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
  fin_cases i
  · exact ((congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 0) t.d₂).trans
      (congrArg pos f₀₁.src_eq)).symm
  · exact ((congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 1) t.d₂).trans
      (congrArg pos f₀₁.tgt_eq)).symm
  · exact ((congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 1) t.d₀).trans
      (congrArg pos f₁₂.tgt_eq)).symm

theorem crossMap_id (v : (X ⊗ Δ[1]) _⦋0⦌) :
    G.map (cylEdge (pos_le_pos (SSet.Edge.id v)) ((SSet.Edge.id v).map (fst X Δ[1]))) = 𝟙 _ := by
  obtain ⟨a, ε, rfl⟩ := exists_endAt_eq v
  exact (congrArg G.map (cylEdge_map_fst _ _)).trans (G.map_id _)

theorem crossIso_id (v : (X ⊗ Δ[1]) _⦋0⦌) :
    G.crossIso (pos_le_pos (SSet.Edge.id v)) ((SSet.Edge.id v).map (fst X Δ[1])) =
      eqToHom ((G.crossMap_id v).trans (G.transf.toCellMap.map_id v).symm) := by
  obtain ⟨he, h⟩ := G.crossIso_self (pos v) (pos_le_pos (SSet.Edge.id v))
    ((SSet.Edge.id v).map (fst X Δ[1]))
  exact h

/-- Replacing the slanted edges of the data read off from data on a cylinder gives back those
data. -/
theorem toCellMap_transf :
    G.transf.toCellMap.replace
        (fun e => G.map (cylEdge (pos_le_pos e) (e.map (fst X Δ[1]))))
        (fun e => G.crossIso (pos_le_pos e) (e.map (fst X Δ[1]))) G.crossMap_id G.crossIso_id =
      G := by
  refine CellMap.ext_of_tri fun {v₀ v₁ v₂ e₀₁ e₁₂ e₀₂} t => ?_
  obtain ⟨a, ε₀, rfl⟩ := exists_endAt_eq v₀
  obtain ⟨b, ε₁, rfl⟩ := exists_endAt_eq v₁
  obtain ⟨c, ε₂, rfl⟩ := exists_endAt_eq v₂
  exact (congrArg (fun q => Tri.mk _ _ _ _ _ _ q)
    (G.cell_cylTri (t.map (fst X Δ[1])) (pos_le_pos e₀₁) (pos_le_pos e₁₂))).trans
    (G.tri_cylTri t (pos_le_pos e₀₁) (pos_le_pos e₁₂))

end CellMap

end FactorizationHomology.Bridge

end
