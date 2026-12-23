/-
Readings of all simplices of a diagram in a bicategory.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.EdgeReading

/-!
# Readings of all simplices

A diagram of categories over labelled simplices is read in a bicategory by functors on the edges of
every simplex, with comparisons of composites and identities, compatibly with restriction to some
of the vertices. This is a reading of edges and 2-simplices with associativity and units.

## Main definitions

* `StatementNotions.SimplexReading P W`: such readings.
* `StatementNotions.SimplexReading.toEdgeReading`
-/

universe v u w v' u' w'

open CategoryTheory Bicategory Opposite

namespace StatementNotions

open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

variable {O : Type w}

/-- The simplex on the vertices `θ 0`, …, `θ m` of a labelled simplex. -/
abbrev onVertices (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) :
    (⟨m, s.vert ∘ θ⟩ : LabelledSimplex O) ⟶ s :=
  ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩

/-- Every map of labelled simplices is the simplex on some vertices. -/
theorem onVertices_induction {s : LabelledSimplex O}
    {motive : ∀ t : LabelledSimplex O, (t ⟶ s) → Prop}
    (h : ∀ (m : ℕ) (θ : Fin (m + 1) →o Fin (s.len + 1)), motive _ (onVertices s θ))
    {t : LabelledSimplex O} (e : t ⟶ s) : motive t e := by
  have key : ∀ (m : ℕ) (v : Fin (m + 1) → O) (θ : Fin (m + 1) →o Fin (s.len + 1))
      (hv : ∀ i, s.vert (θ i) = v i), motive ⟨m, v⟩ ⟨SimplexCategory.mkHom θ, hv⟩ := by
    intro m v θ hv
    obtain rfl : s.vert ∘ θ = v := funext hv
    exact h m θ
  exact key t.len t.vert e.1.toOrderHom e.2

/-- A reading of all simplices of a diagram over labelled simplices in a bicategory. -/
structure SimplexReading (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}) (W : Type w')
    [Bicategory.{v', u'} W] where
  /-- The object of a label. -/
  obj : O → W
  /-- The values of the edge from `i` to `j`. -/
  edge (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    level P s ⥤ (obj (s.vert i) ⟶ obj (s.vert j))
  edge_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    pr P (onVertices s θ) ⋙ edge ⟨m, s.vert ∘ θ⟩ ij = edge s (θ.monotone ij)
  /-- The comparison of composites. -/
  glue (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (T : level P s) : (edge s ij).obj T ≫ (edge s jk).obj T ≅ (edge s (ij.trans jk)).obj T
  glue_natural (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    {T T' : level P s} (φ : T ⟶ T') :
    ((edge s ij).map φ ▷ _ ≫ _ ◁ (edge s jk).map φ) ≫ (glue s ij jk T').hom =
      (glue s ij jk T).hom ≫ (edge s (ij.trans jk)).map φ
  glue_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (T : level P s) :
    (glue ⟨m, s.vert ∘ θ⟩ ij jk ((pr P (onVertices s θ)).obj T)).hom ≍
      (glue s (θ.monotone ij) (θ.monotone jk) T).hom
  /-- The comparison of identities. -/
  unit (s : LabelledSimplex O) (i : Fin (s.len + 1)) (T : level P s) :
    𝟙 (obj (s.vert i)) ≅ (edge s (le_refl i)).obj T
  unit_natural (s : LabelledSimplex O) (i : Fin (s.len + 1)) {T T' : level P s} (φ : T ⟶ T') :
    (unit s i T).hom ≫ (edge s (le_refl i)).map φ = (unit s i T').hom
  unit_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)) (T : level P s) :
    (unit ⟨m, s.vert ∘ θ⟩ i ((pr P (onVertices s θ)).obj T)).hom ≍ (unit s (θ i) T).hom
  assoc (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (T : level P s) :
    (glue s ij jk T).hom ▷ (edge s kl).obj T ≫ (glue s (ij.trans jk) kl T).hom =
      (α_ _ _ _).hom ≫ (edge s ij).obj T ◁ (glue s jk kl T).hom ≫
        (glue s ij (jk.trans kl) T).hom
  left (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (T : level P s) :
    (unit s i T).hom ▷ (edge s ij).obj T ≫ (glue s (le_refl i) ij T).hom = (λ_ _).hom
  right (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (T : level P s) :
    (edge s ij).obj T ◁ (unit s j T).hom ≫ (glue s ij (le_refl j) T).hom = (ρ_ _).hom

namespace SimplexReading

variable {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} {W : Type w'} [Bicategory.{v', u'} W]
  (R : SimplexReading P W)

/-- Equal functors have equal values on morphisms. -/
theorem map_heq_of_eq {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (h : F = G) {X Y : A}
    (φ : X ⟶ Y) : F.map φ ≍ G.map φ := by
  subst h
  rfl

/-- Equalities before and after an isomorphism change nothing. -/
theorem hom_eqToIso_trans_heq {A : Type*} [Category A] {X X' Y Y' : A} (h : X = X') (i : X' ≅ Y')
    (h' : Y' = Y) : (eqToIso h ≪≫ i ≪≫ eqToIso h').hom ≍ i.hom := by
  subst h h'
  simp

section Restrict

variable {s t : LabelledSimplex O} (e : t ⟶ s) {i j k : Fin (t.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
  (T : level P s)

/-- The edges of a restricted simplex. -/
theorem pr_edge_obj :
    (R.edge t ij).obj ((pr P e).obj T) ≍ (R.edge s (e.1.toOrderHom.monotone ij)).obj T := by
  induction e using onVertices_induction with
  | h m θ => exact heq_of_eq (Functor.congr_obj (R.edge_restrict s θ ij) T)

/-- The edges of a restricted morphism of simplices. -/
theorem pr_edge_map {T T' : level P s} (φ : T ⟶ T') :
    (R.edge t ij).map ((pr P e).map φ) ≍ (R.edge s (e.1.toOrderHom.monotone ij)).map φ := by
  induction e using onVertices_induction with
  | h m θ => exact map_heq_of_eq (R.edge_restrict s θ ij) φ

/-- The comparisons of a restricted simplex. -/
theorem pr_glue : (R.glue t ij jk ((pr P e).obj T)).hom ≍
    (R.glue s (e.1.toOrderHom.monotone ij) (e.1.toOrderHom.monotone jk) T).hom := by
  induction e using onVertices_induction with
  | h m θ => exact R.glue_restrict s θ ij jk T

/-- The comparisons of identities of a restricted simplex. -/
theorem pr_unit : (R.unit t i ((pr P e).obj T)).hom ≍ (R.unit s (e.1.toOrderHom i) T).hom := by
  induction e using onVertices_induction with
  | h m θ => exact R.unit_restrict s θ i T

end Restrict

variable {a b c : O}

/-- The values of the arrows from `a` to `b`. -/
abbrev arrows (a b : O) : level P (pair a b) ⥤ (R.obj a ⟶ R.obj b) :=
  R.edge (pair a b) (Fin.zero_le (1 : Fin 2))

/-- The comparison of composites at a 2-simplex. -/
def composite (T : level P (triple a b c)) :
    (R.arrows a b).obj ((pr P (edge₀₁ a b c)).obj T) ≫
        (R.arrows b c).obj ((pr P (edge₁₂ a b c)).obj T) ≅
      (R.arrows a c).obj ((pr P (edge₀₂ a b c)).obj T) :=
  have e₀₁ : (R.arrows a b).obj ((pr P (edge₀₁ a b c)).obj T) =
      (R.edge (triple a b c) (Fin.zero_le (1 : Fin 3))).obj T :=
    eq_of_heq (R.pr_edge_obj (edge₀₁ a b c) _ T)
  have e₁₂ : (R.arrows b c).obj ((pr P (edge₁₂ a b c)).obj T) =
      (R.edge (triple a b c) (show (1 : Fin 3) ≤ 2 by decide)).obj T :=
    eq_of_heq (R.pr_edge_obj (edge₁₂ a b c) _ T)
  have e₀₂ : (R.arrows a c).obj ((pr P (edge₀₂ a b c)).obj T) =
      (R.edge (triple a b c) (Fin.zero_le (2 : Fin 3))).obj T :=
    eq_of_heq (R.pr_edge_obj (edge₀₂ a b c) _ T)
  eqToIso (congrArg₂ (· ≫ ·) e₀₁ e₁₂) ≪≫ R.glue (triple a b c) _ _ T ≪≫ eqToIso e₀₂.symm

theorem heq_composite (T : level P (triple a b c)) : (R.composite T).hom ≍
    (R.glue (triple a b c) (Fin.zero_le (1 : Fin 3)) (show (1 : Fin 3) ≤ 2 by decide) T).hom :=
  hom_eqToIso_trans_heq _ _ _

/-- A naturality square with other names of its morphisms. -/
theorem naturality_congr {x y z : W} {f f' : x ⟶ y} {g g' : y ⟶ z} {h h' : x ⟶ z} {F F' : x ⟶ y}
    {G G' : y ⟶ z} {H H' : x ⟶ z} (ef : f = F) (ef' : f' = F') (eg : g = G) (eg' : g' = G')
    (eh : h = H) (eh' : h' = H') {u : f ⟶ f'} {v : g ⟶ g'} {w : h ⟶ h'} {U : F ⟶ F'} {V : G ⟶ G'}
    {X : H ⟶ H'} (hu : u ≍ U) (hv : v ≍ V) (hw : w ≍ X) {p : f ≫ g ⟶ h} {p' : f' ≫ g' ⟶ h'}
    {q : F ≫ G ⟶ H} {q' : F' ≫ G' ⟶ H'} (hp : p ≍ q) (hp' : p' ≍ q')
    (e : (U ▷ G ≫ F' ◁ V) ≫ q' = q ≫ X) : (u ▷ g ≫ f' ◁ v) ≫ p' = p ≫ w := by
  subst ef ef' eg eg' eh eh' hu hv hw hp hp'
  exact e

/-- The edges and the 2-simplices of the reading. -/
def toEdgeReading : EdgeReading P W where
  obj := R.obj
  edge := R.arrows
  glue := R.composite
  glue_natural {a b c T T'} φ := naturality_congr
    (eq_of_heq (R.pr_edge_obj (edge₀₁ a b c) _ T)) (eq_of_heq (R.pr_edge_obj (edge₀₁ a b c) _ T'))
    (eq_of_heq (R.pr_edge_obj (edge₁₂ a b c) _ T)) (eq_of_heq (R.pr_edge_obj (edge₁₂ a b c) _ T'))
    (eq_of_heq (R.pr_edge_obj (edge₀₂ a b c) _ T)) (eq_of_heq (R.pr_edge_obj (edge₀₂ a b c) _ T'))
    (R.pr_edge_map (edge₀₁ a b c) _ φ) (R.pr_edge_map (edge₁₂ a b c) _ φ)
    (R.pr_edge_map (edge₀₂ a b c) _ φ) (R.heq_composite T) (R.heq_composite T')
    (R.glue_natural (triple a b c) _ _ φ)

/-- The comparison at a 2-simplex of a simplex. -/
theorem heq_glueAt {t : LabelledSimplex O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec) (T : level P t) :
    R.toEdgeReading.glueAt s T ≍
      (R.glue t (s.map.1.toOrderHom.monotone (Fin.zero_le (1 : Fin 3)))
        (s.map.1.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)) T).hom := by
  obtain ⟨p, q, h⟩ := R.toEdgeReading.exists_glueAt_eq s T
  have h' : R.toEdgeReading.glueAt s T ≍ (R.composite ((pr P s.map).obj T)).hom :=
    (heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  exact (h'.trans (R.heq_composite _)).trans
    (R.pr_glue s.map (Fin.zero_le (1 : Fin 3)) (show (1 : Fin 3) ≤ 2 by decide) T)

/-- An equation of associativity with other names of its morphisms. -/
theorem assoc_congr {x y z w : W} {f F : x ⟶ y} {g G : y ⟶ z} {h H : z ⟶ w} {fg FG : x ⟶ z}
    {gh GH : y ⟶ w} {k K : x ⟶ w} (ef : f = F) (eg : g = G) (eh : h = H) (efg : fg = FG)
    (egh : gh = GH) (ek : k = K) {p : f ≫ g ⟶ fg} {P : F ≫ G ⟶ FG} (hp : p ≍ P) {q : fg ≫ h ⟶ k}
    {Q : FG ≫ H ⟶ K} (hq : q ≍ Q) {r : g ≫ h ⟶ gh} {R : G ≫ H ⟶ GH} (hr : r ≍ R)
    {s : f ≫ gh ⟶ k} {S : F ≫ GH ⟶ K} (hs : s ≍ S)
    (e : P ▷ H ≫ Q = (α_ F G H).hom ≫ F ◁ R ≫ S) : p ▷ h ≫ q = (α_ f g h).hom ≫ f ◁ r ≫ s := by
  subst ef eg eh efg egh ek hp hq hr hs
  exact e

/-- The reading is associative. -/
theorem isAssociative : R.toEdgeReading.IsAssociative := fun {a b c d} T =>
  assoc_congr (eq_of_heq (R.pr_edge_obj (quadEdge₀₁ a b c d) _ T))
    (eq_of_heq (R.pr_edge_obj (quadEdge₁₂ a b c d) _ T))
    (eq_of_heq (R.pr_edge_obj (quadEdge₂₃ a b c d) _ T))
    (eq_of_heq (R.pr_edge_obj (quadEdge₀₂ a b c d) _ T))
    (eq_of_heq (R.pr_edge_obj (quadEdge₁₃ a b c d) _ T))
    (eq_of_heq (R.pr_edge_obj (quadEdge₀₃ a b c d) _ T))
    (R.heq_glueAt (face₀₁₂ a b c d) T) (R.heq_glueAt (face₀₂₃ a b c d) T)
    (R.heq_glueAt (face₁₂₃ a b c d) T) (R.heq_glueAt (face₀₁₃ a b c d) T)
    (R.assoc (quadruple a b c d) (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 2 by decide)
      (show (2 : Fin 4) ≤ 3 by decide) T)

variable (hP : IsSegalDiagram P) (base : ∀ a : O, level P (point a))

/-- The two edges of a degenerate edge agree. -/
theorem edge_unitObj (a : O) : (R.edge (pair a a) (le_refl (0 : Fin 2))).obj (unitObj base a) =
    (R.arrows a a).obj (unitObj base a) :=
  eq_of_heq ((R.pr_edge_obj (degen a) (le_refl (0 : Fin 2)) (base a)).trans
    (R.pr_edge_obj (degen a) (Fin.zero_le (1 : Fin 2)) (base a)).symm)

/-- The comparison of the identity with the degenerate edge. -/
def identity (a : O) : 𝟙 (R.obj a) ≅ (R.arrows a a).obj (unitObj base a) :=
  R.unit (pair a a) (0 : Fin 2) (unitObj base a) ≪≫ eqToIso (R.edge_unitObj base a)

theorem identity_hom (a : O) : (R.identity base a).hom = (R.unit (point a) 0 (base a)).hom ≫
    eqToHom (eq_of_heq (R.pr_edge_obj (degen a) (Fin.zero_le (1 : Fin 2)) (base a))).symm :=
  eq_of_heq ((comp_eqToHom_heq _ (R.edge_unitObj base a)).trans
    ((R.pr_unit (degen a) (i := (0 : Fin 2)) (base a)).trans (comp_eqToHom_heq _ _).symm))

variable {t : LabelledSimplex O}

/-- Composites of morphisms with equal ends. -/
theorem comp_congr {A : Type*} [Category A] {x y y' z z' z'' : A} (e : y = y') (e' : z = z')
    (e'' : z = z'') {u : x ⟶ y'} {v : y ⟶ z} {v' : y' ⟶ z'} (hv : v ≍ v') :
    (u ≫ eqToHom e.symm) ≫ v ≫ eqToHom e'' ≍ u ≫ v' := by
  subst e e' e'' hv
  simp

/-- At a vertex of a simplex it is the comparison of the identity there. -/
theorem heq_identity_comp (w : point a ⟶ t) (T : level P t) :
    (R.identity base a).hom ≫ (R.arrows a a).map (hP.baseIso base w T).hom ≍
      (R.unit t (w.1.toOrderHom 0) T).hom := by
  let f := (hP.zeroIso (base a) ((pr P w).obj T)).hom
  have e := R.pr_edge_obj (degen a) (Fin.zero_le (1 : Fin 2))
  have h : (R.arrows a a).map (hP.baseIso base w T).hom = (R.arrows a a).map
      ((pr P (degen a)).map f) ≫ eqToHom (congrArg (R.arrows a a).obj
        (Functor.congr_obj (pr_comp (degen a) w rfl) T).symm) := by
    simp [baseIso, IsSegalDiagram.cmp, eqToHom_map, f]
  rw [R.identity_hom, h]
  exact ((comp_congr (eq_of_heq (e _)) (eq_of_heq (e _)) _
    (R.pr_edge_map (degen a) (Fin.zero_le (1 : Fin 2)) f)).trans
      (heq_of_eq (R.unit_natural (point a) 0 f))).trans (R.pr_unit w (i := 0) T)

/-- An equation of a unit on the left with other names of its morphisms. -/
theorem left_congr {x y : W} {i I : x ⟶ x} {f F : x ⟶ y} (ei : i = I) (ef : f = F) {u : 𝟙 x ⟶ i}
    {U : 𝟙 x ⟶ I} (hu : u ≍ U) {p : i ≫ f ⟶ f} {P : I ≫ F ⟶ F} (hp : p ≍ P)
    (e : U ▷ F ≫ P = (λ_ F).hom) : u ▷ f ≫ p = (λ_ f).hom := by
  subst ei ef hu hp
  exact e

/-- An equation of a unit on the right with other names of its morphisms. -/
theorem right_congr {x y : W} {i I : y ⟶ y} {f F : x ⟶ y} (ei : i = I) (ef : f = F) {u : 𝟙 y ⟶ i}
    {U : 𝟙 y ⟶ I} (hu : u ≍ U) {p : f ≫ i ⟶ f} {P : F ≫ I ⟶ F} (hp : p ≍ P)
    (e : F ◁ U ≫ P = (ρ_ F).hom) : f ◁ u ≫ p = (ρ_ f).hom := by
  subst ei ef hu hp
  exact e

/-- The reading has units. -/
def units : R.toEdgeReading.Units hP base where
  unit := R.identity base
  left {a b} x := by
    rw [← Category.assoc, ← comp_whiskerRight]
    exact left_congr (eq_of_heq (R.pr_edge_obj (degen a ≫ (pair a b).vertex 0) _ x))
      (eq_of_heq (R.pr_edge_obj (𝟙 (pair a b)) _ x)) (R.heq_identity_comp hP base _ x)
      (R.heq_glueAt (TriangleOn.unitLeft ((pair a b).vertex 0) (𝟙 _) rfl) x)
      (R.left (pair a b) (Fin.zero_le (1 : Fin 2)) x)
  right {a b} x := by
    rw [← Category.assoc, ← whiskerLeft_comp]
    exact right_congr (eq_of_heq (R.pr_edge_obj (degen b ≫ (pair a b).vertex 1) _ x))
      (eq_of_heq (R.pr_edge_obj (𝟙 (pair a b)) _ x)) (R.heq_identity_comp hP base _ x)
      (R.heq_glueAt (TriangleOn.unitRight (𝟙 _) ((pair a b).vertex 1) rfl) x)
      (R.right (pair a b) (Fin.zero_le (1 : Fin 2)) x)

section Pull

/-- Comparisons at equal simplices are equal. -/
theorem glue_congr {s : LabelledSimplex O} {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    {T T' : level P s} (h : T = T') : (R.glue s ij jk T).hom ≍ (R.glue s ij jk T').hom := by
  subst h
  rfl

/-- Comparisons of identities at equal simplices are equal. -/
theorem unit_congr {s : LabelledSimplex O} (i : Fin (s.len + 1)) {T T' : level P s} (h : T = T') :
    (R.unit s i T).hom ≍ (R.unit s i T').hom := by
  subst h
  rfl

variable {P' : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (σ : ∀ s, level P' s ⥤ level P s)
  (hσ : ∀ {s t : LabelledSimplex O} (e : t ⟶ s), pr P' e ⋙ σ t = σ s ⋙ pr P e)

/-- A reading of another diagram, along functors that commute with restriction. -/
def pull : SimplexReading P' W where
  obj := R.obj
  edge s _ _ ij := σ s ⋙ R.edge s ij
  edge_restrict s _ θ _ _ ij := (congrArg (· ⋙ R.edge _ ij) (hσ (onVertices s θ))).trans
    (congrArg (σ s ⋙ ·) (R.edge_restrict s θ ij))
  glue s _ _ _ ij jk T := R.glue s ij jk ((σ s).obj T)
  glue_natural s _ _ _ ij jk _ _ φ := R.glue_natural s ij jk ((σ s).map φ)
  glue_restrict s _ θ _ _ _ ij jk T :=
    (R.glue_congr ij jk (Functor.congr_obj (hσ (onVertices s θ)) T)).trans
      (R.glue_restrict s θ ij jk _)
  unit s i T := R.unit s i ((σ s).obj T)
  unit_natural s i _ _ φ := R.unit_natural s i ((σ s).map φ)
  unit_restrict s _ θ i T :=
    (R.unit_congr i (Functor.congr_obj (hσ (onVertices s θ)) T)).trans (R.unit_restrict s θ i _)
  assoc s _ _ _ _ ij jk kl _ := R.assoc s ij jk kl _
  left s _ _ ij _ := R.left s ij _
  right s _ _ ij _ := R.right s ij _

end Pull

end SimplexReading

end StatementNotions
