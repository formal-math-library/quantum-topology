import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.SingleObj

/-!
# Maps from subcomplexes of simplices to nerves of monoids and of preorders

The nerve `N(M)` of a monoid `M`, seen as a category with one object, has the `n`-tuples of
elements of `M` for `n`-simplices.  A map from a simplicial set `A` to `N(M)` is described here by
its *cocycle*: the element of `M` that it gives to each pair of vertices `a ≤ b` of each simplex
(`SSet.NerveMaps.arrow`), subject to `g b c * g a b = g a c`.  For a subcomplex `A` of `Δ[n]` the
cocycle is a function of two vertices of `Δ[n]`.

A map to the nerve of a preorder `P` is described likewise by its values on vertices.

## Main definitions and results

* `SSet.NerveMaps.cocycleMap`, `SSet.NerveMaps.ofCocycle`, `SSet.NerveMaps.ofProdCocycle`: the
  map to `N(M)` with a given cocycle, from a simplicial set with labelled vertices, from a
  subcomplex of `Δ[n]` and from `Δ[m] × Δ[n]`.
* `SSet.NerveMaps.cocycleOf`: the cocycle of a map from a subcomplex of `Δ[n]` to `N(M)`;
  `SSet.NerveMaps.hom_ext_cocycleOf`: it determines the map.
* `SSet.NerveMaps.square`: the commutative square in `N(M)` with given sides.
* `SSet.NerveMaps.ofVertices`, `SSet.NerveMaps.prodVertexMap`: the maps to `N(P)` with given values
  on vertices; `SSet.NerveMaps.hom_ext_valueOf`: the values determine the map.
* `SSet.NerveMaps.orderSquare`: the commutative square in `N(P)` with given corners.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace NerveMaps

section Vertices

/-- The vertex `a` of a simplex. -/
def vertex {A : SSet.{u}} {X : SimplexCategoryᵒᵖ} (s : A.obj X) (a : Fin (X.unop.len + 1)) :
    A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ X.unop a).op s

/-- The vertex `a` of the image of a simplex `s` under a simplicial operator `θ` is the vertex `θ a`
of `s`. -/
lemma vertex_map {A : SSet.{u}} {X Y : SimplexCategoryᵒᵖ} (θ : X ⟶ Y) (s : A.obj X)
    (a : Fin (Y.unop.len + 1)) : vertex (A.map θ s) a = vertex s (θ.unop.toOrderHom a) := by
  change A.map _ (A.map θ s) = A.map _ s
  rw [← Functor.map_comp_apply]
  rfl

/-- The map `⦋1⦌ ⟶ Y` onto two vertices `a ≤ b`. -/
def pair {Y : SimplexCategory} (a b : Fin (Y.len + 1)) (h : a ≤ b) : ⦋1⦌ ⟶ Y :=
  SimplexCategory.Hom.mk
    { toFun := fun | 0 => a | 1 => b
      monotone' := fun
        | 0, 0, _ | 1, 1, _ => le_rfl
        | 0, 1, _ => h }

variable {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)

/-- The vertex of `Δ[n]` that a vertex of a subcomplex is. -/
def label (x : (A : SSet.{u}) _⦋0⦌) : Fin (n + 1) := stdSimplex.obj₀Equiv x.1

/-- The vertex `a` of a simplex `s` of a subcomplex of `Δ[n]` is the vertex of `Δ[n]` to which the
monotone map of `s` takes `a`. -/
lemma label_vertex {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X)
    (a : Fin (X.unop.len + 1)) : label A (vertex s a) = stdSimplex.asOrderHom s.1 a := rfl

/-- The edge between two vertices of a simplex of `Δ[n]`. -/
lemma map_pair {X : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj X) {a b : Fin (X.unop.len + 1)}
    (hab : a ≤ b) :
    (Δ[n] : SSet.{u}).map (pair a b hab).op s =
      stdSimplex.edge n (stdSimplex.asOrderHom s a) (stdSimplex.asOrderHom s b)
        ((stdSimplex.asOrderHom s).monotone hab) := by
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- The edge between two vertices of a simplex of a subcomplex lies in it. -/
lemma edge_mem {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X) {a b : Fin (X.unop.len + 1)}
    (hab : a ≤ b) :
    stdSimplex.edge n (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b)
      ((stdSimplex.asOrderHom s.1).monotone hab) ∈ A.obj (op ⦋1⦌) := by
  rw [← map_pair s.1 hab]
  exact A.map (pair a b hab).op s.2

/-- The vertices of a simplex of a subcomplex lie in it. -/
lemma vertex_mem {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X) (a : Fin (X.unop.len + 1)) :
    stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom s.1 a) ∈ A.obj (op ⦋0⦌) :=
  A.map (SimplexCategory.const ⦋0⦌ X.unop a).op s.2

/-- The vertices of an edge of `Δ[n]`. -/
lemma range_asOrderHom_edge {i j : Fin (n + 1)} (hij : i ≤ j) :
    Set.range (stdSimplex.asOrderHom (stdSimplex.edge.{u} n i j hij)) = {i, j} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

/-- The vertices of a triangle of `Δ[n]`. -/
lemma range_asOrderHom_triangle {i j l : Fin (n + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
    Set.range (stdSimplex.asOrderHom (stdSimplex.triangle.{u} i j l hij hjl)) = {i, j, l} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

/-- The vertex of a vertex of `Δ[n]`. -/
lemma range_asOrderHom_vertex (i : Fin (n + 1)) :
    Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{u}.symm i)) = {i} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(0 : Fin 1), rfl⟩

/-- The pair of vertices that a vertex of `Δ[m] × Δ[n]` is. -/
def prodLabel {m n : ℕ} (x : (Δ[m] ⊗ Δ[n] : SSet.{u}) _⦋0⦌) : Fin (m + 1) × Fin (n + 1) :=
  (stdSimplex.obj₀Equiv x.1, stdSimplex.obj₀Equiv x.2)

/-- The vertex `a` of a simplex `s` of `Δ[m] × Δ[n]` is the pair of vertices to which the two
monotone maps of `s` take `a`. -/
lemma prodLabel_vertex {m n : ℕ} {X : SimplexCategoryᵒᵖ} (s : (Δ[m] ⊗ Δ[n] : SSet.{u}).obj X)
    (a : Fin (X.unop.len + 1)) :
    prodLabel (vertex s a) = (stdSimplex.asOrderHom s.1 a, stdSimplex.asOrderHom s.2 a) := rfl

end Vertices

section Monoid

variable {M : Type u} [Monoid M]
/-- The element of `M` carried by the arrow from the vertex `a` to the vertex `b ≥ a` of a simplex of
the nerve of `M`. -/
def arrow {X : SimplexCategoryᵒᵖ} (x : (nerve (SingleObj M)).obj X)
    {a b : Fin (X.unop.len + 1)} (h : a ≤ b) : M :=
  x.map (homOfLE h)

/-- The arrow from a vertex to itself in a simplex of the nerve of `M` carries the element `1`. -/
lemma arrow_self {X : SimplexCategoryᵒᵖ} (x : (nerve (SingleObj M)).obj X)
    (a : Fin (X.unop.len + 1)) : arrow x (le_refl a) = 1 :=
  x.map_id a

/-- The arrows of a simplex of the nerve of `M` compose: for vertices `a ≤ b ≤ c` the element from
`b` to `c` times the element from `a` to `b` is the element from `a` to `c`. -/
lemma arrow_mul {X : SimplexCategoryᵒᵖ} (x : (nerve (SingleObj M)).obj X)
    {a b c : Fin (X.unop.len + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    arrow x hbc * arrow x hab = arrow x (hab.trans hbc) :=
  (x.map_comp (homOfLE hab) (homOfLE hbc)).symm

/-- The simplex of the nerve of `M` with prescribed arrows. -/
def simplex {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → M) (h₁ : ∀ a, g a a = 1)
    (h₂ : ∀ a b c, a ≤ b → b ≤ c → g b c * g a b = g a c) : ComposableArrows (SingleObj M) n where
  obj _ := SingleObj.star M
  map {a b} _ := g a b
  map_id a := h₁ a
  map_comp {a b c} f f' := (h₂ a b c (leOfHom f) (leOfHom f')).symm

/-- Simplices of the nerve of `M` with the same arrows are equal. -/
lemma simplex_ext {X : SimplexCategoryᵒᵖ} {x y : (nerve (SingleObj M)).obj X}
    (h : ∀ (a b : Fin (X.unop.len + 1)) (hab : a ≤ b), arrow x hab = arrow y hab) : x = y :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ by
    have e : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
    rw [e]
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact h a b (leOfHom f))

/-- Arrows of a face. -/
lemma arrow_map {X Y : SimplexCategoryᵒᵖ} (θ : X ⟶ Y) (x : (nerve (SingleObj M)).obj X)
    {a b : Fin (Y.unop.len + 1)} (h : a ≤ b) :
    arrow ((nerve (SingleObj M)).map θ x) h = arrow x (θ.unop.toOrderHom.monotone h) := rfl

/-- Maps to the nerve of `M` with the same arrows on all simplices are equal. -/
lemma hom_ext {A : SSet.{u}} {f f' : A ⟶ nerve (SingleObj M)}
    (h : ∀ (X : SimplexCategoryᵒᵖ) (s : A.obj X) (a b : Fin (X.unop.len + 1)) (hab : a ≤ b),
      arrow (f.app X s) hab = arrow (f'.app X s) hab) : f = f' := by
  ext X s
  exact simplex_ext (h X s)

/-- The map to the nerve of `M` whose arrows are the values of `g` on the labels `ℓ` of the
vertices. -/
def cocycleMap {A : SSet.{u}} {V : Type*} (ℓ : A _⦋0⦌ → V) (g : V → V → M)
    (h₁ : ∀ x : A _⦋0⦌, g (ℓ x) (ℓ x) = 1)
    (h₂ : ∀ (X : SimplexCategoryᵒᵖ) (s : A.obj X) (a b c : Fin (X.unop.len + 1)), a ≤ b → b ≤ c →
      g (ℓ (vertex s b)) (ℓ (vertex s c)) * g (ℓ (vertex s a)) (ℓ (vertex s b)) =
        g (ℓ (vertex s a)) (ℓ (vertex s c))) :
    A ⟶ nerve (SingleObj M) where
  app X := ↾fun s ↦ simplex (fun a b ↦ g (ℓ (vertex s a)) (ℓ (vertex s b))) (fun _ ↦ h₁ _) (h₂ X s)
  naturality X Y θ := by
    ext s
    refine simplex_ext fun a b hab ↦ ?_
    change g (ℓ (vertex (A.map θ s) a)) (ℓ (vertex (A.map θ s) b)) =
      g (ℓ (vertex s (θ.unop.toOrderHom a))) (ℓ (vertex s (θ.unop.toOrderHom b)))
    rw [vertex_map, vertex_map]

/-- The arrow from `a` to `b` in the image of a simplex `s` under `cocycleMap ℓ g` carries the value
of `g` on the labels of the vertices `a` and `b` of `s`. -/
lemma arrow_cocycleMap {A : SSet.{u}} {V : Type*} (ℓ : A _⦋0⦌ → V) (g : V → V → M)
    (h₁ : ∀ x : A _⦋0⦌, g (ℓ x) (ℓ x) = 1)
    (h₂ : ∀ (X : SimplexCategoryᵒᵖ) (s : A.obj X) (a b c : Fin (X.unop.len + 1)), a ≤ b → b ≤ c →
      g (ℓ (vertex s b)) (ℓ (vertex s c)) * g (ℓ (vertex s a)) (ℓ (vertex s b)) =
        g (ℓ (vertex s a)) (ℓ (vertex s c)))
    {X : SimplexCategoryᵒᵖ} (s : A.obj X) {a b : Fin (X.unop.len + 1)} (hab : a ≤ b) :
    arrow ((cocycleMap ℓ g h₁ h₂).app X s) hab = g (ℓ (vertex s a)) (ℓ (vertex s b)) := rfl

section Subcomplex

variable {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)

/-- The map from a subcomplex of `Δ[n]` to the nerve of `M` whose arrows are the values of `g`
on the vertices. -/
def ofCocycle (g : Fin (n + 1) → Fin (n + 1) → M) (h₁ : ∀ i, g i i = 1)
    (h₂ : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b c : Fin (X.unop.len + 1)),
      a ≤ b → b ≤ c →
        g (stdSimplex.asOrderHom s.1 b) (stdSimplex.asOrderHom s.1 c) *
          g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) =
            g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 c)) :
    (A : SSet.{u}) ⟶ nerve (SingleObj M) :=
  cocycleMap (label A) g (fun _ ↦ h₁ _) h₂

/-- The arrow from `a` to `b` in the image of a simplex `s` under `ofCocycle A g` carries the value
of `g` on the vertices of `Δ[n]` to which `s` takes `a` and `b`. -/
lemma arrow_ofCocycle (g : Fin (n + 1) → Fin (n + 1) → M) (h₁ : ∀ i, g i i = 1)
    (h₂ : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b c : Fin (X.unop.len + 1)),
      a ≤ b → b ≤ c →
        g (stdSimplex.asOrderHom s.1 b) (stdSimplex.asOrderHom s.1 c) *
          g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) =
            g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 c))
    {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X) {a b : Fin (X.unop.len + 1)}
    (hab : a ≤ b) :
    arrow ((ofCocycle A g h₁ h₂).app X s) hab =
      g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) := rfl

open Classical in
/-- The arrows of a map from a subcomplex of `Δ[n]` to the nerve of `M`, as a function of two
vertices; it is `1` off the edges of the subcomplex. -/
noncomputable def cocycleOf (f : (A : SSet.{u}) ⟶ nerve (SingleObj M)) (i j : Fin (n + 1)) : M :=
  if h : ∃ hij : i ≤ j, stdSimplex.edge n i j hij ∈ A.obj (op ⦋1⦌) then
    arrow (f.app (op ⦋1⦌) ⟨stdSimplex.edge n i j h.1, h.2⟩) (a := (0 : Fin 2)) (b := (1 : Fin 2))
      (Fin.zero_le _)
  else 1

/-- The arrows of the image of a simplex are the values of the cocycle of the map. -/
lemma arrow_app (f : (A : SSet.{u}) ⟶ nerve (SingleObj M)) {X : SimplexCategoryᵒᵖ}
    (s : (A : SSet.{u}).obj X) {a b : Fin (X.unop.len + 1)} (hab : a ≤ b) :
    arrow (f.app X s) hab =
      cocycleOf A f (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) := by
  have hm := edge_mem A s hab
  rw [cocycleOf, dif_pos ⟨(stdSimplex.asOrderHom s.1).monotone hab, hm⟩]
  have e : (⟨_, hm⟩ : (A : SSet.{u}).obj (op ⦋1⦌)) = (A : SSet.{u}).map (pair a b hab).op s :=
    Subtype.ext (map_pair s.1 hab).symm
  rw [e]
  exact (congrArg (fun x ↦ arrow (X := op ⦋1⦌) x (a := (0 : Fin 2)) (b := (1 : Fin 2))
    (Fin.zero_le _)) (NatTrans.naturality_apply f (pair a b hab).op s)).symm

/-- The cocycle of a map is `1` on the diagonal. -/
lemma cocycleOf_self (f : (A : SSet.{u}) ⟶ nerve (SingleObj M)) (i : Fin (n + 1)) :
    cocycleOf A f i i = 1 := by
  by_cases h : ∃ hij : i ≤ i, stdSimplex.edge n i i hij ∈ A.obj (op ⦋1⦌)
  · exact (arrow_app A f (X := op ⦋1⦌) ⟨_, h.2⟩ (le_refl (0 : Fin 2))).symm.trans
      (arrow_self _ _)
  · rw [cocycleOf, dif_neg h]

/-- The cocycle of a map is multiplicative along the simplices of the subcomplex. -/
lemma cocycleOf_mul_of_simplex (f : (A : SSet.{u}) ⟶ nerve (SingleObj M))
    {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X) {a b c : Fin (X.unop.len + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    cocycleOf A f (stdSimplex.asOrderHom s.1 b) (stdSimplex.asOrderHom s.1 c) *
      cocycleOf A f (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) =
        cocycleOf A f (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 c) := by
  rw [← arrow_app A f s hab, ← arrow_app A f s hbc, ← arrow_app A f s (hab.trans hbc)]
  exact arrow_mul _ hab hbc

/-- The cocycle of a map is multiplicative along the triangles of the subcomplex. -/
lemma cocycleOf_mul (f : (A : SSet.{u}) ⟶ nerve (SingleObj M)) {i j l : Fin (n + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) (h : stdSimplex.triangle i j l hij hjl ∈ A.obj (op ⦋2⦌)) :
    cocycleOf A f j l * cocycleOf A f i j = cocycleOf A f i l :=
  cocycleOf_mul_of_simplex A f (X := op ⦋2⦌) ⟨_, h⟩ (a := (0 : Fin 3)) (b := (1 : Fin 3))
    (c := (2 : Fin 3)) (by decide) (by decide)

/-- The cocycle of the map made from a cocycle is that cocycle, on the edges of the subcomplex. -/
lemma cocycleOf_ofCocycle (g : Fin (n + 1) → Fin (n + 1) → M) (h₁ : ∀ i, g i i = 1)
    (h₂ : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b c : Fin (X.unop.len + 1)),
      a ≤ b → b ≤ c →
        g (stdSimplex.asOrderHom s.1 b) (stdSimplex.asOrderHom s.1 c) *
          g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 b) =
            g (stdSimplex.asOrderHom s.1 a) (stdSimplex.asOrderHom s.1 c))
    {i j : Fin (n + 1)} (hij : i ≤ j) (h : stdSimplex.edge n i j hij ∈ A.obj (op ⦋1⦌)) :
    cocycleOf A (ofCocycle A g h₁ h₂) i j = g i j := by
  rw [cocycleOf, dif_pos ⟨hij, h⟩]
  rfl

/-- Maps from a subcomplex of `Δ[n]` to the nerve of `M` with the same cocycle on its edges are
equal. -/
lemma hom_ext_cocycleOf {f f' : (A : SSet.{u}) ⟶ nerve (SingleObj M)}
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), stdSimplex.edge n i j hij ∈ A.obj (op ⦋1⦌) →
      cocycleOf A f i j = cocycleOf A f' i j) : f = f' :=
  hom_ext fun X s a b hab ↦ by
    rw [arrow_app, arrow_app]
    exact h _ _ _ (edge_mem A s hab)

/-- Restricting a map to a smaller subcomplex does not change its cocycle on the edges of the
smaller one. -/
lemma cocycleOf_homOfLE_comp {A' : (Δ[n] : SSet.{u}).Subcomplex} (hA : A ≤ A')
    (f : (A' : SSet.{u}) ⟶ nerve (SingleObj M)) {i j : Fin (n + 1)} (hij : i ≤ j)
    (h : stdSimplex.edge n i j hij ∈ A.obj (op ⦋1⦌)) :
    cocycleOf A (Subcomplex.homOfLE hA ≫ f) i j = cocycleOf A' f i j := by
  rw [cocycleOf, dif_pos ⟨hij, h⟩, cocycleOf, dif_pos ⟨hij, hA _ h⟩]
  rfl

end Subcomplex

section Prod

variable {m n : ℕ}

/-- The map `Δ[m] × Δ[n] ⟶ N(M)` whose arrows are the values of `g` on the pairs of vertices. -/
def ofProdCocycle (g : Fin (m + 1) × Fin (n + 1) → Fin (m + 1) × Fin (n + 1) → M)
    (h₁ : ∀ x, g x x = 1) (h₂ : ∀ x y z, x ≤ y → y ≤ z → g y z * g x y = g x z) :
    (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve (SingleObj M) :=
  cocycleMap prodLabel g (fun _ ↦ h₁ _) fun _ s _ _ _ hab hbc ↦
    h₂ _ _ _ ⟨(stdSimplex.asOrderHom s.1).monotone hab, (stdSimplex.asOrderHom s.2).monotone hab⟩
      ⟨(stdSimplex.asOrderHom s.1).monotone hbc, (stdSimplex.asOrderHom s.2).monotone hbc⟩

/-- The arrow from `a` to `b` in the image of a simplex `s` under `ofProdCocycle g` carries the
value of `g` on the pairs of vertices to which `s` takes `a` and `b`. -/
lemma arrow_ofProdCocycle (g : Fin (m + 1) × Fin (n + 1) → Fin (m + 1) × Fin (n + 1) → M)
    (h₁ : ∀ x, g x x = 1) (h₂ : ∀ x y z, x ≤ y → y ≤ z → g y z * g x y = g x z)
    {X : SimplexCategoryᵒᵖ} (s : (Δ[m] ⊗ Δ[n] : SSet.{u}).obj X) {a b : Fin (X.unop.len + 1)}
    (hab : a ≤ b) :
    arrow ((ofProdCocycle g h₁ h₂).app X s) hab =
      g (stdSimplex.asOrderHom s.1 a, stdSimplex.asOrderHom s.2 a)
        (stdSimplex.asOrderHom s.1 b, stdSimplex.asOrderHom s.2 b) := rfl

end Prod

section Square

/-- The arrows of a commutative square with sides `u` then `f`, and `f'` then `v`. -/
def squareArrow (u f' f v : M) (x y : Fin 2 × Fin 2) : M :=
  if x = y then 1 else if x = (0, 0) then
    (if y = (1, 0) then u else if y = (0, 1) then f' else f * u)
  else if x = (1, 0) then f else v

/-- The arrows of a commutative square with `f * u = v * f'` compose: for `x ≤ y ≤ z` the arrow from
`y` to `z` times the arrow from `x` to `y` is the arrow from `x` to `z`. -/
lemma squareArrow_mul (u f' f v : M) (h : f * u = v * f') (x y z : Fin 2 × Fin 2)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    squareArrow u f' f v y z * squareArrow u f' f v x y = squareArrow u f' f v x z := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨z₁, z₂⟩ := z
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases z₁ <;>
    fin_cases z₂ <;> try simp [squareArrow, Prod.le_def] at hxy hyz ⊢
  exact h.symm

/-- The commutative square in the nerve of `M` with corners `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)`
and sides `u : (0,0) → (1,0)`, `f : (1,0) → (1,1)`, `f' : (0,0) → (0,1)`, `v : (0,1) → (1,1)`,
where `f * u = v * f'`: a product in `M` is the composite of its right factor followed by its
left factor. -/
def square (u f' f v : M) (h : f * u = v * f') :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve (SingleObj M) :=
  ofProdCocycle (squareArrow u f' f v) (fun _ ↦ if_pos rfl) (squareArrow_mul u f' f v h)

end Square

end Monoid

section Preorder

variable {P : Type u} [Preorder P]

/-- The element of `P` at the vertex `a` of a simplex of the nerve of `P`. -/
def value {X : SimplexCategoryᵒᵖ} (x : (nerve P).obj X) (a : Fin (X.unop.len + 1)) : P := x.obj a

/-- The elements of `P` at the vertices of a simplex of the nerve of `P` increase with the vertex.
-/
lemma value_mono {X : SimplexCategoryᵒᵖ} (x : (nerve P).obj X) {a b : Fin (X.unop.len + 1)}
    (h : a ≤ b) : value x a ≤ value x b :=
  leOfHom (x.map (homOfLE h))

/-- The element at the vertex `a` of the image of a simplex `x` of the nerve of `P` under a
simplicial operator `θ` is the element at the vertex `θ a` of `x`. -/
lemma value_map {X Y : SimplexCategoryᵒᵖ} (θ : X ⟶ Y) (x : (nerve P).obj X)
    (a : Fin (Y.unop.len + 1)) :
    value ((nerve P).map θ x) a = value x (θ.unop.toOrderHom a) := rfl

/-- Simplices of the nerve of a preorder with the same vertices are equal. -/
lemma chain_ext {X : SimplexCategoryᵒᵖ} {x y : (nerve P).obj X}
    (h : ∀ a, value x a = value y a) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Maps to the nerve of a preorder with the same values on the vertices of all simplices are
equal. -/
lemma hom_ext_value {A : SSet.{u}} {f f' : A ⟶ nerve P}
    (h : ∀ (X : SimplexCategoryᵒᵖ) (s : A.obj X) (a : Fin (X.unop.len + 1)),
      value (f.app X s) a = value (f'.app X s) a) : f = f' := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro s
  exact chain_ext (h X s)

/-- The value at a vertex of the image of a simplex is the value of the map at that vertex. -/
lemma value_app {A : SSet.{u}} (f : A ⟶ nerve P) {X : SimplexCategoryᵒᵖ} (s : A.obj X)
    (a : Fin (X.unop.len + 1)) :
    value (f.app X s) a = value (X := op ⦋0⦌) (f.app (op ⦋0⦌) (vertex s a)) (0 : Fin 1) :=
  (congrArg (fun x ↦ value (X := op ⦋0⦌) x (0 : Fin 1))
    (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ X.unop a).op s)).symm

/-- The map to the nerve of `P` whose values are those of `x` on the labels `ℓ` of the
vertices. -/
def vertexMap {A : SSet.{u}} {V : Type*} (ℓ : A _⦋0⦌ → V) (x : V → P)
    (hx : ∀ (X : SimplexCategoryᵒᵖ) (s : A.obj X) (a b : Fin (X.unop.len + 1)), a ≤ b →
      x (ℓ (vertex s a)) ≤ x (ℓ (vertex s b))) : A ⟶ nerve P where
  app X := ↾fun s ↦ (Monotone.functor (f := fun a ↦ x (ℓ (vertex s a))) fun a b h ↦ hx X s a b h)
  naturality X Y θ := by
    apply ConcreteCategory.hom_ext
    intro s
    refine chain_ext (P := P) (X := Y) fun a ↦ ?_
    change x (ℓ (vertex (A.map θ s) a)) = x (ℓ (vertex s (θ.unop.toOrderHom a)))
    rw [vertex_map]

section Subcomplex

variable {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex)

/-- The map from a subcomplex of `Δ[n]` to the nerve of `P` whose values on the vertices are
those of `x`. -/
def ofVertices (x : Fin (n + 1) → P)
    (hx : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b : Fin (X.unop.len + 1)),
      a ≤ b → x (stdSimplex.asOrderHom s.1 a) ≤ x (stdSimplex.asOrderHom s.1 b)) :
    (A : SSet.{u}) ⟶ nerve P :=
  vertexMap (label A) x hx

/-- The element at the vertex `a` of the image of a simplex `s` under `ofVertices A x` is the value
of `x` at the vertex of `Δ[n]` to which `s` takes `a`. -/
lemma value_ofVertices (x : Fin (n + 1) → P)
    (hx : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b : Fin (X.unop.len + 1)),
      a ≤ b → x (stdSimplex.asOrderHom s.1 a) ≤ x (stdSimplex.asOrderHom s.1 b))
    {X : SimplexCategoryᵒᵖ} (s : (A : SSet.{u}).obj X) (a : Fin (X.unop.len + 1)) :
    value ((ofVertices A x hx).app X s) a = x (stdSimplex.asOrderHom s.1 a) := rfl

variable (hA : ∀ i : Fin (n + 1), stdSimplex.obj₀Equiv.symm i ∈ A.obj (op ⦋0⦌))

/-- The values on the vertices of a map to the nerve of `P` from a subcomplex of `Δ[n]` that has
all the vertices. -/
def valueOf (f : (A : SSet.{u}) ⟶ nerve P) (i : Fin (n + 1)) : P :=
  value (P := P) (X := op ⦋0⦌) (f.app (op ⦋0⦌) (⟨_, hA i⟩ : (A : SSet.{u}).obj (op ⦋0⦌)))
    (0 : Fin 1)

/-- For a map `f` to the nerve of `P` from a subcomplex of `Δ[n]` that has all the vertices, the
element at the vertex `a` of the image of a simplex `s` is the value of `f` on the vertex of `Δ[n]`
to which `s` takes `a`. -/
lemma value_app_eq_valueOf (f : (A : SSet.{u}) ⟶ nerve P) {X : SimplexCategoryᵒᵖ}
    (s : (A : SSet.{u}).obj X) (a : Fin (X.unop.len + 1)) :
    value (f.app X s) a = valueOf A hA f (stdSimplex.asOrderHom s.1 a) := by
  rw [value_app]
  have e : vertex s a = (⟨_, hA (stdSimplex.asOrderHom s.1 a)⟩ : (A : SSet.{u}).obj (op ⦋0⦌)) :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  rw [e]
  rfl

/-- The values of a map are monotone along the edges of the subcomplex. -/
lemma valueOf_mono (f : (A : SSet.{u}) ⟶ nerve P) {i j : Fin (n + 1)} (hij : i ≤ j)
    (h : stdSimplex.edge n i j hij ∈ A.obj (op ⦋1⦌)) : valueOf A hA f i ≤ valueOf A hA f j := by
  let s : (A : SSet.{u}).obj (op ⦋1⦌) := ⟨_, h⟩
  exact ((value_app_eq_valueOf A hA f s (0 : Fin 2)).symm.trans_le
    (value_mono (X := op ⦋1⦌) (f.app (op ⦋1⦌) s) (a := (0 : Fin 2)) (b := (1 : Fin 2))
      (Fin.zero_le _))).trans_eq (value_app_eq_valueOf A hA f s (1 : Fin 2))

/-- The values on the vertices of the map `ofVertices A x` are those of `x`. -/
lemma valueOf_ofVertices (x : Fin (n + 1) → P)
    (hx : ∀ (X : SimplexCategoryᵒᵖ) (s : (A : SSet.{u}).obj X) (a b : Fin (X.unop.len + 1)),
      a ≤ b → x (stdSimplex.asOrderHom s.1 a) ≤ x (stdSimplex.asOrderHom s.1 b))
    (i : Fin (n + 1)) : valueOf A hA (ofVertices A x hx) i = x i := rfl

/-- Maps from a subcomplex of `Δ[n]` to the nerve of a preorder with the same values on the
vertices are equal. -/
lemma hom_ext_valueOf {f f' : (A : SSet.{u}) ⟶ nerve P}
    (h : ∀ i, valueOf A hA f i = valueOf A hA f' i) : f = f' :=
  hom_ext_value fun X s a ↦ by
    rw [value_app_eq_valueOf A hA, value_app_eq_valueOf A hA, h]

/-- Restricting a map to a smaller subcomplex does not change its values. -/
lemma valueOf_homOfLE_comp {A' : (Δ[n] : SSet.{u}).Subcomplex} (h : A ≤ A')
    (f : (A' : SSet.{u}) ⟶ nerve P) (i : Fin (n + 1)) :
    valueOf A hA (Subcomplex.homOfLE h ≫ f) i = valueOf A' (fun i ↦ h _ (hA i)) f i := rfl

end Subcomplex

/-- The map `Δ[m] × Δ[n] ⟶ N(P)` whose values on the pairs of vertices are those of `x`. -/
def prodVertexMap {m n : ℕ} (x : Fin (m + 1) × Fin (n + 1) → P) (hx : Monotone x) :
    (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve P :=
  vertexMap prodLabel x fun _ s _ _ h ↦
    hx ⟨(stdSimplex.asOrderHom s.1).monotone h, (stdSimplex.asOrderHom s.2).monotone h⟩

/-- The element at the vertex `a` of the image of a simplex `s` under `prodVertexMap x` is the value
of `x` at the pair of vertices to which `s` takes `a`. -/
lemma value_prodVertexMap {m n : ℕ} (x : Fin (m + 1) × Fin (n + 1) → P) (hx : Monotone x)
    {X : SimplexCategoryᵒᵖ} (s : (Δ[m] ⊗ Δ[n] : SSet.{u}).obj X) (a : Fin (X.unop.len + 1)) :
    value ((prodVertexMap x hx).app X s) a =
      x (stdSimplex.asOrderHom s.1 a, stdSimplex.asOrderHom s.2 a) := rfl

/-- The values on the pairs of vertices of a map `Δ[m] × Δ[n] ⟶ N(P)`. -/
def prodValueOf {m n : ℕ} (σ : (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve P)
    (x : Fin (m + 1) × Fin (n + 1)) : P :=
  value (P := P) (X := op ⦋0⦌) (σ.app (op ⦋0⦌)
    ((stdSimplex.obj₀Equiv.symm x.1, stdSimplex.obj₀Equiv.symm x.2) :
      (Δ[m] ⊗ Δ[n] : SSet.{u}).obj (op ⦋0⦌))) (0 : Fin 1)

/-- For a map `σ` from `Δ[m] × Δ[n]` to the nerve of `P`, the element at the vertex `a` of the image
of a simplex `s` is the value of `σ` on the pair of vertices to which `s` takes `a`. -/
lemma value_app_eq_prodValueOf {m n : ℕ} (σ : (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve P)
    {X : SimplexCategoryᵒᵖ} (s : (Δ[m] ⊗ Δ[n] : SSet.{u}).obj X) (a : Fin (X.unop.len + 1)) :
    value (σ.app X s) a =
      prodValueOf σ (stdSimplex.asOrderHom s.1 a, stdSimplex.asOrderHom s.2 a) := by
  rw [value_app]
  have e : vertex s a = ((stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom s.1 a),
      stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom s.2 a)) :
        (Δ[m] ⊗ Δ[n] : SSet.{u}).obj (op ⦋0⦌)) :=
    Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
      (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  rw [e]
  rfl

/-- The values of a map `Δ[m] × Δ[n] ⟶ N(P)` are monotone. -/
lemma prodValueOf_mono {m n : ℕ} (σ : (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve P) :
    Monotone (prodValueOf σ) := fun x y hxy ↦ by
  let s : (Δ[m] ⊗ Δ[n] : SSet.{u}).obj (op ⦋1⦌) :=
    (stdSimplex.edge m x.1 y.1 hxy.1, stdSimplex.edge n x.2 y.2 hxy.2)
  exact ((value_app_eq_prodValueOf σ s (0 : Fin 2)).symm.trans_le
    (value_mono (X := op ⦋1⦌) (σ.app (op ⦋1⦌) s) (a := (0 : Fin 2)) (b := (1 : Fin 2))
      (Fin.zero_le _))).trans_eq (value_app_eq_prodValueOf σ s (1 : Fin 2))

/-- The values on the pairs of vertices of the map `prodVertexMap x` are those of `x`. -/
lemma prodValueOf_prodVertexMap {m n : ℕ} (x : Fin (m + 1) × Fin (n + 1) → P) (hx : Monotone x)
    (y : Fin (m + 1) × Fin (n + 1)) : prodValueOf (prodVertexMap x hx) y = x y := rfl

/-- Maps `Δ[m] × Δ[n] ⟶ N(P)` with the same values on the pairs of vertices are equal. -/
lemma hom_ext_prodValueOf {m n : ℕ} {σ τ : (Δ[m] ⊗ Δ[n] : SSet.{u}) ⟶ nerve P}
    (h : ∀ x, prodValueOf σ x = prodValueOf τ x) : σ = τ :=
  hom_ext_value fun X s a ↦ by
    rw [value_app_eq_prodValueOf, value_app_eq_prodValueOf, h]

section Square

/-- The corners of a commutative square of `P`: `w` at `(0,0)`, `a` at `(1,0)`, `b` at `(0,1)`
and `c` at `(1,1)`. -/
def squareValue (w a b c : P) (x : Fin 2 × Fin 2) : P :=
  if x = (0, 0) then w else if x = (1, 0) then a else if x = (0, 1) then b else c

/-- The corners of a square with `w ≤ a ≤ c` and `w ≤ b ≤ c` form a monotone map on `Fin 2 × Fin 2`.
-/
lemma squareValue_mono {w a b c : P} (hwa : w ≤ a) (hwb : w ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    Monotone (squareValue w a b c) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp [squareValue, Prod.le_def] at hxy ⊢
  all_goals first
    | assumption
    | exact hwa.trans hac

/-- The commutative square in the nerve of `P` with corners `w` at `(0,0)`, `a` at `(1,0)`, `b` at
`(0,1)` and `c` at `(1,1)`, where `w ≤ a ≤ c` and `w ≤ b ≤ c`. -/
def orderSquare (w a b c : P) (hwa : w ≤ a) (hwb : w ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve P :=
  prodVertexMap (squareValue w a b c) (squareValue_mono hwa hwb hac hbc)

/-- The values on the pairs of vertices of the square `orderSquare w a b c` are its corners `w`,
`a`, `b` and `c`. -/
lemma prodValueOf_orderSquare (w a b c : P) (hwa : w ≤ a) (hwb : w ≤ b) (hac : a ≤ c)
    (hbc : b ≤ c) (x : Fin 2 × Fin 2) :
    prodValueOf (orderSquare w a b c hwa hwb hac hbc) x = squareValue w a b c x := rfl

end Square

end Preorder

end NerveMaps

end SSet
