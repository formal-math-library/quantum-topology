import Mathlib.CategoryTheory.Iso

/-!
# Pasting of adjunctions in a calculus of triangles

A calculus of triangles consists of categories of arrows between objects, sets of triangles
exhibiting composites of arrows, horizontal composition of morphisms of arrows along any two
triangles, and tetrahedra, along which horizontal composition is associative. It is an unbiased
form of a bicategory, with a choice of composite in every triangle and in none of the statements.
The triangle identities of two adjunctions give those of their composite.

## Main results

* `Canon.TriangleCalculus.exists_isZigzag_of_isIso`,
  `Canon.TriangleCalculus.isZigzag_pasting`
-/

open CategoryTheory

namespace Canon

/-- Categories of arrows with horizontal composition along triangles, associative along
tetrahedra. A tetrahedron on arrows `p`, `q`, `s` has triangles on `(q, s)`, `(pq, s)`, `(p, qs)`
and `(p, q)`. -/
structure TriangleCalculus where
  /-- The objects. -/
  Obj : Type
  /-- The arrows. -/
  Arr : Obj → Obj → Type
  /-- The morphisms of arrows. -/
  [cat : ∀ x y, Category.{0} (Arr x y)]
  /-- The identity arrow. -/
  unit (x : Obj) : Arr x x
  /-- The triangles. -/
  Tri {x y z : Obj} : Arr x y → Arr y z → Arr x z → Type
  /-- Horizontal composition along two triangles. -/
  hcomp {x y z : Obj} {p p' : Arr x y} {q q' : Arr y z} {r r' : Arr x z} :
    Tri p q r → Tri p' q' r' → (p ⟶ p') → (q ⟶ q') → (r ⟶ r')
  hcomp_id {x y z : Obj} {p : Arr x y} {q : Arr y z} {r : Arr x z} (t : Tri p q r) :
    hcomp t t (𝟙 p) (𝟙 q) = 𝟙 r
  hcomp_comp {x y z : Obj} {p p' p'' : Arr x y} {q q' q'' : Arr y z} {r r' r'' : Arr x z}
    (t : Tri p q r) (t' : Tri p' q' r') (t'' : Tri p'' q'' r'') (φ : p ⟶ p') (ψ : q ⟶ q')
    (φ' : p' ⟶ p'') (ψ' : q' ⟶ q'') :
    hcomp t t' φ ψ ≫ hcomp t' t'' φ' ψ' = hcomp t t'' (φ ≫ φ') (ψ ≫ ψ')
  /-- The degenerate triangle on the left. -/
  left {x y : Obj} (q : Arr x y) : Tri (unit x) q q
  /-- The degenerate triangle on the right. -/
  right {x y : Obj} (p : Arr x y) : Tri p (unit y) p
  left_unit (x : Obj) : left (unit x) = right (unit x)
  hcomp_left {x y : Obj} {q q' : Arr x y} (ψ : q ⟶ q') : hcomp (left q) (left q') (𝟙 _) ψ = ψ
  hcomp_right {x y : Obj} {p p' : Arr x y} (φ : p ⟶ p') :
    hcomp (right p) (right p') φ (𝟙 _) = φ
  /-- The tetrahedra. -/
  IsTetra {x y z w : Obj} {p : Arr x y} {q : Arr y z} {s : Arr z w} {pq : Arr x z} {qs : Arr y w}
    {r : Arr x w} : Tri q s qs → Tri pq s r → Tri p qs r → Tri p q pq → Prop
  assoc {x y z w : Obj} {p p' : Arr x y} {q q' : Arr y z} {s s' : Arr z w} {pq pq' : Arr x z}
    {qs qs' : Arr y w} {r r' : Arr x w} {t₀ : Tri q s qs} {t₁ : Tri pq s r} {t₂ : Tri p qs r}
    {t₃ : Tri p q pq} {t₀' : Tri q' s' qs'} {t₁' : Tri pq' s' r'} {t₂' : Tri p' qs' r'}
    {t₃' : Tri p' q' pq'} :
    IsTetra t₀ t₁ t₂ t₃ → IsTetra t₀' t₁' t₂' t₃' → ∀ (φ : p ⟶ p') (ψ : q ⟶ q') (χ : s ⟶ s'),
      hcomp t₁ t₁' (hcomp t₃ t₃' φ ψ) χ = hcomp t₂ t₂' φ (hcomp t₀ t₀' ψ χ)
  isTetra_left {x y z : Obj} {p : Arr x y} {q : Arr y z} {r : Arr x z} (t : Tri p q r) :
    IsTetra t t (left r) (left p)
  isTetra_middle {x y z : Obj} {p : Arr x y} {q : Arr y z} {r : Arr x z} (t : Tri p q r) :
    IsTetra (left q) t t (right p)
  isTetra_right {x y z : Obj} {p : Arr x y} {q : Arr y z} {r : Arr x z} (t : Tri p q r) :
    IsTetra (right q) (right r) t t
  exists_isTetra {x y z w : Obj} {p : Arr x y} {q : Arr y z} {s : Arr z w} {pq : Arr x z}
    {qs : Arr y w} (t₀ : Tri q s qs) (t₃ : Tri p q pq) :
    ∃ (r : Arr x w) (t₁ : Tri pq s r) (t₂ : Tri p qs r), IsTetra t₀ t₁ t₂ t₃
  exists_extend_left {x₀ x₁ x₂ x₃ x₄ : Obj} {a₀₁ : Arr x₀ x₁} {a₁₂ : Arr x₁ x₂} {a₂₃ : Arr x₂ x₃}
    {a₃₄ : Arr x₃ x₄} {a₀₂ : Arr x₀ x₂} {a₁₃ : Arr x₁ x₃} {a₂₄ : Arr x₂ x₄} {a₁₄ : Arr x₁ x₄}
    {t₂₃₄ : Tri a₂₃ a₃₄ a₂₄} {t₁₃₄ : Tri a₁₃ a₃₄ a₁₄} {t₁₂₄ : Tri a₁₂ a₂₄ a₁₄}
    {t₁₂₃ : Tri a₁₂ a₂₃ a₁₃} (t₀₁₂ : Tri a₀₁ a₁₂ a₀₂) :
    IsTetra t₂₃₄ t₁₃₄ t₁₂₄ t₁₂₃ →
      ∃ (a₀₃ : Arr x₀ x₃) (a₀₄ : Arr x₀ x₄) (t₀₁₃ : Tri a₀₁ a₁₃ a₀₃) (t₀₂₃ : Tri a₀₂ a₂₃ a₀₃)
        (t₀₁₄ : Tri a₀₁ a₁₄ a₀₄) (t₀₂₄ : Tri a₀₂ a₂₄ a₀₄) (t₀₃₄ : Tri a₀₃ a₃₄ a₀₄),
        IsTetra t₁₃₄ t₀₃₄ t₀₁₄ t₀₁₃ ∧ IsTetra t₁₂₄ t₀₂₄ t₀₁₄ t₀₁₂ ∧
          IsTetra t₂₃₄ t₀₃₄ t₀₂₄ t₀₂₃ ∧ IsTetra t₁₂₃ t₀₂₃ t₀₁₃ t₀₁₂
  exists_extend_right {x₀ x₁ x₂ x₃ x₄ : Obj} {a₀₁ : Arr x₀ x₁} {a₁₂ : Arr x₁ x₂}
    {a₂₃ : Arr x₂ x₃} {a₃₄ : Arr x₃ x₄} {a₀₂ : Arr x₀ x₂} {a₁₃ : Arr x₁ x₃} {a₂₄ : Arr x₂ x₄}
    {a₀₃ : Arr x₀ x₃} {t₁₂₃ : Tri a₁₂ a₂₃ a₁₃} {t₀₂₃ : Tri a₀₂ a₂₃ a₀₃}
    {t₀₁₃ : Tri a₀₁ a₁₃ a₀₃} {t₀₁₂ : Tri a₀₁ a₁₂ a₀₂} (t₂₃₄ : Tri a₂₃ a₃₄ a₂₄) :
    IsTetra t₁₂₃ t₀₂₃ t₀₁₃ t₀₁₂ →
      ∃ (a₁₄ : Arr x₁ x₄) (a₀₄ : Arr x₀ x₄) (t₁₃₄ : Tri a₁₃ a₃₄ a₁₄) (t₁₂₄ : Tri a₁₂ a₂₄ a₁₄)
        (t₀₃₄ : Tri a₀₃ a₃₄ a₀₄) (t₀₂₄ : Tri a₀₂ a₂₄ a₀₄) (t₀₁₄ : Tri a₀₁ a₁₄ a₀₄),
        IsTetra t₁₃₄ t₀₃₄ t₀₁₄ t₀₁₃ ∧ IsTetra t₁₂₄ t₀₂₄ t₀₁₄ t₀₁₂ ∧
          IsTetra t₂₃₄ t₀₃₄ t₀₂₄ t₀₂₃ ∧ IsTetra t₂₃₄ t₁₃₄ t₁₂₄ t₁₂₃

namespace TriangleCalculus

instance (A : TriangleCalculus) (x y : A.Obj) : Category.{0} (A.Arr x y) := A.cat x y

variable (A : TriangleCalculus)

/-- The calculus with arrows reversed. -/
@[reducible]
def op : TriangleCalculus where
  Obj := A.Obj
  Arr x y := A.Arr y x
  cat x y := A.cat y x
  unit := A.unit
  Tri p q r := A.Tri q p r
  hcomp t t' φ ψ := A.hcomp t t' ψ φ
  hcomp_id t := A.hcomp_id t
  hcomp_comp t t' t'' φ ψ φ' ψ' := A.hcomp_comp t t' t'' ψ φ ψ' φ'
  left q := A.right q
  right p := A.left p
  left_unit x := (A.left_unit x).symm
  hcomp_left ψ := A.hcomp_right ψ
  hcomp_right φ := A.hcomp_left φ
  IsTetra t₀ t₁ t₂ t₃ := A.IsTetra t₃ t₂ t₁ t₀
  assoc h h' φ ψ χ := (A.assoc h h' χ ψ φ).symm
  isTetra_left t := A.isTetra_right t
  isTetra_middle t := A.isTetra_middle t
  isTetra_right t := A.isTetra_left t
  exists_isTetra t₀ t₃ := by
    obtain ⟨r, t₁, t₂, h⟩ := A.exists_isTetra t₃ t₀
    exact ⟨r, t₂, t₁, h⟩
  exists_extend_left t h := by
    obtain ⟨a, b, t₁, t₂, t₃, t₄, t₅, h₁, h₂, h₃, h₄⟩ := A.exists_extend_right t h
    exact ⟨a, b, t₁, t₂, t₃, t₄, t₅, h₁, h₃, h₂, h₄⟩
  exists_extend_right t h := by
    obtain ⟨a, b, t₁, t₂, t₃, t₄, t₅, h₁, h₂, h₃, h₄⟩ := A.exists_extend_left t h
    exact ⟨a, b, t₁, t₂, t₃, t₄, t₅, h₁, h₃, h₂, h₄⟩

variable {A} {x y z : A.Obj}

/-- A unit and a counit satisfy the triangle identity at the first arrow. -/
def IsZigzag (f : A.Arr x y) (g : A.Arr y x) {b : A.Arr x x} {a : A.Arr y y} (β : A.Tri f g b)
    (α : A.Tri g f a) (u : A.unit x ⟶ b) (v : a ⟶ A.unit y) : Prop :=
  ∃ (e : A.Arr x y) (t₁ : A.Tri b f e) (t₂ : A.Tri f a e), A.IsTetra α t₁ t₂ β ∧
    A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v = 𝟙 f

/-- Morphisms to and from identity arrows commute past each other. -/
theorem hcomp_left_right {b a : A.Arr y y} (u : A.unit y ⟶ b) (v : a ⟶ A.unit y) :
    A.hcomp (A.left a) (A.right b) u v = v ≫ u := by
  have h₁ := A.hcomp_left v
  have h₂ : A.hcomp (A.left (A.unit y)) (A.right b) u (𝟙 _) = u := by
    rw [A.left_unit]; exact A.hcomp_right u
  conv_rhs => rw [← h₁, ← h₂, A.hcomp_comp, Category.id_comp, Category.comp_id]

/-- The value of a triangle identity does not depend on the tetrahedron used. -/
theorem zigzag_eq_zigzag {f : A.Arr x y} {g : A.Arr y x} {b : A.Arr x x} {a : A.Arr y y}
    {β : A.Tri f g b} {α : A.Tri g f a} (u : A.unit x ⟶ b) (v : a ⟶ A.unit y) {e e' : A.Arr x y}
    {t₁ : A.Tri b f e} {t₂ : A.Tri f a e} {t₁' : A.Tri b f e'} {t₂' : A.Tri f a e'}
    (h : A.IsTetra α t₁ t₂ β) (h' : A.IsTetra α t₁' t₂' β) :
    A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v =
      A.hcomp (A.left f) t₁' u (𝟙 f) ≫ A.hcomp t₂' (A.right f) (𝟙 f) v := by
  have key : A.hcomp t₁ t₁' (𝟙 b) (𝟙 f) = A.hcomp t₂ t₂' (𝟙 f) (𝟙 a) := by
    rw [← A.hcomp_id β, A.assoc h h', A.hcomp_id]
  have h₁ : A.hcomp (A.left f) t₁' u (𝟙 f) =
      A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₁ t₁' (𝟙 b) (𝟙 f) := by
    rw [A.hcomp_comp, Category.comp_id, Category.comp_id]
  rw [h₁, key, Category.assoc, A.hcomp_comp, Category.id_comp, Category.id_comp]

/-- A unit and a counit whose two triangle composites are isomorphisms can be changed in the
counit to satisfy both triangle identities. -/
theorem exists_isZigzag_of_isIso {f : A.Arr x y} {g : A.Arr y x} {b : A.Arr x x} {a : A.Arr y y}
    {β : A.Tri f g b} {α : A.Tri g f a} {u : A.unit x ⟶ b} {v : a ⟶ A.unit y} {e : A.Arr x y}
    {t₁ : A.Tri b f e} {t₂ : A.Tri f a e} (hT : A.IsTetra α t₁ t₂ β)
    (h₁ : IsIso (A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v))
    {e' : A.Arr y x} {t₁' : A.Tri a g e'} {t₂' : A.Tri g b e'} (hT' : A.IsTetra β t₁' t₂' α)
    (h₂ : IsIso (A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₁' (A.left g) v (𝟙 g))) :
    ∃ v' : a ⟶ A.unit y, IsZigzag f g β α u v' ∧ IsZigzag (A := A.op) g f β α u v' := by
  let φ := inv (A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v)
  let v' := A.hcomp α α (𝟙 g) φ ≫ v
  have hz : A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₂ (A.right f) (𝟙 f) v' = 𝟙 f := by
    have e₁ : A.hcomp t₂ t₂ (𝟙 f) (A.hcomp α α (𝟙 g) φ) = A.hcomp t₁ t₁ (𝟙 b) φ := by
      rw [← A.assoc hT hT, A.hcomp_id]
    have e₂ : A.hcomp t₂ (A.right f) (𝟙 f) v' =
        A.hcomp t₁ t₁ (𝟙 b) φ ≫ A.hcomp t₂ (A.right f) (𝟙 f) v := by
      rw [← e₁, A.hcomp_comp, Category.id_comp]
    have e₃ : A.hcomp (A.left f) t₁ u (𝟙 f) ≫ A.hcomp t₁ t₁ (𝟙 b) φ =
        φ ≫ A.hcomp (A.left f) t₁ u (𝟙 f) := by
      conv_rhs => rw [← A.hcomp_left φ, A.hcomp_comp, Category.id_comp, Category.comp_id]
      rw [A.hcomp_comp, Category.comp_id, Category.id_comp]
    rw [e₂, ← Category.assoc, e₃, Category.assoc, IsIso.inv_hom_id]
  refine ⟨v', ⟨e, t₁, t₂, hT, hz⟩, e', t₂', t₁', hT', ?_⟩
  change A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₁' (A.left g) v' (𝟙 g) = 𝟙 g
  have inj : ∀ ψ ψ' : g ⟶ g, A.hcomp α α ψ (𝟙 f) ≫ v' = A.hcomp α α ψ' (𝟙 f) ≫ v' → ψ = ψ' := by
    intro ψ ψ' h
    have back : ∀ ψ : g ⟶ g, A.hcomp (A.right g) t₂' (𝟙 g) u ≫
        A.hcomp t₁' (A.left g) (A.hcomp α α ψ (𝟙 f) ≫ v) (𝟙 g) =
          ψ ≫ A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₁' (A.left g) v (𝟙 g) := fun ψ ↦ by
      have e₁ : A.hcomp t₁' t₁' (A.hcomp α α ψ (𝟙 f)) (𝟙 g) = A.hcomp t₂' t₂' ψ (𝟙 b) := by
        rw [A.assoc hT' hT', A.hcomp_id]
      have e₂ : A.hcomp t₁' (A.left g) (A.hcomp α α ψ (𝟙 f) ≫ v) (𝟙 g) =
          A.hcomp t₂' t₂' ψ (𝟙 b) ≫ A.hcomp t₁' (A.left g) v (𝟙 g) := by
        rw [← e₁, A.hcomp_comp, Category.comp_id]
      have e₃ : A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₂' t₂' ψ (𝟙 b) =
          ψ ≫ A.hcomp (A.right g) t₂' (𝟙 g) u := by
        conv_rhs => rw [← A.hcomp_right ψ, A.hcomp_comp, Category.id_comp, Category.comp_id]
        rw [A.hcomp_comp, Category.comp_id, Category.id_comp]
      rw [e₂, ← Category.assoc, e₃, Category.assoc]
    have hG : IsIso (A.hcomp α α (𝟙 g) φ) :=
      ⟨A.hcomp α α (𝟙 g) (inv φ), by
        rw [A.hcomp_comp, Category.id_comp, IsIso.hom_inv_id, A.hcomp_id], by
        rw [A.hcomp_comp, Category.id_comp, IsIso.inv_hom_id, A.hcomp_id]⟩
    have swap : ∀ ψ : g ⟶ g, A.hcomp α α ψ (𝟙 f) ≫ v' =
        A.hcomp α α (𝟙 g) φ ≫ A.hcomp α α ψ (𝟙 f) ≫ v := fun ψ ↦ by
      simp only [v', ← Category.assoc, A.hcomp_comp, Category.id_comp, Category.comp_id]
    rw [swap, swap, cancel_epi] at h
    exact (cancel_mono _).1 ((back ψ).symm.trans
      ((congrArg (fun q ↦ A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₁' (A.left g) q (𝟙 g))
        h).trans (back ψ')))
  refine inj _ _ ?_
  obtain ⟨e₂, r, t₀₁₃, t₀₂₃, t₀₁₄, t₀₂₄, t₀₃₄, h₀₁₃₄, h₀₁₂₄, h₀₂₃₄, h₀₁₂₃⟩ :=
    A.exists_extend_left α hT
  have hop : A.hcomp (A.right g) t₂' (𝟙 g) u ≫ A.hcomp t₁' (A.left g) v' (𝟙 g) =
      A.hcomp (A.right g) t₀₁₃ (𝟙 g) u ≫ A.hcomp t₀₂₃ (A.left g) v' (𝟙 g) :=
    zigzag_eq_zigzag (A := A.op) (β := β) (α := α) u v' hT' h₀₁₂₃
  have p₁ : A.hcomp α t₀₃₄ (A.hcomp (A.right g) t₀₁₃ (𝟙 g) u) (𝟙 f) =
      A.hcomp α t₀₁₄ (𝟙 g) (A.hcomp (A.left f) t₁ u (𝟙 f)) :=
    A.assoc (A.isTetra_middle α) h₀₁₃₄ _ _ _
  have p₂ : A.hcomp t₀₃₄ α (A.hcomp t₀₂₃ (A.left g) v' (𝟙 g)) (𝟙 f) =
      A.hcomp t₀₂₄ (A.left a) v' (𝟙 a) := by
    rw [A.assoc h₀₂₃₄ (A.isTetra_left α), A.hcomp_id]
  have p₃ : A.hcomp t₀₂₄ (A.right a) (𝟙 a) v' =
      A.hcomp t₀₁₄ α (𝟙 g) (A.hcomp t₂ (A.right f) (𝟙 f) v') := by
    rw [← A.assoc h₀₁₂₄ (A.isTetra_right α), A.hcomp_id]
  have p₄ : A.hcomp t₀₂₄ (A.left a) v' (𝟙 a) ≫ v' = A.hcomp t₀₂₄ (A.right a) (𝟙 a) v' ≫ v' := by
    conv_lhs => arg 2; rw [← A.hcomp_left v']
    conv_rhs => arg 2; rw [← A.hcomp_right v']
    simp only [A.hcomp_comp, Category.id_comp, Category.comp_id, A.left_unit]
  have split : A.hcomp α α (A.hcomp (A.right g) t₀₁₃ (𝟙 g) u ≫
        A.hcomp t₀₂₃ (A.left g) v' (𝟙 g)) (𝟙 f) =
      A.hcomp α t₀₃₄ (A.hcomp (A.right g) t₀₁₃ (𝟙 g) u) (𝟙 f) ≫
        A.hcomp t₀₃₄ α (A.hcomp t₀₂₃ (A.left g) v' (𝟙 g)) (𝟙 f) := by
    rw [A.hcomp_comp α t₀₃₄ α, Category.id_comp]
  rw [hop, A.hcomp_id, Category.id_comp, split, Category.assoc, p₁, p₂, p₄, p₃,
    ← Category.assoc, A.hcomp_comp, Category.id_comp, hz, A.hcomp_id, Category.id_comp]

/-- The triangle identity of a composite: the triangles given are those of a polygon with edges
`f f' g' g f f'`. -/
theorem isZigzag_pasting {f : A.Arr x y} {g : A.Arr y x} {b : A.Arr x x} {a : A.Arr y y}
    {β : A.Tri f g b} {α : A.Tri g f a} {u : A.unit x ⟶ b} {v : a ⟶ A.unit y}
    (H : IsZigzag f g β α u v) {f' : A.Arr y z} {g' : A.Arr z y} {b' : A.Arr y y}
    {a' : A.Arr z z} {β' : A.Tri f' g' b'} {α' : A.Tri g' f' a'} {u' : A.unit y ⟶ b'}
    {v' : a' ⟶ A.unit z} (H' : IsZigzag f' g' β' α' u' v') {h : A.Arr x z}
    {k : A.Arr z x} {σ : A.Tri f f' h} {c : A.Arr y x} {c' : A.Arr z y} {d : A.Arr y y}
    {e : A.Arr x y} {l : A.Arr x z} {b'' : A.Arr x x} {a'' : A.Arr z z}
    {β'' : A.Tri h k b''} {α'' : A.Tri k h a''}
    {t₁₃₄ : A.Tri b' g c} {t₀₁₄ : A.Tri f c b''} {t₀₄₆ : A.Tri b'' h l} {t₁₄₅ : A.Tri c f d}
    {t₀₄₅ : A.Tri b'' f e} {t₀₁₅ : A.Tri f d e} {t₀₅₆ : A.Tri e f' l} {t₁₃₅ : A.Tri b' a d}
    {t₂₃₅ : A.Tri g' a c'} {t₂₅₆ : A.Tri c' f' a''} {t₀₂₅ : A.Tri h c' e}
    {t₁₂₅ : A.Tri f' c' d} {t₀₂₆ : A.Tri h a'' l}
    (h₀₄₅₆ : A.IsTetra σ t₀₅₆ t₀₄₆ t₀₄₅) (h₀₁₄₅ : A.IsTetra t₁₄₅ t₀₄₅ t₀₁₅ t₀₁₄)
    (h₁₃₄₅ : A.IsTetra α t₁₄₅ t₁₃₅ t₁₃₄) (h₀₂₅₆ : A.IsTetra t₂₅₆ t₀₅₆ t₀₂₆ t₀₂₅)
    (h₀₁₂₅ : A.IsTetra t₁₂₅ t₀₂₅ t₀₁₅ σ) (h₁₂₃₅ : A.IsTetra t₂₃₅ t₁₃₅ t₁₂₅ β')
    (h₀₂₄₆ : A.IsTetra α'' t₀₄₆ t₀₂₆ β'') :
    IsZigzag h k β'' α''
      (u ≫ A.hcomp β t₀₁₄ (𝟙 f) (A.hcomp (A.left g) t₁₃₄ u' (𝟙 g)))
      (A.hcomp t₂₅₆ α' (A.hcomp t₂₃₅ (A.right g') (𝟙 g') v) (𝟙 f') ≫ v') := by
  obtain ⟨e₁, T₁, T₂, hT, hW⟩ := H
  obtain ⟨e₂, T₁', T₂', hT', hW'⟩ := H'
  obtain ⟨j, s₀₃₄, s₀₂₄, hS⟩ := A.exists_isTetra σ T₁
  obtain ⟨i', j', r₀₁₃, r₀₂₃, r₀₁₄, r₀₂₄, r₀₃₄, hR₀₁₃₄, hR₀₁₂₄, hR₀₂₃₄, hR₀₁₂₃⟩ :=
    A.exists_extend_left σ hT'
  refine ⟨l, t₀₄₆, t₀₂₆, h₀₂₄₆, ?_⟩
  have A₁ : A.hcomp (A.left h) s₀₂₄ u (𝟙 h) =
      A.hcomp σ s₀₃₄ (A.hcomp (A.left f) T₁ u (𝟙 f)) (𝟙 f') := by
    rw [A.assoc (A.isTetra_left σ) hS, A.hcomp_id]
  have A₂ : A.hcomp s₀₂₄ t₀₄₆ (A.hcomp β t₀₁₄ (𝟙 f) (A.hcomp (A.left g) t₁₃₄ u' (𝟙 g))) (𝟙 h) =
      A.hcomp s₀₃₄ t₀₅₆ (A.hcomp T₂ t₀₁₅ (𝟙 f) (A.hcomp (A.left a) t₁₃₅ u' (𝟙 a))) (𝟙 f') := by
    rw [← A.hcomp_id σ, ← A.assoc hS h₀₄₅₆, A.assoc hT h₀₁₄₅,
      A.assoc (A.isTetra_left α) h₁₃₄₅, A.hcomp_id]
  have B₁ : A.hcomp r₀₂₄ (A.right h) (𝟙 h) v' =
      A.hcomp r₀₁₄ σ (𝟙 f) (A.hcomp T₂' (A.right f') (𝟙 f') v') := by
    rw [← A.assoc hR₀₁₂₄ (A.isTetra_right σ), A.hcomp_id]
  have B₂ : A.hcomp t₀₂₆ r₀₂₄ (𝟙 h) (A.hcomp t₂₅₆ α' (A.hcomp t₂₃₅ (A.right g') (𝟙 g') v)
      (𝟙 f')) = A.hcomp t₀₅₆ r₀₃₄ (A.hcomp t₀₁₅ r₀₁₃ (𝟙 f)
        (A.hcomp t₁₃₅ (A.right b') (𝟙 b') v)) (𝟙 f') := by
    rw [← A.assoc h₀₂₅₆ hR₀₂₃₄]
    conv_lhs => rw [← A.hcomp_id σ]
    rw [A.assoc h₀₁₂₅ hR₀₁₂₃, ← A.assoc h₁₂₃₅ (A.isTetra_right β'), A.hcomp_id]
  calc _ = (A.hcomp (A.left h) s₀₂₄ u (𝟙 h) ≫ A.hcomp s₀₂₄ t₀₄₆
          (A.hcomp β t₀₁₄ (𝟙 f) (A.hcomp (A.left g) t₁₃₄ u' (𝟙 g))) (𝟙 h)) ≫
        (A.hcomp t₀₂₆ r₀₂₄ (𝟙 h) (A.hcomp t₂₅₆ α' (A.hcomp t₂₃₅ (A.right g') (𝟙 g') v) (𝟙 f')) ≫
          A.hcomp r₀₂₄ (A.right h) (𝟙 h) v') := by
        simp only [A.hcomp_comp, Category.id_comp]
    _ = (A.hcomp σ s₀₃₄ (A.hcomp (A.left f) T₁ u (𝟙 f)) (𝟙 f') ≫
          A.hcomp s₀₃₄ σ (A.hcomp T₂ (A.right f) (𝟙 f) v) (𝟙 f')) ≫
        (A.hcomp σ r₀₃₄ (A.hcomp (A.right f) r₀₁₃ (𝟙 f) u') (𝟙 f') ≫
          A.hcomp r₀₁₄ σ (𝟙 f) (A.hcomp T₂' (A.right f') (𝟙 f') v')) := by
        have key : A.hcomp s₀₃₄ t₀₅₆ (A.hcomp T₂ t₀₁₅ (𝟙 f)
              (A.hcomp (A.left a) t₁₃₅ u' (𝟙 a))) (𝟙 f') ≫
            A.hcomp t₀₅₆ r₀₃₄ (A.hcomp t₀₁₅ r₀₁₃ (𝟙 f)
              (A.hcomp t₁₃₅ (A.right b') (𝟙 b') v)) (𝟙 f') =
            A.hcomp s₀₃₄ σ (A.hcomp T₂ (A.right f) (𝟙 f) v) (𝟙 f') ≫
              A.hcomp σ r₀₃₄ (A.hcomp (A.right f) r₀₁₃ (𝟙 f) u') (𝟙 f') := by
          simp only [A.hcomp_comp, Category.id_comp, Category.comp_id, hcomp_left_right]
        rw [A₁, A₂, B₁, B₂]
        simp only [Category.assoc]
        rw [← Category.assoc (A.hcomp s₀₃₄ t₀₅₆ _ _), key, Category.assoc]
    _ = 𝟙 h := by
        rw [A.assoc (A.isTetra_middle σ) hR₀₁₃₄]
        simp only [A.hcomp_comp, Category.id_comp, hW, hW', A.hcomp_id]

/-- The unit of a composite in the reversed calculus is that in the calculus. -/
theorem unit_pasting_eq {f : A.Arr x y} {g : A.Arr y x} {b b'' : A.Arr x x} {b' : A.Arr y y}
    {c : A.Arr y x} {c₀ : A.Arr x y} {β : A.Tri f g b} {t₁₃₄ : A.Tri b' g c}
    {t₀₁₄ : A.Tri f c b''} {t₀₁₃ : A.Tri f b' c₀} {t₀₃₄ : A.Tri c₀ g b''}
    (h : A.IsTetra t₁₃₄ t₀₃₄ t₀₁₄ t₀₁₃) (u' : A.unit y ⟶ b') :
    A.hcomp β t₀₁₄ (𝟙 f) (A.hcomp (A.left g) t₁₃₄ u' (𝟙 g)) =
      A.hcomp β t₀₃₄ (A.hcomp (A.right f) t₀₁₃ (𝟙 f) u') (𝟙 g) :=
  (A.assoc (A.isTetra_middle β) h _ _ _).symm

/-- The counit of a composite in the reversed calculus is that in the calculus. -/
theorem counit_pasting_eq {f' : A.Arr y z} {g' : A.Arr z y} {a' a'' : A.Arr z z}
    {a : A.Arr y y} {c' : A.Arr z y} {c₁ : A.Arr y z} {α' : A.Tri g' f' a'}
    {t₂₃₅ : A.Tri g' a c'} {t₂₅₆ : A.Tri c' f' a''} {t₃₅₆ : A.Tri a f' c₁}
    {t₂₃₆ : A.Tri g' c₁ a''} (h : A.IsTetra t₃₅₆ t₂₅₆ t₂₃₆ t₂₃₅) (v : a ⟶ A.unit y) :
    A.hcomp t₂₅₆ α' (A.hcomp t₂₃₅ (A.right g') (𝟙 g') v) (𝟙 f') =
      A.hcomp t₂₃₆ α' (𝟙 g') (A.hcomp t₃₅₆ (A.left f') v (𝟙 f')) :=
  A.assoc h (A.isTetra_middle α') _ _ _

end TriangleCalculus

end Canon
