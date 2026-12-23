import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

namespace Canon.Models.OrderNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

/-- Two chains in a preorder with the same vertices are equal. -/
theorem composableArrows_ext {γ : Type} [Preorder γ] {n : ℕ} (F G : ComposableArrows γ n)
    (h : ∀ k, F.obj k = G.obj k) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The map of nerves `N(α) × N(β) → N(γ)` induced by a map `f : α → β → γ` of preorders that is
monotone in both variables: a pair of chains goes to the chain of values of `f`. -/
def nerveMap₂ {α β γ : Type} [Preorder α] [Preorder β] [Preorder γ] (f : α → β → γ)
    (hf : ∀ a a' b b', a ≤ a' → b ≤ b' → f a b ≤ f a' b') : nerve α ⊗ nerve β ⟶ nerve γ where
  app n := TypeCat.ofHom fun p : (nerve α).obj n × (nerve β).obj n =>
    (show Monotone fun k => f (p.1.obj k) (p.2.obj k) from fun _ _ h =>
      hf _ _ _ _ (p.1.monotone h) (p.2.monotone h)).functor
  naturality _ _ _ := rfl

/-- On vertices, `nerveMap₂ f` is `f`. -/
theorem nerveMap₂_app_zero {α β γ : Type} [Preorder α] [Preorder β] [Preorder γ]
    (f : α → β → γ) (hf : ∀ a a' b b', a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (x : (nerve α) _⦋0⦌) (y : (nerve β) _⦋0⦌) :
    (((nerveMap₂ f hf).app _ (x, y)) : ComposableArrows γ 0).obj 0 = f (x.obj 0) (y.obj 0) :=
  rfl

/-- The quasi-category `N(P)` of a preorder `P`, as an object of `QCat`. -/
abbrev posetQCat (P : Type) [Preorder P] : QCat.{0} := ⟨nerve P, inferInstance⟩

/-- The addition `N(ℕ) × N(ℕ) → N(ℕ)`. -/
def addNerveNat : nerve ℕ ⊗ nerve ℕ ⟶ nerve ℕ :=
  nerveMap₂ (· + ·) fun _ _ _ _ h h' => Nat.add_le_add h h'

/-- `M(n) = N([n])`, `[n] = {i : ℕ | i ≤ n}`, at the vertex `n` of `N(ℕ)`. -/
abbrev segObj (X : (nerve ℕ) _⦋0⦌) : QCat.{0} := posetQCat {i : ℕ // i ≤ X.obj 0}

/-- An edge of `N(ℕ)` goes up: its source is at most its target. -/
theorem edge_le (s : (nerve ℕ) _⦋1⦌) : ((nerve ℕ).δ 1 s).obj 0 ≤ ((nerve ℕ).δ 0 s).obj 0 :=
  s.monotone (Fin.zero_le 1)

/-- The transport `M(m) → M(n)` along an edge `m → n`: the nerve of the inclusion `[m] ⊆ [n]`. -/
def segMap (s : (nerve ℕ) _⦋1⦌) : segObj ((nerve ℕ).δ 1 s) ⟶ segObj ((nerve ℕ).δ 0 s) :=
  ObjectProperty.homMk (nerveMap (show Monotone
    (fun i : {i : ℕ // i ≤ ((nerve ℕ).δ 1 s).obj 0} => (⟨i.1, i.2.trans (edge_le s)⟩ :
      {i : ℕ // i ≤ ((nerve ℕ).δ 0 s).obj 0})) from fun _ _ h => h).functor)

/-- The lax structure `β_{m,n} : M(m) × M(n) → M(m + n)`, `(i, j) ↦ i + j`. -/
def segLaxTensor (X Y : (nerve ℕ) _⦋0⦌) :
    (segObj X).obj ⊗ (segObj Y).obj ⟶ (segObj (addNerveNat.app _ (X, Y))).obj :=
  nerveMap₂ (fun i j => (⟨i.1 + j.1, Nat.add_le_add i.2 j.2⟩ :
      {k : ℕ // k ≤ (addNerveNat.app _ (X, Y)).obj 0}))
    fun _ _ _ _ h h' => Nat.add_le_add h h'

/-- `Map(X, Y) = N{i : ℤ | i ≤ Y - X}`. -/
abbrev slackHom (X Y : ℤ) : QCat.{0} := posetQCat {i : ℤ // i ≤ Y - X}

/-- Composition `Map(X, Y) × Map(Y, Z) → Map(X, Z)`, `(i, j) ↦ i + j`. -/
def slackComp (X Y Z : ℤ) : (slackHom X Y).obj ⊗ (slackHom Y Z).obj ⟶ (slackHom X Z).obj :=
  nerveMap₂ (fun (i : {i : ℤ // i ≤ Y - X}) (j : {j : ℤ // j ≤ Z - Y}) =>
      (⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩ : {k : ℤ // k ≤ Z - X}))
    fun _ _ _ _ h h' => Int.add_le_add h h'

/-- The tensor product `Map(X, Y) × Map(X', Y') → Map(X + X', Y + Y')`, `(i, i') ↦ i + i'`. -/
def slackTensorHom (X Y X' Y' : ℤ) :
    (slackHom X Y).obj ⊗ (slackHom X' Y').obj ⟶ (slackHom (X + X') (Y + Y')).obj :=
  nerveMap₂ (fun (i : {i : ℤ // i ≤ Y - X}) (j : {j : ℤ // j ≤ Y' - X'}) =>
      (⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩ : {k : ℤ // k ≤ Y + Y' - (X + X')}))
    fun _ _ _ _ h h' => Int.add_le_add h h'

/-- The 1-morphism `1 → 1 ⊗ 1`: the vertex `0` of `Map(0, 0 + 0)`. -/
def slackUnitTensor : (slackHom 0 (0 + 0)).obj _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨0, by simp⟩ : {i : ℤ // i ≤ 0 + 0 - 0})

/-- The addition `N(ℤ) × N(ℤ) → N(ℤ)`. -/
def addNerveInt : nerve ℤ ⊗ nerve ℤ ⟶ nerve ℤ :=
  nerveMap₂ (· + ·) fun _ _ _ _ h h' => Int.add_le_add h h'

/-- `F(s)` for an edge `s : X → Y` of `N(ℤ)`: the vertex `0` of `Map(X, Y)` (`0 ≤ Y - X`). -/
def slackEdge (s : (nerve ℤ) _⦋1⦌) :
    (slackHom ((nerve ℤ).δ 1 s |>.obj 0) ((nerve ℤ).δ 0 s |>.obj 0)).obj _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨0, by
    have : s.obj 0 ≤ s.obj 1 := s.monotone (Fin.zero_le 1)
    change (0 : ℤ) ≤ s.obj 1 - s.obj 0
    omega⟩

/-- The monoidal structure `F X ⊗ F Y → F(X ⊗ Y)` of `F`: the vertex `0` of
`Map(X + Y, X + Y)`. -/
def slackMonoidal (X Y : (nerve ℤ) _⦋0⦌) :
    (slackHom (X.obj 0 + Y.obj 0) ((addNerveInt.app _ (X, Y)).obj 0)).obj _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨0, by change (0 : ℤ) ≤ X.obj 0 + Y.obj 0 - (X.obj 0 + Y.obj 0); omega⟩

end Canon.Models.OrderNerve
