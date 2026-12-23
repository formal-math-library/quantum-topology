/-
Cocycles on simplicial sets.
-/
import Canon.Lemmas.StatementNotions.Tricategory.BicategoryNerve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Tactic.Abel

/-!
# Cocycles on simplicial sets

* `StatementNotions.Cocycle.diagram X`: a simplicial set `X` as a diagram of bicategories without
  morphisms. The nerve of a group `G` gives `G` as a tricategory with one object in Segal form.
* `StatementNotions.Cocycle.face x θ`: the face or degeneracy of a simplex on the vertices `θ 0`, …,
  `θ m`.
* `StatementNotions.Cocycle.three_iff`, `two_iff`, `one_iff`: the cocycle conditions in the degrees
  3, 2 and 1, as equations for the vertices `i ≤ j ≤ …` of any simplex.
* `StatementNotions.Cocycle.three_unit_iff`, `two_unit_iff`, `one_unit_iff`: the conditions on
  degenerate simplices.
-/

universe u a

open CategoryTheory Opposite CobordismLurie Simplicial

namespace StatementNotions.Cocycle

/-- A simplicial set as a diagram of bicategories without morphisms. -/
def diagram (X : SSet.{u}) : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{u, u, u} :=
  Functor.op { obj s := ⦋s.len⦌, map f := f.1 } ⋙ X ⋙ typeToCat ⋙ locallyDiscrete

variable {X : SSet.{u}} {m n : ℕ} (x : X _⦋n⦌)

/-- There are no morphisms between different simplices. -/
theorem eq_of_hom {s : LabelledSimplex PUnit} {x y : (diagram X).obj (op s)} (g : x ⟶ y) :
    y.as.as = x.as.as :=
  (Discrete.eq_of_hom g.as).symm

/-- The face or degeneracy of a simplex on the vertices `θ 0`, …, `θ m`. -/
def face (θ : Fin (m + 1) →o Fin (n + 1)) : X _⦋m⦌ :=
  X.map (Quiver.Hom.op (SimplexCategory.mkHom θ)) x

theorem face_face {k : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (θ' : Fin (k + 1) →o Fin (m + 1))
    (θ'' : Fin (k + 1) →o Fin (n + 1)) (h : ∀ i, θ (θ' i) = θ'' i) :
    face (face x θ) θ' = face x θ'' := by
  obtain rfl : θ.comp θ' = θ'' := OrderHom.ext _ _ (funext h)
  exact (Functor.map_comp_apply X _ _ x).symm

theorem face_self (θ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ i, θ i = i) : face x θ = x := by
  obtain rfl : θ = OrderHom.id := OrderHom.ext _ _ (funext h)
  exact Functor.map_id_apply X _ x

theorem δ_face (θ : Fin (m + 2) →o Fin (n + 1)) (θ' : Fin (m + 1) →o Fin (n + 1)) (t : Fin (m + 2))
    (h : ∀ i, θ (t.succAbove i) = θ' i) : X.δ t (face x θ) = face x θ' :=
  face_face x θ (Fin.succAboveOrderEmb t).toOrderHom θ' h

theorem σ_face (θ : Fin (m + 1) →o Fin (n + 1)) (θ' : Fin (m + 2) →o Fin (n + 1)) (t : Fin (m + 1))
    (h : ∀ i, θ (t.predAbove i) = θ' i) : X.σ t (face x θ) = face x θ' :=
  face_face x θ ⟨t.predAbove, Fin.predAbove_right_monotone t⟩ θ' h

section Vertices

variable {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)

/-- The vertex `i`. -/
def one (i : Fin (n + 1)) : Fin 1 →o Fin (n + 1) :=
  ⟨fun _ => i, monotone_const⟩

/-- The vertices `i` and `j`. -/
def two : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], Fin.monotone_iff_le_succ.2 fun 0 => ij⟩

/-- The vertices `i`, `j` and `k`. -/
def three : Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], Fin.monotone_iff_le_succ.2 fun
    | 0 => ij
    | 1 => jk⟩

/-- The vertices `i`, `j`, `k` and `l`. -/
def four : Fin 4 →o Fin (n + 1) :=
  ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun
    | 0 => ij
    | 1 => jk
    | 2 => kl⟩

variable {N : ℕ} (y : X _⦋N⦌) (θ : Fin (n + 1) →o Fin (N + 1))

theorem face_one : face (face y θ) (one i) = face y (one (θ i)) :=
  face_face _ _ _ _ fun _ => rfl

theorem face_two : face (face y θ) (two ij) = face y (two (θ.monotone ij)) :=
  face_face _ _ _ _ fun t => by fin_cases t <;> rfl

theorem face_three :
    face (face y θ) (three ij jk) = face y (three (θ.monotone ij) (θ.monotone jk)) :=
  face_face _ _ _ _ fun t => by fin_cases t <;> rfl

theorem face_four : face (face y θ) (four ij jk kl) =
    face y (four (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)) :=
  face_face _ _ _ _ fun t => by fin_cases t <;> rfl

end Vertices

section One

variable {H : Type a} [Monoid H] {φ : X _⦋1⦌ → H}

theorem one_iff : (∀ x : X _⦋2⦌, φ (X.δ 2 x) * φ (X.δ 0 x) = φ (X.δ 1 x)) ↔
    ∀ {n : ℕ} (x : X _⦋n⦌) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      φ (face x (two ij)) * φ (face x (two jk)) = φ (face x (two (ij.trans jk))) := by
  have key {n : ℕ} (x : X _⦋n⦌) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
      X.δ 2 (face x (three ij jk)) = face x (two ij) ∧
        X.δ 0 (face x (three ij jk)) = face x (two jk) ∧
        X.δ 1 (face x (three ij jk)) = face x (two (ij.trans jk)) :=
    ⟨δ_face _ _ _ _ fun t => by fin_cases t <;> rfl,
      δ_face _ _ _ _ fun t => by fin_cases t <;> rfl,
      δ_face _ _ _ _ fun t => by fin_cases t <;> rfl⟩
  constructor
  · intro h n x i j k ij jk
    obtain ⟨h₂, h₀, h₁⟩ := key x ij jk
    rw [← h₂, ← h₀, ← h₁, h]
  · intro h x
    have := key x (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    rw [face_self x _ fun t => by fin_cases t <;> rfl] at this
    rw [this.1, this.2.1, this.2.2, h]

theorem one_unit_iff : (∀ x : X _⦋0⦌, φ (X.σ 0 x) = 1) ↔
    ∀ {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)), φ (face x (two (le_refl i))) = 1 := by
  have key {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
      X.σ 0 (face x (one i)) = face x (two (le_refl i)) :=
    σ_face _ _ _ _ fun t => by fin_cases t <;> rfl
  constructor
  · intro h n x i
    rw [← key, h]
  · intro h x
    have := key x 0
    rw [face_self x _ fun t => (Fin.fin_one_eq_zero t).symm] at this
    rw [this, h]

end One

variable {A : Type a} [AddCommGroup A]

section Two

variable {φ : X _⦋2⦌ → A} {e : X _⦋0⦌ → A}

theorem two_iff : (∀ x : X _⦋3⦌, ∑ t : Fin 4, (-1) ^ (t : ℕ) • φ (X.δ t x) = 0) ↔
    ∀ {n : ℕ} (x : X _⦋n⦌) {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l),
      φ (face x (three jk kl)) + φ (face x (three ij (jk.trans kl))) =
        φ (face x (three ij jk)) + φ (face x (three (ij.trans jk) kl)) := by
  have key {n : ℕ} (x : X _⦋n⦌) {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
      ∑ t : Fin 4, (-1) ^ (t : ℕ) • φ (X.δ t (face x (four ij jk kl))) = 0 ↔
        φ (face x (three jk kl)) + φ (face x (three ij (jk.trans kl))) =
          φ (face x (three ij jk)) + φ (face x (three (ij.trans jk) kl)) := by
    rw [Fin.sum_univ_four, δ_face x _ (three jk kl) 0 fun t => by fin_cases t <;> rfl,
      δ_face x _ (three (ij.trans jk) kl) 1 fun t => by fin_cases t <;> rfl,
      δ_face x _ (three ij (jk.trans kl)) 2 fun t => by fin_cases t <;> rfl,
      δ_face x _ (three ij jk) 3 fun t => by fin_cases t <;> rfl, ← sub_eq_zero (b := _ + _)]
    refine iff_of_eq (congrArg (· = 0) ?_)
    simp
    abel
  constructor
  · intro h n x i j k l ij jk kl
    exact (key x ij jk kl).1 (h _)
  · intro h x
    have := (key x (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)).2
      (h x _ _ _)
    rwa [face_self x _ fun t => by fin_cases t <;> rfl] at this

theorem two_unit_iff :
    (∀ x : X _⦋1⦌, e (X.δ 1 x) + φ (X.σ 0 x) = 0 ∧ e (X.δ 0 x) + φ (X.σ 1 x) = 0) ↔
      ∀ {n : ℕ} (x : X _⦋n⦌) {i j : Fin (n + 1)} (ij : i ≤ j),
        e (face x (one i)) + φ (face x (three (le_refl i) ij)) = 0 ∧
          e (face x (one j)) + φ (face x (three ij (le_refl j))) = 0 := by
  have key {n : ℕ} (x : X _⦋n⦌) {i j : Fin (n + 1)} (ij : i ≤ j) :
      (X.δ 1 (face x (two ij)) = face x (one i) ∧
        X.σ 0 (face x (two ij)) = face x (three (le_refl i) ij)) ∧
      X.δ 0 (face x (two ij)) = face x (one j) ∧
        X.σ 1 (face x (two ij)) = face x (three ij (le_refl j)) :=
    ⟨⟨δ_face _ _ _ _ fun t => by fin_cases t; rfl,
      σ_face _ _ _ _ fun t => by fin_cases t <;> rfl⟩,
      δ_face _ _ _ _ fun t => by fin_cases t; rfl,
      σ_face _ _ _ _ fun t => by fin_cases t <;> rfl⟩
  constructor
  · intro h n x i j ij
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := key x ij
    rw [← h₀, ← h₁, ← h₂, ← h₃]
    exact h _
  · intro h x
    have := key x (i := 0) (j := 1) (by decide)
    rw [face_self x _ fun t => by fin_cases t <;> rfl] at this
    rw [this.1.1, this.1.2, this.2.1, this.2.2]
    exact h x _

end Two

section Three

variable {φ : X _⦋3⦌ → A} {γ δ : X _⦋1⦌ → A}

theorem three_iff : (∀ x : X _⦋4⦌, ∑ t : Fin 5, (-1) ^ (t : ℕ) • φ (X.δ t x) = 0) ↔
    ∀ {n : ℕ} (x : X _⦋n⦌) {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
      (lm : l ≤ m), φ (face x (four jk kl lm)) + φ (face x (four ij (jk.trans kl) lm)) +
        φ (face x (four ij jk kl)) =
      φ (face x (four ij jk (kl.trans lm))) + φ (face x (four (ij.trans jk) kl lm)) := by
  have key {n : ℕ} (x : X _⦋n⦌) {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
      (lm : l ≤ m) (θ : Fin 5 →o Fin (n + 1)) (hθ : ∀ t, θ t = ![i, j, k, l, m] t) :
      ∑ t : Fin 5, (-1) ^ (t : ℕ) • φ (X.δ t (face x θ)) = 0 ↔
        φ (face x (four jk kl lm)) + φ (face x (four ij (jk.trans kl) lm)) +
          φ (face x (four ij jk kl)) =
        φ (face x (four ij jk (kl.trans lm))) + φ (face x (four (ij.trans jk) kl lm)) := by
    rw [Fin.sum_univ_five,
      δ_face x θ (four jk kl lm) 0 fun t => (hθ _).trans (by fin_cases t <;> rfl),
      δ_face x θ (four (ij.trans jk) kl lm) 1 fun t => (hθ _).trans (by fin_cases t <;> rfl),
      δ_face x θ (four ij (jk.trans kl) lm) 2 fun t => (hθ _).trans (by fin_cases t <;> rfl),
      δ_face x θ (four ij jk (kl.trans lm)) 3 fun t => (hθ _).trans (by fin_cases t <;> rfl),
      δ_face x θ (four ij jk kl) 4 fun t => (hθ _).trans (by fin_cases t <;> rfl),
      ← sub_eq_zero (b := _ + _)]
    refine iff_of_eq (congrArg (· = 0) ?_)
    simp
    abel
  constructor
  · intro h n x i j k l m ij jk kl lm
    exact (key x ij jk kl lm ⟨![i, j, k, l, m], Fin.monotone_iff_le_succ.2 fun
      | 0 => ij
      | 1 => jk
      | 2 => kl
      | 3 => lm⟩ fun _ => rfl).1 (h _)
  · intro h x
    have := (key x (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide) (by decide) (by decide)
      (by decide) OrderHom.id fun t => by fin_cases t <;> rfl).2 (h x _ _ _ _)
    rwa [face_self x _ fun _ => rfl] at this

theorem three_unit_iff : (∀ x : X _⦋2⦌, γ (X.δ 0 x) = φ (X.σ 1 x) + δ (X.δ 2 x)) ↔
    ∀ {n : ℕ} (x : X _⦋n⦌) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      γ (face x (two jk)) = φ (face x (four ij (le_refl j) jk)) + δ (face x (two ij)) := by
  have key {n : ℕ} (x : X _⦋n⦌) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
      X.δ 0 (face x (three ij jk)) = face x (two jk) ∧
        X.σ 1 (face x (three ij jk)) = face x (four ij (le_refl j) jk) ∧
        X.δ 2 (face x (three ij jk)) = face x (two ij) :=
    ⟨δ_face _ _ _ _ fun t => by fin_cases t <;> rfl,
      σ_face _ _ _ _ fun t => by fin_cases t <;> rfl,
      δ_face _ _ _ _ fun t => by fin_cases t <;> rfl⟩
  constructor
  · intro h n x i j k ij jk
    obtain ⟨h₀, h₁, h₂⟩ := key x ij jk
    rw [← h₀, ← h₁, ← h₂, h]
  · intro h x
    have := key x (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    rw [face_self x _ fun t => by fin_cases t <;> rfl] at this
    rw [this.1, this.2.1, this.2.2, h]

end Three

end StatementNotions.Cocycle
