/-
Oriented simplicial sets of classes of families.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedPairing
import Mathlib.Logic.Small.Basic

/-!
# Classes of families over simplices

The singular simplices of a moduli space are the isomorphism classes of families over simplices, and
two moduli spaces are paired by a relation between families that determines a family up to
isomorphism.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.ofFamilies`: the classes of families.
* `StatementNotions.OpenModuli.OrientedPairing.ofRelation`: the pairing given by a relation.
-/

open CategoryTheory Simplicial

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

/-- The oriented simplicial set of the isomorphism classes of the families `F n` over the simplices
of dimension `n`, which can be pulled back and reversed and have a degree. -/
def OrientedSimplicialSet.ofFamilies {F : ℕ → Type v} (iso : ∀ n, Setoid (F n))
    [∀ n, Small.{u} (Quotient (iso n))]
    (pull : ∀ {Δ Δ' : SimplexCategory}, (Δ ⟶ Δ') → F Δ'.len → F Δ.len)
    (reverse : ∀ {n}, F n → F n) (degree : ∀ {n}, F n → ℤ)
    (pull_iso : ∀ {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') {x y : F Δ'.len},
      iso _ x y → iso _ (pull θ x) (pull θ y))
    (pull_id : ∀ {Δ : SimplexCategory} (x : F Δ.len), iso _ (pull (𝟙 Δ) x) x)
    (pull_comp : ∀ {Δ Δ' Δ'' : SimplexCategory} (θ : Δ ⟶ Δ') (η : Δ' ⟶ Δ'') (x : F Δ''.len),
      iso _ (pull (θ ≫ η) x) (pull θ (pull η x)))
    (reverse_iso : ∀ {n} {x y : F n}, iso n x y → iso n (reverse x) (reverse y))
    (reverse_reverse : ∀ {n} (x : F n), iso n (reverse (reverse x)) x)
    (pull_reverse : ∀ {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') (x : F Δ'.len),
      iso _ (pull θ (reverse x)) (reverse (pull θ x)))
    (degree_iso : ∀ {n} {x y : F n}, iso n x y → degree x = degree y)
    (degree_reverse : ∀ {n} (x : F n), degree (reverse x) = degree x)
    (degree_pull : ∀ {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') (x : F Δ'.len),
      degree (pull θ x) = degree x) : OrientedSimplicialSet.{u} where
  simplices :=
    { obj Δ := Shrink.{u} (Quotient (iso Δ.unop.len))
      map θ := ↾fun x => equivShrink _ (Quotient.map (pull θ.unop) (fun _ _ => pull_iso θ.unop)
        ((equivShrink _).symm x))
      map_id Δ := by
        ext x
        obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
        induction x using Quotient.inductionOn with
        | h x => simpa using Quotient.sound (pull_id x)
      map_comp θ η := by
        ext x
        obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
        induction x using Quotient.inductionOn with
        | h x => simpa using Quotient.sound (pull_comp η.unop θ.unop x) }
  reverse x := equivShrink _ (Quotient.map reverse (fun _ _ => reverse_iso) ((equivShrink _).symm x))
  degree x := Quotient.lift degree (fun _ _ => degree_iso) ((equivShrink _).symm x)
  reverse_reverse x := by
    obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
    induction x using Quotient.inductionOn with
    | h x => simpa using Quotient.sound (reverse_reverse x)
  map_reverse θ x := by
    obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
    induction x using Quotient.inductionOn with
    | h x => simpa using Quotient.sound (pull_reverse θ x)
  degree_reverse x := by
    obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
    induction x using Quotient.inductionOn with
    | h x => simpa using degree_reverse x
  degree_map θ x := by
    obtain ⟨x, rfl⟩ := (equivShrink _).surjective x
    induction x using Quotient.inductionOn with
    | h x => simpa using degree_pull θ x

/-- The pairing of oriented simplicial sets that a relation gives: the simplices `x` and `y` are
paired to the one simplex `z` with `R n x y z`. -/
def OrientedPairing.ofRelation {X Y Z : OrientedSimplicialSet.{u}}
    (R : ∀ n : ℕ, X.simplices _⦋n⦌ → Y.simplices _⦋n⦌ → Z.simplices _⦋n⦌ → Prop)
    (existsUnique : ∀ n x y, ∃! z, R n x y z)
    (map : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {x y z}, R n x y z →
      R m (X.simplices.map θ.op x) (Y.simplices.map θ.op y) (Z.simplices.map θ.op z))
    (reverse_left : ∀ {n x y z}, R n x y z → R n (X.reverse x) y (Z.reverse z))
    (reverse_right : ∀ {n x y z}, R n x y z → R n x (Y.reverse y) (Z.reverse z))
    (degree : ∀ {n x y z}, R n x y z → Z.degree z = X.degree x + Y.degree y) :
    OrientedPairing X Y Z where
  toFun n x y := (existsUnique n x y).choose
  map_toFun θ x y := (existsUnique _ _ _).unique (map θ (existsUnique _ x y).choose_spec.1)
    (existsUnique _ _ _).choose_spec.1
  reverse_left _ x y := (existsUnique _ _ _).unique (existsUnique _ _ _).choose_spec.1
    (reverse_left (existsUnique _ x y).choose_spec.1)
  reverse_right _ x y := (existsUnique _ _ _).unique (existsUnique _ _ _).choose_spec.1
    (reverse_right (existsUnique _ x y).choose_spec.1)
  degree_toFun _ x y := degree (existsUnique _ x y).choose_spec.1

theorem OrientedPairing.ofRelation_toFun {X Y Z : OrientedSimplicialSet.{u}}
    {R : ∀ n : ℕ, X.simplices _⦋n⦌ → Y.simplices _⦋n⦌ → Z.simplices _⦋n⦌ → Prop}
    (h₁ h₂ h₃ h₄ h₅) {n : ℕ} {x : X.simplices _⦋n⦌} {y : Y.simplices _⦋n⦌} {z : Z.simplices _⦋n⦌}
    (h : R n x y z) : (ofRelation R h₁ h₂ h₃ h₄ h₅).toFun n x y = z :=
  (h₁ n x y).unique (h₁ n x y).choose_spec.1 h

end StatementNotions.OpenModuli
