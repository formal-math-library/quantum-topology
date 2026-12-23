/-
Isomorphisms with given values under two functors.
-/
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds

/-!
# Objects isomorphic over given morphisms

Cells of a dicategory object that are isomorphic, with a given isomorphism of their sources and a
given one of their targets, form a groupoid over pairs of morphisms.

## Main definitions

* `StatementNotions.IsomorphicOver F G φ ψ x y`: an isomorphism from `x` to `y` has the values `φ`
  and `ψ` under `F` and `G`.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.Dicategory

namespace StatementNotions

variable {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} {x y z : A}
  {a a' a'' b b' b'' : B}

/-- Some isomorphism from `x` to `y` has the value `φ` under `F` and the value `ψ` under `G`, up to
equalities of objects. -/
def IsomorphicOver (F G : A ⥤ B) (φ : a ⟶ a') (ψ : b ⟶ b') (x y : A) : Prop :=
  ∃ e : x ≅ y, IsEqUpTo (F.map e.hom) φ ∧ IsEqUpTo (G.map e.hom) ψ

namespace IsomorphicOver

/-- An isomorphism lies over its values. -/
theorem of_iso (e : x ≅ y) : IsomorphicOver F G (F.map e.hom) (G.map e.hom) x y :=
  ⟨e, isEqUpTo_refl _, isEqUpTo_refl _⟩

/-- Isomorphisms over composable morphisms compose. -/
theorem trans {φ : a ⟶ a'} {ψ : b ⟶ b'} {φ' : a' ⟶ a''} {ψ' : b' ⟶ b''}
    (h : IsomorphicOver F G φ ψ x y) (h' : IsomorphicOver F G φ' ψ' y z) :
    IsomorphicOver F G (φ ≫ φ') (ψ ≫ ψ') x z := by
  obtain ⟨e, hs, ht⟩ := h
  obtain ⟨e', hs', ht'⟩ := h'
  refine ⟨e ≪≫ e', ?_, ?_⟩
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp hs hs'
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp ht ht'

/-- The inverse of an isomorphism lies over the inverses. -/
theorem symm {φ : a ≅ a'} {ψ : b ≅ b'} (h : IsomorphicOver F G φ.hom ψ.hom x y) :
    IsomorphicOver F G φ.inv ψ.inv y x := by
  obtain ⟨e, hs, ht⟩ := h
  exact ⟨e.symm, IsEqUpTo.isoInv (i := F.mapIso e) (j := φ) hs,
    IsEqUpTo.isoInv (i := G.mapIso e) (j := ψ) ht⟩

/-- The morphisms below may be replaced by equal ones. -/
theorem congr {φ : a ⟶ a'} {ψ : b ⟶ b'} (h : IsomorphicOver F G φ ψ x y) {c c' d d' : B}
    {φ' : c ⟶ c'} {ψ' : d ⟶ d'} (hφ : IsEqUpTo φ φ') (hψ : IsEqUpTo ψ ψ') :
    IsomorphicOver F G φ' ψ' x y := by
  obtain ⟨e, hs, ht⟩ := h
  exact ⟨e, hs.trans hφ, ht.trans hψ⟩

end IsomorphicOver

end StatementNotions
