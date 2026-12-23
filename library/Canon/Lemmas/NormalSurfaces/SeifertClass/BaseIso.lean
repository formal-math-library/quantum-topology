/-
An isomorphism of Seifert groups descends to the base groups.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseNormalCyclic
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.TorusBase

/-!
# Isomorphisms of Seifert groups over infinite base groups

Off the exceptional list and for a characteristic that is not positive an isomorphism of Seifert
groups takes the fibre to the fibre or its inverse and descends to the orbifold groups, but for
the product with the torus, whose symbol the group determines.

## Main results

* `NormalSurfaces.SeifertClass.eq_or_exists_baseEquiv`: the descent.

This file contains auxiliary lemmas only.
-/

open Manifold3 Finset

namespace NormalSurfaces.SeifertClass

/-- **The torus as a base.**  If one base is the torus without cone points, so is the other; then
the symbols agree or the isomorphism keeps the fibre. -/
theorem exists_baseEquiv_torus {I I' : SeifertSymbol} (hI : I.IsNormalised)
    (hX : ¬ I.IsExceptional) (hI' : I'.IsNormalised) (hX' : ¬ I'.IsExceptional)
    (hg : I.orientableBase = false → I.genus ≠ 0)
    (hg' : I'.orientableBase = false → I'.genus ≠ 0)
    (hchar : baseChar I ≤ 0) (hchar' : baseChar I' ≤ 0)
    (ht : (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∨
      (I'.orientableBase = true ∧ I'.genus = 1 ∧ I'.pairs = 0))
    {r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ}
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (hp' : I'.pairs = univ.val.map fun j => (α' j, β' j))
    (φ : SeifertGroup I.orientableBase I.genus α β I.b ≃*
      SeifertGroup I'.orientableBase I'.genus α' β' I'.b) :
    I = I' ∨ ∃ (eQ : OrbifoldGroup I.orientableBase I.genus α ≃*
        OrbifoldGroup I'.orientableBase I'.genus α') (s : ℤˣ),
      (∀ x, eQ (toOrbifold _ _ α β I.b x) = toOrbifold _ _ α' β' I'.b (φ x)) ∧
        φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
  obtain ⟨hT, hT'⟩ : (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∧
      (I'.orientableBase = true ∧ I'.genus = 1 ∧ I'.pairs = 0) := by
    have := infinite_orbifoldGroup_of_symbol hI hX hg hp hchar
    have := infinite_orbifoldGroup_of_symbol hI' hX' hg' hp' hchar'
    rcases ht with h | h
    · refine ⟨h, by_contra fun h' => ?_⟩
      have hQ := fun t => eq_one_of_normal_zpowers_of_not_isExceptional hI' hX' hg' h' hp'
        (orderOf_orbifold_cone_of_symbol hI' hX' hg' hp') (t := t)
      obtain ⟨b, ε, g, p⟩ := I
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain rfl : r = 0 := by simpa using (congrArg Multiset.card hp).symm
      exact (isEmpty_torus_mulEquiv hQ).false φ
    · refine ⟨by_contra fun h' => ?_, h⟩
      have hQ := fun t => eq_one_of_normal_zpowers_of_not_isExceptional hI hX hg h' hp
        (orderOf_orbifold_cone_of_symbol hI hX hg hp) (t := t)
      obtain ⟨b, ε, g, p⟩ := I'
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain rfl : r' = 0 := by simpa using (congrArg Multiset.card hp').symm
      exact (isEmpty_torus_mulEquiv hQ).false φ.symm
  obtain ⟨b, ε, g, p⟩ := I
  obtain ⟨b', ε', g', p'⟩ := I'
  obtain ⟨rfl, rfl, rfl⟩ := hT
  obtain ⟨rfl, rfl, rfl⟩ := hT'
  obtain rfl : r = 0 := by simpa using (congrArg Multiset.card hp).symm
  obtain rfl : r' = 0 := by simpa using (congrArg Multiset.card hp').symm
  by_cases hb : b = 0
  · obtain rfl : b' = 0 := (eq_zero_iff_of_torus_mulEquiv φ).1 hb
    exact Or.inl (by rw [hb])
  · obtain ⟨eQ, s, -, h₁, h₂, -⟩ := exists_sign_torus hb φ
    exact Or.inr ⟨eQ, s, h₁, h₂⟩

/-- **The descent.** -/
theorem eq_or_exists_baseEquiv {I I' : SeifertSymbol} (hI : I.IsNormalised)
    (hX : ¬ I.IsExceptional) (hI' : I'.IsNormalised) (hX' : ¬ I'.IsExceptional)
    (hg : I.orientableBase = false → I.genus ≠ 0)
    (hg' : I'.orientableBase = false → I'.genus ≠ 0)
    (hchar : baseChar I ≤ 0) (hchar' : baseChar I' ≤ 0)
    {r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ}
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (hp' : I'.pairs = univ.val.map fun j => (α' j, β' j))
    (φ : SeifertGroup I.orientableBase I.genus α β I.b ≃*
      SeifertGroup I'.orientableBase I'.genus α' β' I'.b) :
    I = I' ∨ ∃ (eQ : OrbifoldGroup I.orientableBase I.genus α ≃*
        OrbifoldGroup I'.orientableBase I'.genus α') (s : ℤˣ),
      (∀ x, eQ (toOrbifold _ _ α β I.b x) = toOrbifold _ _ α' β' I'.b (φ x)) ∧
        φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
  by_cases ht : (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∨
      (I'.orientableBase = true ∧ I'.genus = 1 ∧ I'.pairs = 0)
  · exact exists_baseEquiv_torus hI hX hI' hX' hg hg' hchar hchar' ht hp hp' φ
  rw [not_or] at ht
  have := infinite_orbifoldGroup_of_symbol hI hX hg hp hchar
  have := infinite_orbifoldGroup_of_symbol hI' hX' hg' hp' hchar'
  have hord := orderOf_orbifold_cone_of_symbol hI hX hg hp
  have hord' := orderOf_orbifold_cone_of_symbol hI' hX' hg' hp'
  have hQ := fun t => eq_one_of_normal_zpowers_of_not_isExceptional hI hX hg ht.1 hp hord (t := t)
  have hQ' := fun t =>
    eq_one_of_normal_zpowers_of_not_isExceptional hI' hX' hg' ht.2 hp' hord' (t := t)
  have hh' := not_isOfFinOrder_fibre (β := β') (b := I'.b) (fun j => by
    have := two_le_of_pairs hI' hp' j; omega) hord'
  obtain ⟨eQ, heQ⟩ := exists_baseEquiv toOrbifold_surjective ker_toOrbifold hQ
    toOrbifold_surjective ker_toOrbifold hQ' φ
  refine Or.inr ⟨eQ, ?_⟩
  rcases apply_eq_or_eq_inv toOrbifold_surjective ker_toOrbifold hQ toOrbifold_surjective
      ker_toOrbifold hQ' φ hh' with h | h
  · exact ⟨1, heQ, by simpa using h⟩
  · exact ⟨-1, heQ, by simpa using h⟩

end NormalSurfaces.SeifertClass
