/-
The two crossings of a pair of solid tori are not front boundary equivalent.
-/
import Canon.Lemmas.Kirby.SumOrder

/-!
# The crossing of two solid tori up to front boundary equivalence

Colours in the permutations of three points pass through the inverse crossing of two solid tori and
not through the crossing, and front boundary equivalence keeps them.  So the braiding of Kirby
tangles up to front boundary equivalence is not symmetric.

## Main results

* `Kirby.not_boundaryRel_braiding_inv`.
-/

namespace Kirby

open CategoryTheory MonoidalCategory KirbyDiagram KirbyTangleCat HandlebodyCat

/-- The crossing of two solid tori and its inverse are not front boundary equivalent. -/
theorem not_boundaryRel_braiding_inv : ¬ boundaryRel (β_ one one).hom (β_ one one).inv := by
  intro hr
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let k : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hi : pairColours (β_ one one).inv [(a, k), (1, a)] [(1, a), (a, k)] := by
    obtain ⟨A, hA⟩ := exists_spans [(a, k), (1, a)]
    obtain ⟨y, z, rfl⟩ := spans_pair.1 hA
    have e : braidClassInv 1 1 = homMk (crossingInv 2 2) :=
      (Category.id_comp _).trans (Category.comp_id _)
    refine ⟨_, [shift a (1, z), bar (1, z), shift k (a, y), bar (a, y)], hA,
      spans_pair.2 ⟨z, y, rfl⟩, ?_⟩
    change classColours (idClass (1 + 1) ≫ braidClassInv 1 1) _ _
    rw [e]
    refine ⟨_, (colours_idDiagram 2 _ _).2 ⟨_, rfl, hA, hA⟩,
      [shift a (1, z), bar (1, z)], [shift k (a, y), bar (a, y)], rfl, rfl, rfl, ?_⟩
    simp [shift, bar]
  obtain ⟨A, B, hA, hB, hc⟩ := (pairColours_iff_of_boundaryRel hr _ _).2 hi
  have e : braidClass 1 1 = homMk (crossing 2 2) :=
    (Category.id_comp _).trans (Category.comp_id _)
  change classColours (idClass (1 + 1) ≫ braidClass 1 1) A B at hc
  rw [e] at hc
  obtain ⟨Z, hZ, u, v, hu, hv, rfl, rfl⟩ := hc
  obtain ⟨p, hp, hA', hZ'⟩ := (colours_idDiagram 2 _ _).1 hZ
  obtain rfl := spans_injective hA hA'
  obtain ⟨y, z, eZ⟩ := spans_pair.1 hZ'
  obtain ⟨y', z', eB⟩ := spans_pair.1 hB
  obtain ⟨u₁, u₂, rfl⟩ := List.length_eq_two.1 hu
  obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.1 hv
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at eZ
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eZ
  simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq, and_true,
    charge_cons, charge_nil] at eB
  obtain ⟨e₁, e₂, -, -⟩ := eB
  simp only [shift, bar, Prod.mk.injEq, mul_one, inv_one] at e₁ e₂
  obtain ⟨-, e₂⟩ := e₂
  obtain ⟨-, e₁⟩ := e₁
  subst e₂
  have e₃ := congrArg (· * z⁻¹) e₁
  simp only [mul_assoc, mul_inv_cancel, mul_one] at e₃
  exact absurd e₃ (by simp only [a, k]; decide)

end Kirby
