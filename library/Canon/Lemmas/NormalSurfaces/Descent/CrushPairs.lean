/-
Crushing keeps the pairs without squares.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.Components
import Canon.Lemmas.NormalSurfaces.Descent.Pairs

/-!
# Pairs under crushing

A tetrahedron that survives crushing keeps the gluing of each face whose partner survives.  So a
pair without squares stays a pair, and crushing lowers the number of tetrahedra outside pairs by
those of them that carried squares.  The same holds of the passage to a component.

## Main results

* `NormalSurfaces.crushed_partner`: a face glued between survivors.
* `NormalSurfaces.IsPairFrame.crushed`, `NormalSurfaces.IsPairFrame.componentGluing`.
* `NormalSurfaces.pairMeasure_crushed_add_le`: the measure after crushing.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

variable (x) in
/-- The old number of a surviving tetrahedron. -/
def survivorEmb (i : Fin (survivors x).card) : Fin n :=
  ((survivorEquiv x).symm i).1

/-- Survivors keep different numbers. -/
theorem survivorEmb_injective : Function.Injective (survivorEmb x) :=
  Subtype.val_injective.comp (Equiv.injective _)

/-- A survivor has no square. -/
theorem squareTypes_survivorEmb (i : Fin (survivors x).card) :
    squareTypes x (survivorEmb x i) = none :=
  ((survivorEquiv x).symm i).2

/-- Every tetrahedron without square survives. -/
theorem exists_survivorEmb_eq {t : Fin n} (h : squareTypes x t = none) :
    ∃ i, survivorEmb x i = t :=
  ⟨survivorEquiv x ⟨t, h⟩, by simp [survivorEmb]⟩

/-- Crushing keeps a face glued between survivors. -/
theorem crushed_partner (i : Fin (survivors x).card) (a : Fin 4)
    (h : squareTypes x (g.partner (survivorEmb x i, a)).1 = none) :
    (survivorEmb x ((crushed g x).partner (i, a)).1, ((crushed g x).partner (i, a)).2) =
        g.partner (survivorEmb x i, a) ∧
      (crushed g x).vertexMap (i, a) = g.vertexMap (survivorEmb x i, a) := by
  set f : Survivor (squareTypes x) × Fin 4 := ((survivorEquiv x).symm i, a)
  have hlen : chainLength g f = 0 := (Nat.find_eq_zero _).2 h
  constructor
  · simp [crushed, TetrahedralGluing.reindex, survivorEmb, crush, crushPartner, f, hlen]
  · simp [crushed, TetrahedralGluing.reindex, survivorEmb, crush, crushMap, iterMap, f, hlen]

/-- The same, for given tetrahedra on both sides. -/
theorem crushed_partner_eq {i j : Fin (survivors x).card} {a b : Fin 4}
    (h : g.partner (survivorEmb x i, a) = (survivorEmb x j, b)) :
    (crushed g x).partner (i, a) = (j, b) ∧
      (crushed g x).vertexMap (i, a) = g.vertexMap (survivorEmb x i, a) := by
  obtain ⟨h1, h2⟩ := crushed_partner (g := g) i a (by rw [h]; exact squareTypes_survivorEmb j)
  rw [h, Prod.ext_iff] at h1
  exact ⟨Prod.ext (survivorEmb_injective h1.1) h1.2, h2⟩

/-- A pair whose two tetrahedra survive stays a pair. -/
theorem IsPairFrame.crushed {i : Fin (survivors x).card} {π : Perm (Fin 4)}
    (h : IsPairFrame g (survivorEmb x i) π)
    (hs : squareTypes x (g.partner (survivorEmb x i, π 3)).1 = none) :
    IsPairFrame (crushed g x) i π := by
  obtain ⟨h1, h2, s, σ, hne, h3, h4, h5, h6⟩ := h
  rw [h5] at hs
  obtain ⟨j, rfl⟩ := exists_survivorEmb_eq hs
  obtain ⟨a1, a2⟩ := crushed_partner_eq h1
  obtain ⟨b1, b2⟩ := crushed_partner_eq h3
  obtain ⟨c1, c2⟩ := crushed_partner_eq h5
  exact ⟨a1, a2.trans h2, j, σ, fun e => hne (congrArg _ e), b1, b2.trans h4, c1, c2.trans h6⟩

/-- A pair of a gluing is a pair of its component. -/
theorem IsPairFrame.componentGluing {r : Fin n} {i : Fin (componentCard g r)}
    {π : Perm (Fin 4)} (h : IsPairFrame g (componentEmb g r i) π) :
    IsPairFrame (componentGluing g r) i π :=
  IsPairFrame.crushed h ((squareTypes_componentIndicator_eq_none g).2
    ((inComponent_partner_iff g r (componentEmb g r i, π 3)).2 (inComponent_componentEmb g r i)))

/-- **Crushing along coordinates without squares in pairs lowers the tetrahedra outside pairs by
those with a square.** -/
theorem pairMeasure_crushed_add_le
    (hx : ∀ t, IsPairTetrahedron g t → squareTypes x t = none) {T : Finset (Fin n)}
    (hT : ∀ t ∈ T, squareTypes x t ≠ none) :
    pairMeasure (crushed g x) + T.card ≤ pairMeasure g := by
  classical
  rw [pairMeasure, pairMeasure,
    ← Finset.card_image_of_injective _ (survivorEmb_injective (x := x)),
    ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t ht htT => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact hT _ htT (squareTypes_survivorEmb i))]
  refine Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ t, fun hp => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨π, hπ⟩ := hp
    obtain ⟨s, σ, -, hσ, h5, -⟩ := hπ.exists_across
    exact (Finset.mem_filter.1 hi).2 ⟨π, hπ.crushed (by rw [h5]; exact hx s ⟨σ, hσ⟩)⟩
  · exact hT t ht (hx t hp)

end NormalSurfaces
