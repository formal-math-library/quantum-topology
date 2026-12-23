import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# The degrees of a t-structure

The objects of degree at least `n` for a t-structure on a stable infinity-category shrink with `n`,
those of degree at most `n` grow, and the latter are the objects that receive only zero maps from
degrees at least `n + 1`.  In particular the coconnective part is the orthogonal of the connective
one.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `SatakeTheory.DerivedFoundations.rightOrthogonal_eq`
* `SatakeTheory.DerivedFoundations.connectiveFrom_antitone`,
  `SatakeTheory.DerivedFoundations.coconnectiveUpTo_monotone`
* `SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
  InfinityFoundations Pretriangulated

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- The degrees of a t-structure are those of a t-structure on the triangulated homotopy
category. -/
theorem isTStructure_degrees (h : IsTStructure C P Q) :
    rightOrthogonal C P = Q ∧ Antitone (connectiveFrom C P) ∧
      ∀ n y, y ∈ coconnectiveUpTo C Q n ↔
        ∀ x ∈ connectiveFrom C P (n + 1), Subsingleton (hoObj x ⟶ hoObj y) := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨t, hP, hQ⟩ := h.exists_homotopy_tStructure (φ := suspensionShiftIso hC) fun T => Iff.rfl
  obtain rfl : {x | t.le 0 (hoObj x)} = P := Set.ext hP
  obtain rfl : {x | t.ge 0 (hoObj x)} = Q := Set.ext hQ
  have hle : ∀ n, connectiveFrom C {x | t.le 0 (hoObj x)} n = {x | t.le (-n) (hoObj x)} :=
    fun n => by simpa using connectiveFrom_neg_le_eq (suspensionShiftIso hC) hC t (-n)
  have hge : ∀ n, coconnectiveUpTo C {x | t.ge 0 (hoObj x)} n = {x | t.ge (-n) (hoObj x)} :=
    fun n => by simpa using coconnectiveUpTo_neg_ge_eq (suspensionShiftIso hC) hC t (-n)
  refine ⟨rightOrthogonal_le_eq (suspensionShiftIso hC) hC t, fun m n hmn => ?_, fun n y => ?_⟩
  · rw [hle, hle]
    exact fun x hx => t.le_monotone (neg_le_neg hmn) _ hx
  · rw [hle, hge]
    refine (t.ge_iff_isGE _ _).trans
      ((t.isGE_iff_orthogonal (-(n + 1)) (-n) (by omega) (hoObj y)).trans ⟨fun H x hx => ?_, ?_⟩)
    · exact ⟨fun f g => (H _ f ⟨hx⟩).trans (H _ g ⟨hx⟩).symm⟩
    · exact fun H W f hW => @Subsingleton.elim _ (H W.as.as hW.le) f 0

/-- **The coconnective part of a t-structure is the orthogonal of the connective part.** -/
theorem rightOrthogonal_eq (h : IsTStructure C P Q) : rightOrthogonal C P = Q :=
  (isTStructure_degrees h).1

/-- The parts of degree at least `n` are nested. -/
theorem connectiveFrom_antitone (h : IsTStructure C P Q) : Antitone (connectiveFrom C P) :=
  (isTStructure_degrees h).2.1

/-- **The objects of degree at most `n` are those with only zero maps from degrees at least
`n + 1`.** -/
theorem mem_coconnectiveUpTo_iff (h : IsTStructure C P Q) (n : ℤ) (y : C _⦋0⦌) :
    y ∈ coconnectiveUpTo C Q n ↔
      ∀ x ∈ connectiveFrom C P (n + 1), Subsingleton (hoObj x ⟶ hoObj y) :=
  (isTStructure_degrees h).2.2 n y

/-- The parts of degree at most `n` are nested. -/
theorem coconnectiveUpTo_monotone (h : IsTStructure C P Q) : Monotone (coconnectiveUpTo C Q) :=
  fun _ _ hmn y hy => (mem_coconnectiveUpTo_iff h _ y).2 fun x hx =>
    (mem_coconnectiveUpTo_iff h _ y).1 hy x (connectiveFrom_antitone h (by omega) hx)

end SatakeTheory.DerivedFoundations
