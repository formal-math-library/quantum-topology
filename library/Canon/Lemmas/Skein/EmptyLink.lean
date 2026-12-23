/-
The empty framed link is isotopic only to itself.
-/
import Canon.Skein.FramedLink

/-!
# The empty framed link

A family of bands with at least one member sweeps out a nonempty set, and an isotopy of bands
keeps the number of bands.  Hence a framed link isotopic to the empty link is empty, and the
class of the empty link contains no other link.

## Main results

* `Skein.bandSet_eq_empty_iff`: a family of bands sweeps out the empty set exactly when it has no
  member.
* `Skein.FramedLink.IsotopicB.eq_empty_iff`: of two isotopic framed links, one is empty exactly
  when the other is.
* `Skein.FramedLink.mk_eq_mk_empty_iff`: a framed link has the isotopy class of the empty link
  exactly when it is empty.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- A family of bands sweeps out the empty set exactly when it has no member. -/
theorem bandSet_eq_empty_iff {n : ℕ} (b : Fin n → ℝ × ℝ → M) : bandSet b = ∅ ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hmem : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSet b :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, 0, 0, by simp, rfl⟩
    rw [h] at hmem
    exact hmem
  · rintro rfl
    ext x
    simp only [bandSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0

namespace FramedLink

variable [IsManifold I ∞ M] [T2Space M]

/-- A framed link is empty exactly when its underlying set is. -/
theorem eq_empty_iff (L : FramedLink I M) : L = ∅ ↔ (L : Set M) = ∅ :=
  ⟨fun h => by rw [h]; rfl, fun h => FramedLink.ext (by rw [h]; rfl)⟩

/-- Of two framed links joined by an isotopy of bands, one is empty exactly when the other is. -/
theorem BandIsotopic.eq_empty_iff {L L' : FramedLink I M} (h : L.BandIsotopic L') :
    L = ∅ ↔ L' = ∅ := by
  obtain ⟨n, F, -, -, h0, h1⟩ := h
  rw [FramedLink.eq_empty_iff, FramedLink.eq_empty_iff, h0, h1, bandSet_eq_empty_iff,
    bandSet_eq_empty_iff]

/-- Of two isotopic framed links, one is empty exactly when the other is. -/
theorem IsotopicB.eq_empty_iff {L L' : FramedLink I M} (h : L.IsotopicB L') : L = ∅ ↔ L' = ∅ := by
  induction h with
  | rel _ _ h => exact h.eq_empty_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A framed link has the isotopy class of the empty link exactly when it is empty. -/
theorem mk_eq_mk_empty_iff (L : FramedLink I M) :
    (Quotient.mk (isotopySetoid I M) L = Quotient.mk (isotopySetoid I M) ∅) ↔ L = ∅ := by
  constructor
  · intro h
    exact (IsotopicB.eq_empty_iff (Quotient.exact h)).2 rfl
  · rintro rfl
    rfl

end FramedLink

end Skein
