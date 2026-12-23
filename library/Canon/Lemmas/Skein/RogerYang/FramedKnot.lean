/-
A framed knot of the punctured plane and the class of the empty link.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.CrossinglessExamples

/-!
# A framed knot and the class of the empty link

The vertical ring of radius `2` around the origin is a framed knot of the plane punctured at the
origin, and it is none of the plane punctured at a point of the circle.  Isotopy of links keeps the
numbers of knots and arcs, so the empty link is alone in its class and the knot is not in it.

## Main results

* `Skein.RogerYang.Plane.isLinkParam_ringBand_origin`, `not_isLinkParam_ringBand_point`.
* `Skein.RogerYang.Link.mk_eq_mk_empty_iff`.
* `Skein.RogerYang.Plane.exists_knot`.
-/

noncomputable section

namespace Skein.RogerYang

open scoped Manifold ContDiff
open Set

section

variable {M : Type*}

/-- The point set of a family of bands is empty only when the family is. -/
theorem bandSystemSet_eq_empty_iff {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} :
    bandSystemSet c a = ∅ ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro h
    refine ⟨Nat.eq_zero_of_not_pos fun hn => ?_, Nat.eq_zero_of_not_pos fun hm => ?_⟩
    · exact eq_empty_iff_forall_notMem.1 h (c ⟨0, hn⟩ (0, 0)) (.inl ⟨_, 0, 0, by simp, rfl⟩)
    · exact eq_empty_iff_forall_notMem.1 h (a ⟨0, hm⟩ (0, 0))
        (.inr (mem_iUnion.2 ⟨⟨0, hm⟩, (0, 0), by simp [bandRect], rfl⟩))
  · rintro ⟨rfl, rfl⟩
    simp [bandSystemSet, bandSet, arcBandSet]

end

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- Isotopic links are both empty or both non-empty. -/
theorem Link.IsotopicB.eq_empty_iff {L L' : Link V} (h : L.IsotopicB L') :
    L.1 = ∅ ↔ L'.1 = ∅ := by
  obtain ⟨n, m, c, a, -, -, h0, h1⟩ := h
  rw [h0, h1, bandSystemSet_eq_empty_iff, bandSystemSet_eq_empty_iff]

/-- The empty link is alone in its class. -/
theorem Link.mk_eq_mk_empty_iff (L : Link V) :
    LinkClass.mk L = LinkClass.mk (Link.empty V) ↔ L = Link.empty V := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ A B : Link V, Relation.EqvGen Link.IsotopicB A B → (A.1 = ∅ ↔ B.1 = ∅) := by
    intro A B h
    induction h with
    | rel x y hxy => exact hxy.eq_empty_iff
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Subtype.ext ((key _ _ (Quot.eqvGen_exact h)).2 rfl)

namespace Plane

/-- The vertical ring of radius `2` is a framed knot of the plane punctured at the origin: it
misses the line over the puncture, around which it goes. -/
theorem isLinkParam_ringBand_origin :
    IsLinkParam ({point 0 0} : Set E2) (fun _ : Fin 1 => ringBand fun _ => 2)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  obtain ⟨h1, -, h3⟩ := isLinkParam_ringBand (r := fun _ => 2) contDiff_const fun _ => two_pos
  refine ⟨h1, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩
  rintro p ⟨i, s, t, -, rfl⟩ h
  obtain ⟨hc, hs⟩ := point_eq_iff.1 (mem_singleton_iff.1 h)
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [(mul_eq_zero.1 hs).resolve_left two_ne_zero,
    (mul_eq_zero.1 hc).resolve_left two_ne_zero] at this
  norm_num at this

/-- A ring through a puncture is no knot: no point of a closed band lies over a puncture. -/
theorem not_isLinkParam_ringBand_point :
    ¬ IsLinkParam ({point 2 0} : Set E2) (fun _ : Fin 1 => ringBand fun _ => 2)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  intro h
  refine h.2.1 (ringBand (fun _ => 2) (0, 0)) ⟨0, 0, 0, by simp, rfl⟩ (mem_singleton_iff.2 ?_)
  simp [ringBand]

/-- The plane punctured at the origin has a framed knot, with all its points off the puncture
line, whose class is not that of the empty link. -/
theorem exists_knot :
    ∃ L : Link ({point 0 0} : Set E2),
      L.1 = bandSet (fun _ : Fin 1 => ringBand fun _ => 2) ∧ (∀ p ∈ L.1, p.1 ≠ point 0 0) ∧
        LinkClass.mk L ≠ LinkClass.mk (Link.empty _) := by
  refine ⟨⟨_, 1, 0, _, _, isLinkParam_ringBand_origin, rfl⟩, by simp [bandSystemSet, arcBandSet],
    fun p hp => ?_, fun h => ?_⟩
  · exact isLinkParam_ringBand_origin.2.1 p
      ((hp : _ ∈ _ ∪ _).resolve_right (by simp [arcBandSet]))
  · exact absurd (bandSystemSet_eq_empty_iff.1
      (congrArg Subtype.val ((Link.mk_eq_mk_empty_iff _).1 h))).1 one_ne_zero

end Plane

end Skein.RogerYang

end
