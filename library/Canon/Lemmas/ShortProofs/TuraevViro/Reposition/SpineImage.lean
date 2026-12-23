/-
The spine of a triangulated disc with holes: the circles and paths of edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SlideDisc

/-!
# Spines made of circles and paths

When every side of the rim of a cell lies on the circles or on one of some paths, the spine is
covered by the circles and the curves of the paths.  An open piece of such a curve in the closed
lower half reaches the axis at its end.

## Main results

* `DiscMoves.image_sphere_subset`: the spine.
* `reachRight_image_Ioo`: open arcs reaching the axis.
-/

open Set Function Metric AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

namespace DiscMoves

variable {X : Type*} [TopologicalSpace X] {n N : ℕ} {m : Fin N → ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {h : L.stdRealization ≃ₜ X} {U : Type*} [Fintype U]
  [DecidableEq U] {w : List U} {D : Finset (Finset U)} {π : U → Fin n} {q : (U → ℝ) → ℂ}
  {χ : ℂ → X} {R : Set X} {v : ∀ l, Fin (m l + 1) → Fin n} {α : Fin N → ℝ → X}

/-- A spine on circles and paths is covered by the circles and the curves. -/
theorem image_sphere_subset (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hv : ∀ l, Injective (v l)) (hα : ∀ l, IsPathCurve h (v l) (α l))
    (hside : ∀ p ∈ sides w,
      (∃ l, ∃ a : Fin (m l),
        ({π p.1, π p.2} : Finset (Fin n)) = {v l a.castSucc, v l a.succ}) ∨
      ∀ y ∈ (closedFace {π p.1, π p.2} : Set (Fin n → ℝ)), ∀ hy : y ∈ L.stdRealization,
        h ⟨y, hy⟩ ∈ R) :
    χ '' sphere 0 1 ⊆ R ∪ ⋃ l, α l '' Icc 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hq.bijOn.surjOn (sphere_subset_closedBall hz)
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 ((hq.mem_sphere y hy).1 hz)
  obtain ⟨hm, e⟩ := hχ y hy
  have himg : affineImage π y ∈ (closedFace {π p.1, π p.2} : Set (Fin n → ℝ)) := by
    simpa [Finset.image_insert] using affineImage_mem_closedFace π hyp
  rcases hside p hp with ⟨l, a, ha⟩ | hR
  · rw [ha] at himg
    obtain ⟨t, ht, ht'⟩ : affineImage π y ∈ pathPoint (v l) '' Icc (0 : ℝ) 1 := by
      rw [pathPoint_image a.pos (hv l)]
      exact mem_iUnion.2 ⟨a, himg⟩
    obtain ⟨hy', e'⟩ := hα l t ht
    exact Or.inr (mem_iUnion.2 ⟨l, t, ht,
      e'.trans ((congrArg h (Subtype.ext ht')).trans e.symm)⟩)
  · exact Or.inl (e ▸ hR _ himg hm)

end DiscMoves

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {cen rad : Fin k → ℝ} {κ : X → ℂ}

/-- The end pieces of arcs in the closed lower half, when they are off `α` and end on the axis
right of `a`, reach it. -/
theorem reachRight_image_Ioo {ι : Type*} {α : ℝ → X} {a : ℝ} {β : ι → ℝ → X} {t b : ι → ℝ}
    (ht : ∀ l, t l ∈ Ico (0 : ℝ) 1) (hβc : ∀ l, ContinuousOn (β l) (Icc 0 1))
    (hin : ∀ l, ∀ s ∈ Ioo (t l) 1,
      β l s ∉ rimPoints κ cen rad ∧ (κ (β l s)).im ≤ 0 ∧ β l s ∉ α '' Icc 0 1)
    (hend : ∀ l, β l 1 ∈ rimPoints κ cen rad ∧ κ (β l 1) = b l) (hb : ∀ l, b l ∈ Ioo a 1) :
    ReachRight κ cen rad α a (range fun l => β l '' Ioo (t l) 1) := by
  rintro _ ⟨l, rfl⟩
  have hsub : Ioo (t l) 1 ⊆ Icc 0 1 := fun s hs => ⟨(ht l).1.trans hs.1.le, hs.2.le⟩
  refine ⟨isPreconnected_Ioo.image _ ((hβc l).mono hsub), ?_, ?_,
    β l 1, ?_, (hend l).1, b l, hb l, (hend l).2⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨(hin l s hs).1, (hin l s hs).2.1⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hin l s hs).2.2
  · have hc : ContinuousWithinAt (β l) (Ioo (t l) 1) 1 :=
      ((hβc l) 1 (right_mem_Icc.2 zero_le_one)).mono hsub
    exact hc.mem_closure_image (by rw [closure_Ioo (ht l).2.ne]; exact right_mem_Icc.2 (ht l).2.le)

end ShortProofs.TuraevViroExtended
