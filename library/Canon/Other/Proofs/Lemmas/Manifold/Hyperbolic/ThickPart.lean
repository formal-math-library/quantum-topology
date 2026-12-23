import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover

/-!
# The thick part of a manifold of finite volume

In a group of finite covolume the points that no non-trivial element moves by less than a given
amount form a set compact modulo the group: only finitely many disjoint embedded balls of one
radius fit into a finite volume.

## Main results

* `Canon.IsUniformizingGroup.exists_isCompact_cover_thick`
-/

noncomputable section

open MeasureTheory Set Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- The measure of a ball of hyperbolic space depends only on its radius. -/
theorem UpperHalfSpace3.hyperbolicMeasure_ball_eq (p : UpperHalfSpace3) (r : ℝ) :
    hyperbolicMeasure (ball p r) = hyperbolicMeasure (ball default r) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_default (p := p)
  refine Eq.trans ?_ ((measurePreserving_isometryEquiv (toIsometryEquiv g)).measure_preimage
    measurableSet_ball.nullMeasurableSet)
  rw [IsometryEquiv.preimage_ball, show (toIsometryEquiv g).symm default = p from
    (toIsometryEquiv g).injective (((toIsometryEquiv g).apply_symm_apply _).trans hg.symm)]

variable {X : Type*} [TopologicalSpace X] {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The thick part of a group of finite covolume is compact modulo the group. -/
theorem IsUniformizingGroup.exists_isCompact_cover_thick (h : IsUniformizingGroup G X)
    {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain G s hyperbolicMeasure)
    (hsf : hyperbolicMeasure s ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ p, (∀ g : G, g ≠ 1 → ε ≤ dist (g.1 p) p) → ∃ g : G, g.1 p ∈ K := by
  have := h.countable
  classical
  let P : Finset UpperHalfSpace3 → Prop := fun F =>
    (∀ q ∈ F, ∀ g : G, g ≠ 1 → ε ≤ dist (g.1 q) q) ∧
      ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → ∀ g : G, ε ≤ dist (g.1 q) q'
  set m := hyperbolicMeasure (ball (default : UpperHalfSpace3) (ε / 2))
  have hm : m ≠ 0 :=
    (hyperbolicMeasure_pos_of_isOpen isOpen_ball (nonempty_ball.2 (half_pos hε))).ne'
  -- the balls about separated thick points inject
  have hcard : ∀ F, P F → (F.card : ENNReal) * m ≤ hyperbolicMeasure s := by
    intro F hF
    have hclose : ∀ q ∈ F, ∀ q' ∈ F, ∀ g : G, ∀ p ∈ ball q (ε / 2), g.1 p ∈ ball q' (ε / 2) →
        q = q' ∧ g = 1 := by
      intro q hq q' hq' g p hp hgp
      have hlt : dist (g.1 q) q' < ε :=
        calc dist (g.1 q) q' ≤ dist (g.1 q) (g.1 p) + dist (g.1 p) q' := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (by rwa [g.1.dist_eq, dist_comm]) hgp
          _ = ε := add_halves ε
      obtain rfl : q = q' := by
        by_contra hne
        exact (hF.2 q hq q' hq' hne g).not_gt hlt
      exact ⟨rfl, by_contra fun hg => (hF.1 q hq g hg).not_gt hlt⟩
    have hball : hyperbolicMeasure (⋃ q ∈ F, ball q (ε / 2)) = F.card * m := by
      rw [measure_biUnion_finset (fun q hq q' hq' hne => disjoint_left.2 fun p hp hp' =>
        hne (hclose q hq q' hq' 1 p hp hp').1) fun q _ => measurableSet_ball]
      simp [m, hyperbolicMeasure_ball_eq]
    rw [← hball]
    refine CuspCover.measure_le_of_disjoint hs
      (Finset.measurableSet_biUnion F fun q _ => measurableSet_ball) fun g p hp hgp => ?_
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨q', hq', hgp⟩ := mem_iUnion₂.1 hgp
    exact (hclose q hq q' hq' g p hp hgp).2
  have hb : BddAbove {n : ℕ | ∃ F, P F ∧ F.card = n} := by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hsf hm)
    refine ⟨N, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact_mod_cast ((ENNReal.le_div_iff_mul_le (Or.inl hm)
      (Or.inr hsf)).2 (hcard F hF)).trans hN.le
  have hne : {n : ℕ | ∃ F, P F ∧ F.card = n}.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨F, hF, hFn⟩ := Nat.sSup_mem hne hb
  refine ⟨⋃ q ∈ F, closedBall q ε,
    F.isCompact_biUnion fun q _ => isCompact_closedBall q ε, fun p hp => ?_⟩
  by_contra hnot
  simp only [not_exists, mem_iUnion₂, mem_closedBall, not_le] at hnot
  have hpF : p ∉ F := fun hpF => (hnot 1 p hpF).not_ge (by simpa using hε.le)
  have hP : P (insert p F) := by
    refine ⟨fun q hq => ?_, fun q hq q' hq' hne g => ?_⟩
    · rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [hp, hF.1 q hq]
    rcases Finset.mem_insert.1 hq with h₁ | hq <;> rcases Finset.mem_insert.1 hq' with h₂ | hq'
    · exact absurd (h₁.trans h₂.symm) hne
    · exact h₁ ▸ (hnot g q' hq').le
    · rw [h₂, dist_comm]
      refine le_of_le_of_eq (hnot g⁻¹ q hq).le ?_
      rw [← g.1.dist_eq]
      simp
    · exact hF.2 q hq q' hq' hne g
  have hle := le_csSup hb ⟨_, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hpF, ← hFn] at hle
  omega

end Canon

end
