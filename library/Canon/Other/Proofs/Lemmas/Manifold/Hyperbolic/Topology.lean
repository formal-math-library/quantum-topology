import Canon.Other.Proofs.Manifold.Hyperbolic.Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Topology of hyperbolic three-space

It is an open subset of Euclidean space, proper as a metric space, connected and not compact.
-/

noncomputable section

open Metric Real Set Topology

namespace Canon.UpperHalfSpace3

theorem isOpen_range_toEuclidean : IsOpen (range toEuclidean) := by
  rw [range_toEuclidean]
  exact isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous

theorem isOpenEmbedding_toEuclidean : IsOpenEmbedding toEuclidean :=
  ⟨⟨isInducing_toEuclidean, toEuclidean_injective⟩, isOpen_range_toEuclidean⟩

instance : SecondCountableTopology UpperHalfSpace3 :=
  isOpenEmbedding_toEuclidean.isEmbedding.secondCountableTopology

theorem convex_range_toEuclidean : Convex ℝ (range toEuclidean) := by
  rw [range_toEuclidean]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha
  · simpa [show b = 1 by linarith] using hy
  · positivity

instance : ConnectedSpace UpperHalfSpace3 := by
  have hne : (range toEuclidean).Nonempty := ⟨_, default, rfl⟩
  have := Subtype.connectedSpace ⟨hne, convex_range_toEuclidean.isPreconnected⟩
  exact isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph.symm.surjective.connectedSpace
    (Homeomorph.continuous _)

theorem isCompact_closedBall' (p : UpperHalfSpace3) (r : ℝ) : IsCompact (closedBall p r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  have himage : toEuclidean '' closedBall p r =
      {v | dist v p.toEuclidean ^ 2 ≤ 2 * v 2 * p.height * (cosh r - 1)} := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h := sq_dist_toEuclidean_eq q p
      have hc : cosh (dist q p) ≤ cosh r :=
        cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr])
      show dist q.toEuclidean p.toEuclidean ^ 2 ≤ _
      rw [h, show q.toEuclidean 2 = q.height from rfl]
      have := q.height_pos
      have := p.height_pos
      gcongr
    · intro hv
      have hv2 : 0 < v 2 := by
        by_contra hle
        have h1 : 2 * v 2 * p.height * (cosh r - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            p.height_pos.le) (sub_nonneg.2 (one_le_cosh r))
        have h2 : dist v p.toEuclidean = 0 := by
          nlinarith [hv.out, dist_nonneg (x := v) (y := p.toEuclidean)]
        rw [dist_eq_zero] at h2
        exact hle (h2 ▸ p.height_pos)
      obtain ⟨q, rfl⟩ : v ∈ range toEuclidean := by rwa [range_toEuclidean]
      refine ⟨q, ?_, rfl⟩
      have h := hv.out
      rw [sq_dist_toEuclidean_eq q p, show q.toEuclidean 2 = q.height from rfl] at h
      have hq := q.height_pos
      have hp := p.height_pos
      have hc : cosh (dist q p) ≤ cosh r := by
        have := le_of_mul_le_mul_left h (by positivity)
        linarith
      rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at hc
      exact hc
  rw [isOpenEmbedding_toEuclidean.isEmbedding.isCompact_iff, himage]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · refine isBounded_closedBall.subset (fun v hv => mem_closedBall.2 ?_)
      (t := closedBall p.toEuclidean (4 * p.height * cosh r))
    set D := dist v p.toEuclidean with hD
    have hD0 : 0 ≤ D := dist_nonneg
    have hc := one_le_cosh r
    have hp := p.height_pos
    have h2 : v 2 ≤ p.height + D := by
      have := PiLp.norm_apply_le (v - p.toEuclidean) 2
      simp only [PiLp.sub_apply, ← dist_eq_norm, ← hD, show p.toEuclidean 2 = p.height from rfl]
        at this
      linarith [(abs_le.1 (by simpa [Real.dist_eq] using this)).2]
    have h3 : D ^ 2 ≤ 2 * (p.height + D) * p.height * (cosh r - 1) := hv.out.trans (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 two_pos.le)
        (mul_nonneg hp.le (sub_nonneg.2 hc))
      nlinarith)
    nlinarith [mul_pos hp hp, mul_nonneg hp.le hD0, mul_le_mul hc hc zero_le_one (by linarith)]

instance : ProperSpace UpperHalfSpace3 := ⟨isCompact_closedBall'⟩

theorem noncompactSpace : NoncompactSpace UpperHalfSpace3 := by
  refine ⟨fun h => ?_⟩
  obtain ⟨C, hC⟩ := (h.image continuous_height).bddAbove
  have := hC ⟨⟨0, |C| + 1, by positivity⟩, mem_univ _, rfl⟩
  linarith [le_abs_self C]

end Canon.UpperHalfSpace3
