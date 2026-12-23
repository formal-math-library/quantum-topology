/-
Boxes and straight strips in the plane, for examples of banded graphs.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Ladders in the plane

The rung at the height `c` is the straight strip between the lines `x = -1` and `x = 1` over the
heights within `1` of `c`.  Two upright boxes, one at each end of a few rungs with different
heights, give the banded graphs on two vertices in the plane with which banded graphs are tested.

## Main results

* `Skein.LadderGraph.box_homeomorph`: a box is a closed disc.
* `Skein.LadderGraph.contMDiffOn_rung`, `Skein.LadderGraph.mfderivWithin_rung_injective`: rungs
  are smooth and immersed.
* `Skein.LadderGraph.rung_eq_rung`: rungs at heights more than `2` apart are disjoint, and a rung
  is embedded.
* `Skein.LadderGraph.rung_inter_side`: a rung meets a box beside it in one of its two ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.LadderGraph

/-- The closed box of the points of the plane with the first coordinate between `a₀` and `a₁` and
the second between `b₀` and `b₁`. -/
def box (a₀ a₁ b₀ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc a₀ a₁ ∧ x 1 ∈ Icc b₀ b₁}

/-- The box beside the rungs with heights between `0` and `h`, on the left for `false` and on
the right for `true`. -/
def side (h : ℝ) (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if b then box 1 3 (-1) (h + 1) else box (-3) (-1) (-1) (h + 1)

/-- The linear part of a rung. -/
def rungLinear : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The rung at the height `c`: the straight strip `(t, s) ↦ (2 t - 1, c + s)`. -/
def rung (c : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1, c] + rungLinear q

/-- The first coordinate of a point of a rung. -/
@[simp]
theorem rung_apply_zero (c : ℝ) (q : ℝ × ℝ) : rung c q 0 = 2 * q.1 - 1 := by
  simp [rung, rungLinear]; ring

/-- The second coordinate of a point of a rung. -/
@[simp]
theorem rung_apply_one (c : ℝ) (q : ℝ × ℝ) : rung c q 1 = c + q.2 := by
  simp [rung, rungLinear]

/-- The linear part of a rung is injective. -/
theorem rungLinear_injective : Function.Injective rungLinear := by
  intro u v huv
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) huv
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) huv
  simp [rungLinear] at h0 h1
  exact Prod.ext h0 h1

/-- A box is compact. -/
theorem isCompact_box (a₀ a₁ b₀ b₁ : ℝ) : IsCompact (box a₀ a₁ b₀ b₁) := by
  have h : box a₀ a₁ b₀ b₁ = (fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Icc a₀ a₁ ×ˢ Icc b₀ b₁) := by
    ext x
    refine ⟨fun hx => ⟨(x 0, x 1), hx, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  rw [h]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A box with an interior is a closed disc. -/
theorem box_homeomorph {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁) :
    Nonempty (box a₀ a₁ b₀ b₁ ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hc : Convex ℝ (box a₀ a₁ b₀ b₁) := by
    intro x hx y hy s t hs ht hst
    constructor
    · simpa using (convex_Icc a₀ a₁) hx.1 hy.1 hs ht hst
    · simpa using (convex_Icc b₀ b₁) hx.2 hy.2 hs ht hst
  have hi : (interior (box a₀ a₁ b₀ b₁)).Nonempty := by
    refine ⟨!₂[(a₀ + a₁) / 2, (b₀ + b₁) / 2], mem_interior.2
      ⟨{x | x 0 ∈ Ioo a₀ a₁ ∧ x 1 ∈ Ioo b₀ b₁}, fun x hx => ⟨Ioo_subset_Icc_self hx.1,
        Ioo_subset_Icc_self hx.2⟩, ?_, ?_⟩⟩
    · exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
    · simp; constructor <;> constructor <;> linarith
  obtain ⟨h, -, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi
    (isCompact_box a₀ a₁ b₀ b₁).isBounded
  rw [(isCompact_box a₀ a₁ b₀ b₁).isClosed.closure_eq] at hcl
  exact ⟨(h.image _).trans (Homeomorph.setCongr hcl)⟩

/-- The two sides of a ladder are closed discs. -/
theorem side_homeomorph {h : ℝ} (hh : 0 ≤ h) (b : Bool) :
    Nonempty (side h b ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  cases b
  · exact box_homeomorph (by norm_num) (by linarith)
  · exact box_homeomorph (by norm_num) (by linarith)

/-- The two sides of a ladder are disjoint. -/
theorem disjoint_side (h : ℝ) {b b' : Bool} (hb : b ≠ b') :
    Disjoint (side h b) (side h b') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  cases b <;> cases b' <;> simp [side, box] at hb hx hx' <;> linarith [hx.1.1, hx.1.2]

/-- Rungs are smooth. -/
theorem contMDiffOn_rung (c : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (rung c) (Icc 0 1 ×ˢ Icc (-1) 1) :=
  (contDiff_const.add rungLinear.contDiff).contMDiff.contMDiffOn

/-- Rungs are immersed. -/
theorem mfderivWithin_rung_injective (c : ℝ) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rung c) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  have hd : HasFDerivWithinAt (rung c) rungLinear (Icc 0 1 ×ˢ Icc (-1) 1) q :=
    (rungLinear.hasFDerivAt.const_add _).hasFDerivWithinAt
  rw [mfderivWithin_eq_fderivWithin,
    hd.fderivWithin ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq)]
  exact rungLinear_injective

/-- Two rungs at the heights `4 i` and `4 j` meet only if they are equal, and a rung is
embedded. -/
theorem rung_eq_rung {i j : ℕ} {q q' : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : rung (4 * i) q = rung (4 * j) q') :
    i = j ∧ q = q' := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp at h0 h1
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2]
    · exact heq
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2]
  subst hij
  exact ⟨rfl, Prod.ext (by linarith) (by linarith)⟩

/-- A rung with its heights within those of a side meets the side exactly in its end there. -/
theorem rung_inter_side {c h : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ h) (b : Bool) :
    rung c '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ side h b =
      {x | ∃ s ∈ Icc (-1 : ℝ) 1, rung c (if b then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    refine ⟨q.2, hq.2, congrArg _ (Prod.ext ?_ rfl)⟩
    cases b <;> simp [side, box] at hx ⊢
    · linarith [hx.1.2, hq.1.1]
    · linarith [hx.1.1, hq.1.2]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_image_of_mem _ ⟨?_, hs⟩, ?_⟩
    · cases b <;> simp
    · obtain ⟨hs₁, hs₂⟩ := hs
      cases b <;> norm_num [side, box] <;> refine ⟨?_, ?_⟩ <;> linarith

end Skein.LadderGraph
