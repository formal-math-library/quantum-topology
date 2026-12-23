/-
The crossings of thin circles of a book with their exits.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinStart

/-!
# The fixed set of thin circles

The exits from thin circles of a book cross the circles in few points.

## Main results

* `RefinedNotions.OpenBookClass.ThinChoice.isClosed_fixedSet`: the fixed set is closed.
* `RefinedNotions.OpenBookClass.ThinChoice.eq_of_mem_fixedSet`: the points of the circles in it.
* `RefinedNotions.OpenBookClass.ThinChoice.finite_inter`: there are finitely many.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer Metric
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass.ThinChoice

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {w : B.Surface} (Θ : ThinChoice F w)

/-- **The fixed set is closed.** -/
theorem isClosed_fixedSet : IsClosed Θ.fixedSet := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hR := Θ.isLegData.radius_mem
  have hL : ∀ j, IsClosed (range (F.lower j)) := fun j =>
    (isCompact_range (F.lower_isSmoothEmbedding j).contMDiff.continuous).isClosed
  have hC : ∀ j, IsClosed (range (F.core j)) := fun j =>
    (isCompact_range (F.isSmoothEmbedding_core j).contMDiff.continuous).isClosed
  have hI : {t | |2 * Θ.R * t| ≤ Θ.q} = Icc (-(Θ.q / (2 * Θ.R))) (Θ.q / (2 * Θ.R)) := by
    ext t
    rw [mem_ofPred_eq, abs_mul, abs_of_pos (by linarith [hR.1] : 0 < 2 * Θ.R), mem_Icc, ← abs_le,
      le_div_iff₀' (by linarith [hR.1])]
  refine ((((isClosed_le continuous_const (Complex.continuous_re.comp B.continuous_angle)).union
    (hL _)).union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun k =>
      (hL j).inter (hC k))).union (isClosed_iUnion_of_finite fun j => ?_)).union
        ((isClosed_le (Complex.continuous_im.comp B.continuous_angle) continuous_const).inter
          (isClosed_iUnion_of_finite fun k => (Θ.isCompact_way k).isClosed))
  rw [hI]
  exact (isCompact_Icc.image (Θ.continuous_ray j)).isClosed

/-- **The points of the circles in the fixed set**: the ends of the arcs, the crossings with the
lower circles of the tunnels and crossings of rays with legs. -/
theorem eq_of_mem_fixedSet (hF : B.IsFrame F) {p : B.Surface} (hp : p ∈ Θ.fixedSet)
    {i : Fin B.number} (hi : p ∈ range (Θ.circle i)) : (∃ t, |t| = 3 ∧ Θ.arc i t = p) ∨
      Θ.ray i (1 / 8) = p ∨ ∃ j k k' t t', 1 < endHeight k * t' ∧ |t'| < 3 ∧ Θ.arc i t' = p ∧
        1 / 4 < endHeight k' * t ∧ |2 * Θ.R * t| ≤ Θ.q ∧ Θ.ray j t = p ∧ endHeight k' * t *
          Real.cos (exitAngle (Θ.f j) (Θ.κ j) Θ.R (fun s => Θ.A (j, s)) t) =
            Real.cos (Θ.A (i, k)) := by
  have hR := Θ.isLegData.radius_mem
  have hang : ∀ t ∈ Icc (-3 : ℝ) 3, _ := fun t ht =>
    angle_thinArc Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq i ht
  have harc : (ρ (B.inclusion p)).im ≤ 0 → p ∈ Θ.arc i '' Icc (-3) 3 :=
    mem_thinArc_of_im_nonpos Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq Θ.mem_circle_iff i hi
  rcases hp with (((hp | hp) | hp) | hp) | ⟨him, hp⟩
  · exact absurd hp (re_angle_thinCircle_neg Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq
      Θ.mem_circle_iff i hi).not_ge
  · rw [hF.mem_last_iff] at hp
    obtain ⟨t, ht, rfl⟩ := harc (by rw [hp]; simp)
    exact Or.inl ⟨t, (hang t ht).2.2.1 (by rw [hp]; simp), rfl⟩
  · obtain ⟨j, k, hj, hk⟩ := mem_iUnion₂.1 hp
    exact absurd hk (Θ.notMem_core i j k p hi hj)
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
    refine Or.inr ?_
    have h1 := Θ.band_eq j (exitAngle (Θ.f j) (Θ.κ j) Θ.R (fun s => Θ.A (j, s)) t, 2 * Θ.R * t)
      (ht.trans_lt Θ.height_mem.2)
    have h2 := abs_lt.1 (abs_exitAngle_lt (t := t) (Θ.sign_sq j) hR.1
      (fun z => Θ.graph_le_of_mem j) (fun k => Θ.angle_mem (j, k)) hR.2)
    change B.inclusion (Θ.ray j t) = _ at h1
    simp only at h1
    have h3 : |2 * Θ.R * t / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith [Θ.height_mem.2, show |2 * Θ.R * t| ≤ Θ.q from ht]
    have h4 : (ρ (B.inclusion (Θ.ray j t))).im < 0 := by
      rw [h1, B.angle_tunnel, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        neg_lt_zero]
      have h5 : 0 < (Surgery.sidePoint (2 * Θ.R * t / 2) (Circle.exp
          (exitAngle (Θ.f j) (Θ.κ j) Θ.R (fun s => Θ.A (j, s)) t))) 0 := by
        simpa [Surgery.sidePoint, Complex.exp_ofReal_mul_I_re] using
          mul_pos (Real.sqrt_pos.2 (sideSq_pos h3)) (Real.cos_pos_of_mem_Ioo h2)
      exact Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.2 h5)
        ((Real.arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos))
    obtain ⟨t', ht', he⟩ := harc h4.le
    by_cases h0 : t = 1 / 8
    · subst h0
      rw [((mem_thinCircle_iff Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq Θ.mem_circle_iff
        Θ.sign_sq Θ.cos_angle ⟨h2.1.le, h2.2.le⟩ (by
          rw [show 2 * Θ.R * (1 / 8) = Θ.R / 4 by ring]
          exact mem_ball_self (by linarith [hR.1])) h1).1 hi).1]
      exact Or.inl rfl
    · refine Or.inr ?_
      have h5 : |t'| < 3 := lt_of_le_of_ne (abs_le.2 ht') fun h => by
        rw [← he] at h4
        exact h4.ne ((hang t' ht').2.2.2 h)
      rw [show 2 * Θ.R * t / 2 = Θ.R * t by ring] at h1
      obtain ⟨k, k', h6, h7, -, h8⟩ := exists_of_thinArc_eq_exit B.isPageTunnels Θ.strip_eq
        Θ.isLegData Θ.notMem_feet Θ.sign_sq (fun j z => Θ.graph_le_of_mem j) Θ.angle_mem
        Θ.cos_angle Θ.strictAnti h0 ht' ((Θ.arc_eq i t' ht').symm.trans
          ((congrArg B.inclusion he).trans h1))
      exact ⟨j, k, k', t, t', h6, h5, he, h7, ht, rfl, h8⟩
  · obtain ⟨t, ht, rfl⟩ := harc him
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    exact absurd hk (Θ.arc_notMem_way k i t ht)

/-- **The circles have finitely many points in the fixed set.** -/
theorem finite_inter (hF : B.IsFrame F) : (Θ.fixedSet ∩ ⋃ i, range (Θ.circle i)).Finite := by
  have hR := Θ.isLegData.radius_mem
  have h3 : {t : ℝ | |t| = 3}.Finite :=
    (Set.toFinite {3, -3}).subset fun t ht => eq_or_eq_neg_of_abs_eq ht
  refine ((finite_iUnion fun i => h3.image (Θ.arc i)).union ((finite_range fun i =>
    Θ.ray i (1 / 8)).union (finite_iUnion fun x : (Fin B.number × Fin B.number) × Bool × Bool =>
      (subsingleton_exit (Θ.sign_sq x.1.1) hR.1 (fun z => Θ.graph_le_of_mem x.1.1)
        (fun k => Θ.angle_mem (x.1.1, k)) hR.2 x.2.1
          (Real.cos (Θ.A (x.1.2, x.2.2)))).finite.image (Θ.ray x.1.1)))).subset ?_
  rintro p ⟨hp, hi⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hi
  rcases Θ.eq_of_mem_fixedSet hF hp hi with ⟨t, ht, rfl⟩ | rfl | ⟨j, k, k', t, t', -, -, -, h1, -,
    rfl, h2⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨((j, i), k', k), t, ⟨h1, h2⟩, rfl⟩))

end RefinedNotions.OpenBookClass.ThinChoice

end
