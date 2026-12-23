/-
Closed sets off the circles of a book over the page are off a zone about these.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledCircles

/-!
# A zone about the circle of the binding and the upper arcs

On the surface of a book let a closed set miss the last lower circle and the halves of the belts
over the page.  Then it misses the points of the torus a little above the circle, and the points of
the tunnels over the page that are close to the belt or to the edges.

## Main results

* `RefinedNotions.OpenBookClass.exists_thinZone`
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **A zone about the circle of the binding and the upper arcs** that a closed set misses. -/
theorem exists_thinZone (hF : B.IsFrame F) {Z : Set B.Surface} (hZ : IsClosed Z)
    (hZL : Disjoint Z (range (F.lower (Fin.last B.number)) ∪ upperArcs ρ B.inclusion B.band)) :
    ∃ ε > 0, ∀ q ∈ Z, (∀ p : ℝ × ℝ, p.2 ∈ Icc 0 ε → B.inclusion q ≠ rimPoint B.tube p) ∧
      ∀ j z (u : Circle), |z| ≤ 1 → 0 ≤ (u : ℂ).re → |z| * (u : ℂ).re ≤ ε →
        B.inclusion q ≠ B.tunnel j (sidePoint z u) := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hι : Continuous B.inclusion := B.isEmbedding_inclusion.continuous
  have hlast : ∀ q ∈ Z, ρ (B.inclusion q) ≠ -1 := fun q hq h =>
    disjoint_left.1 hZL hq (.inl ((hF.mem_last_iff q).2 h))
  have hre : Continuous fun u : Circle => (u : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  obtain ⟨a, ha, hrim⟩ := (((hZ.isCompact.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).inter_right (isClosed_eq (hι.comp continuous_fst)
      ((continuous_rimPoint (T := B.tube)).comp continuous_snd)))).exists_forall_le' (a := 0)
        (f := fun x => x.2.2) continuous_snd.snd.continuousOn fun x ⟨⟨hx, _, h0⟩, he⟩ =>
          lt_of_le_of_ne h0.1 fun h => hlast _ hx (by
            rw [show B.inclusion x.1 = rimPoint B.tube x.2 from he, B.angle_rimPoint, ← h]
            simp)
  have hside : ∀ j, ∃ b > 0, ∀ q ∈ Z, ∀ z (u : Circle), |z| ≤ 1 → 0 ≤ (u : ℂ).re →
      B.inclusion q = B.tunnel j (sidePoint z u) → b ≤ |z| * (u : ℂ).re := fun j => by
    have hs := (B.isPageTunnels.isTunnelCharts.1 j).1.contMDiff.continuous.comp continuous_sidePoint
    obtain ⟨b, hb, h⟩ := ((hZ.isCompact.prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isClosed_Ici.preimage hre (t := Ici 0)).isCompact)).inter_right
        (isClosed_eq (hι.comp continuous_fst) (hs.comp continuous_snd))).exists_forall_le' (a := 0)
          (f := fun x => |x.2.1| * (x.2.2 : ℂ).re)
          (continuous_snd.fst.abs.mul (hre.comp continuous_snd.snd)).continuousOn
          fun ⟨q, z, u⟩ ⟨⟨hq, hz, hu⟩, he⟩ => by
      replace he : B.inclusion q = B.tunnel j (sidePoint z u) := he
      refine lt_of_le_of_ne (mul_nonneg (abs_nonneg _) hu) fun h => ?_
      rcases mul_eq_zero.1 h.symm with h | h
      · obtain rfl := abs_eq_zero.1 h
        refine disjoint_left.1 hZL hq (.inr ⟨?_, mem_iUnion.2 ⟨j, ?_⟩⟩)
        · rw [mem_ofPred_eq, he, B.angle_tunnel, Complex.neg_im, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_im, neg_nonpos, Real.sin_arctan_nonneg]
          simpa [Surgery.sidePoint] using mul_nonneg (Real.sqrt_nonneg _) hu
        · rw [← graphCircle_zero_congr (hF.band_zero j.castSucc), ← WindingFrame.core,
            ← B.injective_inclusion.mem_set_image, hF.range_core]
          exact ⟨u, he.symm⟩
      · exact hlast q hq (he ▸ (B.angle_sidePoint_eq_neg_one_iff j (abs_le.2 hz) u).2 h)
    exact ⟨b, hb, fun q hq z u hz hu he => h (q, z, u) ⟨⟨hq, abs_le.1 hz, hu⟩, he⟩⟩
  choose b hb hside using hside
  obtain ⟨ε, hε, hε0⟩ := ((((gt_mem_nhds (lt_min ha one_pos)).and (eventually_all.2 fun j =>
    gt_mem_nhds (hb j))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨ε, hε0, fun q hq => ⟨fun p hp he => ?_, fun j z u hz hu hzu he =>
    (hε.2 j).not_ge ((hside j q hq z u hz hu he).trans hzu)⟩⟩
  obtain ⟨c, hc, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun a => rimPoint B.tube (a, p.2))
    (fun a => B.tube.periodic 0 a _) Real.two_pi_pos p.1
  exact (hε.1.trans_le (min_le_left _ _)).not_ge ((hrim (q, c, p.2) ⟨⟨hq, Ico_subset_Icc_self hc,
    hp.1, hp.2.trans (hε.1.trans_le (min_le_right _ _)).le⟩, he.trans e⟩).trans hp.2)

end RefinedNotions.OpenBookClass

end
