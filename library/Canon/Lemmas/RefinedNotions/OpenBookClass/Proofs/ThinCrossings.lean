/-
Charts at the crossings of thin circles of a book with their exits.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinCharts
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinFixed

/-!
# Charts at the fixed set of thin circles

At their points in the fixed set thin circles of a book are lines in charts of the surface, and the
curves of the frame that pass there are lines across them.

## Main results

* `RefinedNotions.OpenBookClass.ThinChoice.exists_chart`: the charts.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass.ThinChoice

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {w : B.Surface} (Θ : ThinChoice F w)

/-- **The circles are lines in charts** at their points in the fixed set. -/
theorem exists_chart (hF : B.IsFrame F) {p : B.Surface} (hp : p ∈ Θ.fixedSet)
    (hi : p ∈ ⋃ i, range (Θ.circle i)) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.Surface ℂ ∞, p ∈ φ.source ∧
      (∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (Θ.circle i)) ↔ (φ y).im = 0) ∧
      ∀ k, p ∈ range (Fin.append F.lower F.core k) →
        ∀ᶠ y in 𝓝 p, y ∈ range (Fin.append F.lower F.core k) → (φ y).re = (φ p).re := by
  have hR := Θ.isLegData.radius_mem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hi
  rcases Θ.eq_of_mem_fixedSet hF hp hi with ⟨t, ht, rfl⟩ | rfl |
    ⟨j, k, k', t, t', h1, h2, rfl, h3, h4, h5, -⟩
  · -- the ends of the arcs
    obtain ⟨φ, hφ, hc, hL⟩ := exists_chart_of_end Θ.isTubeFrame Θ.strip_eq Θ.isLegData Θ.arc_eq
      Θ.mem_circle_iff hF (i := i) ht
    have hlast : Θ.arc i t ∈ range (F.lower (Fin.last B.number)) := by
      obtain ⟨h1, -, h2⟩ := angle_thinArc Θ.strip_eq Θ.isLegData Θ.notMem_feet Θ.arc_eq i
        (abs_le.1 ht.le)
      exact (hF.mem_last_iff _).2 ((B.angle_eq_neg_one_iff h1.le).2 (h2.2 ht))
    refine ⟨φ, hφ, hc, fun k hk => ?_⟩
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left] at hk ⊢
      obtain rfl : k = Fin.last B.number := by_contra fun h =>
        disjoint_left.1 (F.lower_disjoint h) hk hlast
      exact hL
    | right k =>
      rw [Fin.append_right] at hk
      exact absurd hk (Θ.notMem_core i _ k _ hi hlast)
  · -- the crossings with the lower circles
    have h1 : Θ.strip i (1 / 2, 0) = Θ.ray i (1 / 8) := by
      have h2 := Θ.graphStrip_eq i (1 / 8) 0
      rw [sub_self, mul_zero, sub_zero, mul_zero, add_zero, add_zero] at h2
      rw [ray, exitAngle_of_mem (by norm_num)]
      refine congrArg (Θ.N i) (h2.trans ?_)
      congr 1
      ring
    exact h1 ▸ Θ.isDoubledFamily.exists_chart hF Θ.isEmbedding i
  · -- the legs
    obtain ⟨s, hs⟩ : ∃ s, s = exitAngle (Θ.f j) (Θ.κ j) Θ.R (fun s => Θ.A (j, s)) t := ⟨_, rfl⟩
    have hk : ∀ k, |endHeight k| = 1 := fun k => by cases k <;> simp [endHeight]
    have ht : 1 / 4 < |t| := by
      have := h3.trans_le (le_abs_self _)
      rwa [abs_mul, hk, one_mul] at this
    have ht' : 1 < |t'| := by
      have := h1.trans_le (le_abs_self _)
      rwa [abs_mul, hk, one_mul] at this
    have hz : |Θ.R * t| < 1 := by
      rw [mul_assoc, abs_mul, abs_two] at h4
      linarith [Θ.height_mem.2, abs_nonneg (Θ.R * t)]
    have he : B.inclusion (Θ.arc i t') = B.tunnel j (sidePoint (Θ.R * t) (Circle.exp s)) := by
      rw [← h5, ray, Θ.band_eq _ _ (h4.trans_lt Θ.height_mem.2), hs]
      congr 2
      ring
    obtain ⟨φ, hφ, hc⟩ := exists_chart_of_leg Θ.isTubeFrame Θ.strip_eq Θ.isLegData Θ.arc_eq
      Θ.mem_circle_iff ⟨ht', h2⟩ hz (hs ▸ abs_exitAngle_lt (Θ.sign_sq j) hR.1
        (fun z => Θ.graph_le_of_mem j) (fun k => Θ.angle_mem (j, k)) hR.2) he
    refine ⟨φ, hφ, hc, fun k hk' => ?_⟩
    exfalso
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left, ← h5] at hk'
      exact Θ.ray_notMem_lower hF (by
        rintro rfl
        norm_num [abs_of_pos] at ht) h4 k hk'
    | right k =>
      rw [Fin.append_right] at hk'
      induction k using Fin.lastCases with
      | last =>
        obtain ⟨u, hu⟩ := hk'
        obtain ⟨r, rfl⟩ := Circle.exp_surjective u
        refine Θ.band_notMem i r 0 (by norm_num) ?_
        rw [Θ.isTubeFrame.index_eq, ← F.core_exp, hu]
        exact hi
      | cast k =>
        obtain ⟨u, hu⟩ := (hF.range_core k).subset (mem_image_of_mem _ hk')
        have h6 := (B.eq_of_tunnel_eq (by simp) (hu.trans he)).2.1
        rcases mul_eq_zero.1 h6.symm with h | h
        · exact hR.1.ne' h
        · rw [h, abs_zero] at ht
          norm_num at ht

end RefinedNotions.OpenBookClass.ThinChoice

end
