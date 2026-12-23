/-
Turning a unit field until it is standard in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedDirection

/-!
# Turning a unit field in a tube

Every unit field can be turned so that it is opposite to the first vector of the frame along a
closed orbit. Then the tube is squeezed to the orbit.

## Main results

* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_tube`
-/

open Manifold Metric Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {m : M → Fin 3 → ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- A unit field can be turned so that it is standard along a closed orbit. -/
private theorem exists_isUnitHomotopic_orbit
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (R : LinearTube e)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ x, m x ⬝ᵥ m x = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      (∀ x, n x ⬝ᵥ n x = 1) ∧ (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧
        ∀ t, n (R (t, 0)) = ![-1, 0, 0] := by
  obtain ⟨s, g, hs, hg, hgp, hg1⟩ := exists_turn_near R.period_pos R.radius_pos R.contMDiffOn
    (fun t z hz => ((R.eq_iff (t, z) (t + R.period, z) hz hz).2 ⟨rfl, 1, by simp⟩).symm) hm hm1
  have hi (p : ℝ × ℂ) (hp : ‖p.2‖ < s) : ‖p.2‖ < R.radius := hp.trans_le hs.2
  obtain ⟨K, d, hd0, hK, hK1, hK0, hKg, -⟩ := EmbeddedContact.Flat.exists_unit_homotopy (ι := Unit)
    (fun _ => R.period_pos) (fun _ => hs.1) (fun _ => R.contMDiffOn.mono hi)
    (fun _ p hp => (LinearTube.isInvertible_mfderiv (he := he) (hi p hp)).bijective)
    (fun _ p q hp hq => R.eq_iff p q (hi p hp) (hi q hq)) Subsingleton.pairwise
    (fun _ => hg) (fun _ => hgp) fun _ p hp => by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow, sq,
        ← Quaternion.normSq_eq_norm_mul_self, (hg1 p hp).1]
  have hk : IsUnitHomotopic fun x => K (1, x) := ⟨K, hK, hK1, hK0, fun _ => rfl⟩
  have h2 (x : M) := imQ_conjVec (K (1, x)) (m x)
  refine ⟨_, hk, fun x => conjVec (K (1, x)) (m x), ?_, dotProduct_self_of_imQ_eq hk hm1 h2, h2,
    fun t => ?_⟩
  · exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_bilin
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hk.contMDiff)
        (imQCLM.contMDiff.comp hm)) hk.contMDiff)
  · simp only [conjVec]
    rw [hKg () (t, 0) (by simpa using hd0), ← (hg1 (t, 0) (by simpa using hs.1)).2, imVec_imQ]

/-- **A unit field can be turned** so that it is standard in a tube. -/
theorem exists_isUnitHomotopic_tube
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (R : LinearTube e) {r : ℝ}
    (hr : r < R.radius) (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ x, m x ⬝ᵥ m x = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧ ∀ x ∈ R.image r, n x = ![-1, 0, 0] := by
  obtain ⟨g, hg, m', hm', hm1', hgm, h0⟩ := exists_isUnitHomotopic_orbit he R hm hm1
  obtain ⟨r', hr0, hr1⟩ := exists_between hr
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    (s := (ball (0 : ℂ) r')ᶜ) (t := closedBall 0 r) isOpen_ball.isClosed_compl
    isClosed_closedBall (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball hr0))
  let S (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (1 - Real.smoothTransition s * χ p.2) • p.2)
  have hS (s : ℝ) (p : ℝ × ℂ) : ‖(S s p).2‖ ≤ ‖p.2‖ := by
    have h4 := mul_nonneg (Real.smoothTransition.nonneg s) (h3 p.2).1
    have h5 := mul_le_one₀ (Real.smoothTransition.le_one s) (h3 p.2).1 (h3 p.2).2
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hSs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => S q.1 q.2 := by
    have h4 : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (h4.comp (contDiff_snd.comp contDiff_snd)))).smul (contDiff_snd.comp contDiff_snd))
  have hmR : ContDiffOn ℝ ∞ (fun p => m' (R p)) {p | ‖p.2‖ < R.radius} :=
    contMDiffOn_iff_contDiffOn.1 (hm'.comp_contMDiffOn R.contMDiffOn)
  have hS0 (s : ℝ) (p : ℝ × ℂ) (hp : r' ≤ ‖p.2‖) : S s p = p := by
    have h4 : χ p.2 = 0 := h1 fun h => hp.not_gt (mem_ball_zero_iff.1 h)
    simp [S, h4]
  have hRp (t : ℝ) {w : ℂ} (hw : ‖w‖ < R.radius) : R (t + R.period, w) = R (t, w) :=
    ((R.eq_iff (t, w) (t + R.period, w) hw hw).2 ⟨rfl, 1, by simp⟩).symm
  choose F hF hFR hF0 using fun s : ℝ => EmbeddedContact.Flat.exists_contMDiff_of_periodic
    R.period_pos hr1 R.contMDiffOn
    (fun p hp => (LinearTube.isInvertible_mfderiv (he := he) (hp.trans_lt hr1)).bijective) R.eq_iff
    (f := fun p => m' (R (S s p)) - m' (R p)) ((hmR.comp (hSs.comp (contDiff_const.prodMk
      contDiff_id)).contDiffOn fun p hp => (hS s p).trans_lt hp).sub hmR) (fun t z => by
        by_cases hz : ‖z‖ < R.radius
        · rw [hRp t hz, ← hRp t ((hS s (t, z)).trans_lt hz)]
        · have h4 (t : ℝ) := hS0 s (t, z) (hr1.le.trans (not_lt.1 hz))
          simp only [h4, sub_self])
      fun p hp => by rw [hS0 s p hp.le, sub_self]
  let G (s : ℝ) (x : M) : Fin 3 → ℝ := m' x + F s x
  have hG (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < R.radius) : G s (R p) = m' (R (S s p)) := by
    simp only [G, hFR s p hp, add_sub_cancel]
  have hG0 (s : ℝ) (x : M) (hx : x ∉ R '' {p | ‖p.2‖ ≤ r'}) : G s x = m' x := by
    simp only [G, hF0 s x hx, add_zero]
  have hGs (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G s) := hm'.add (hF s)
  have hG00 : G 0 = m' := by
    funext x
    by_cases hx : x ∈ R '' {p | ‖p.2‖ ≤ r'}
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hG 0 p (hp.trans_lt hr1)]
      simp [S]
    · exact hG0 0 x hx
  have hG1 (s : ℝ) (x : M) : G s x ⬝ᵥ G s x = 1 := by
    by_cases hx : x ∈ R '' {p | ‖p.2‖ ≤ r'}
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hG s p (hp.trans_lt hr1), hm1']
    · rw [hG0 s x hx, hm1']
  obtain ⟨k, hk, hkG⟩ := exists_isUnitHomotopic_of_continuousOn
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r') : IsCompact (Icc 0 R.period ×ˢ _))
    (N := fun q => m' (R (S q.1 q.2)))
    (hmR.continuousOn.comp hSs.continuous.continuousOn fun q hq => (hS _ _).trans_lt
      ((mem_closedBall_zero_iff.1 hq.2.2).trans_lt hr1)) hGs hG1
    fun x => (em (x ∈ R '' {p | ‖p.2‖ ≤ r'})).imp
      (fun ⟨p, hp, h⟩ => by
        have hp' := lt_of_le_of_lt hp hr1
        have h4 : Function.Periodic (fun t => R (t, p.2)) R.period := fun t => hRp t hp'
        obtain ⟨t, ht, h5⟩ := h4.exists_mem_Ico₀ R.period_pos p.1
        refine ⟨(t, p.2), ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp⟩, fun s => ?_⟩
        exact (h.symm.trans h5) ▸ hG s (t, p.2) hp')
      fun h s => (hG0 s x h).trans (hG0 0 x h).symm
  refine ⟨_, hg.mul hk, G 1, hGs 1, fun x => ?_, ?_⟩
  · rw [hkG, hG00, hgm, star_mul]
    simp only [mul_assoc]
  · rintro _ ⟨p, hp, rfl⟩
    have h4 : χ p.2 = 1 := h2 (mem_closedBall_zero_iff.2 (le_of_lt hp))
    rw [hG 1 p (lt_trans hp hr), ← h0 p.1]
    simp [S, h4]

end SeibergWitten.VortexSurface
