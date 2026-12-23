/-
Closed bands which stay in an open set beyond their sides.
-/
import Canon.Lemmas.Skein.TangleIsotopyOpens

/-!
# Room across closed bands

The parametrisation of a closed band is a map of the plane, of which only the strip `ℝ × [-1, 1]`
matters.  If the band lies in an open set, then so does a slightly wider strip, and after a change
of the variable across the band, which is the identity near `[-1, 1]` and bounded
(`Skein.closedClamp`), the whole plane is mapped into the open set.

## Main results

* `Skein.exists_room`: the wider strips, for a family of bands.
* `Skein.IsBandFamily.clamp`, `Skein.bandSet_clamp`: the changed bands.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Skein

theorem closedClamp_of_abs_le {η s : ℝ} (hη : 0 < η) (hs : |s| ≤ 1) : closedClamp η s = s :=
  closedClamp_of_sq_le hη (((sq_le_one_iff_abs_le_one s).2 hs).trans (by linarith))

/-- **Room across closed bands.**  The closed bands of a continuous family which lie in an open set
at all times of `[0, 1]` stay in it a little beyond their sides. -/
theorem exists_room {M : Type*} [TopologicalSpace M] {n : ℕ} {b : ℝ → Fin n → ℝ × ℝ → M}
    (hb : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, b u i (s + 1, t) = b u i (s, t)) {O : Set M}
    (hO : IsOpen O) (hbO : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → b u i (s, t) ∈ O) :
    ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 + η → b u i (s, t) ∈ O := by
  obtain ⟨U, V, -, hV, hU, hIV, hUV⟩ := generalized_tube_lemma
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (isCompact_closedBall (0 : ℝ) 1)
    (n := ⋂ i, (fun q : (ℝ × ℝ) × ℝ => b q.1.1 i (q.1.2, q.2)) ⁻¹' O)
    (isOpen_iInter_of_finite fun i => hO.preimage ((hb i).comp
      (show Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2) by fun_prop)))
    fun q hq => mem_iInter.2 fun i => hbO _ hq.1.1 i _ _ (mem_closedBall_zero_iff.1 hq.2)
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_cthickening_subset_open hV hIV
  rw [cthickening_closedBall hη.le zero_le_one] at hsub
  refine ⟨η, hη, fun u hu i s t ht => ?_⟩
  have hp : Function.Periodic (fun s => b u i (s, t)) 1 := fun s => hper u hu i s t
  obtain ⟨s₀, hs₀, e⟩ := hp.exists_mem_Ico₀ zero_lt_one s
  have h := mem_iInter.1 (hUV (mk_mem_prod (hU (mk_mem_prod hu ⟨hs₀.1, hs₀.2.le⟩))
    (hsub (mem_closedBall_zero_iff.2 (ht.trans (add_comm _ _).le))))) i
  exact (show b u i (s, t) = b u i (s₀, t) from e) ▸ h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

/-- Closed bands with the variable across them clamped are closed bands. -/
theorem IsBandFamily.clamp (hb : IsBandFamily I b) {η : ℝ} (hη : 0 < η) :
    IsBandFamily I fun i p => b i (p.1, closedClamp η p.2) :=
  hb.congr_of_eqOn (U := {t | t ^ 2 < 1 + η}) (isOpen_lt (continuous_pow 2) continuous_const)
    (fun t ht => ((sq_le_one_iff_abs_le_one t).2 ht).trans_lt (lt_add_of_pos_right 1 hη))
    (fun i => (hb.1 i).comp
      (contDiff_fst.prodMk ((contDiff_closedClamp η).comp contDiff_snd)).contMDiff)
    (fun i s t => hb.2.1 i s _) fun i s t ht => by rw [closedClamp_of_sq_le hη (le_of_lt ht)]

/-- Clamping the variable across closed bands does not change the bands. -/
theorem bandSet_clamp {X : Type*} (b : Fin n → ℝ × ℝ → X) {η : ℝ} (hη : 0 < η) :
    bandSet (fun i p => b i (p.1, closedClamp η p.2)) = bandSet b := by
  ext x
  exact exists_congr fun i => exists_congr fun s => exists_congr fun t =>
    and_congr_right fun ht => by simp only [closedClamp_of_abs_le hη ht]

end Skein
