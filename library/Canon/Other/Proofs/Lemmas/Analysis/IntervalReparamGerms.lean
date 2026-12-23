import Canon.Other.Proofs.Knot.Tangle.IntervalReparam
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension

/-!
# Changes of parameter of the unit interval with given germs at both ends

Two increasing germs, at zero and at one, are inverted near those ends by one change of
parameter of the unit interval.

## Main results

* `Canon.exists_intervalReparam_germs`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- For increasing germs at the ends of the unit interval that vanish there, some change of
parameter turns each into the translation that vanishes at its end. -/
theorem exists_intervalReparam_germs {φ : Fin 2 → ℝ → ℝ}
    (hs : ∀ b : Fin 2, ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), ContDiffAt ℝ ∞ (φ b) t)
    (h0 : ∀ b : Fin 2, φ b ((b : ℕ) : ℝ) = 0)
    (hd : ∀ b : Fin 2, 0 < deriv (φ b) ((b : ℕ) : ℝ)) :
    ∃ r : IntervalReparam, ∀ b : Fin 2,
      ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), φ b (r.toFun t) = t - ((b : ℕ) : ℝ) := by
  have key : ∀ b : Fin 2, ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 < deriv G x) ∧
      G 0 = ((b : ℕ) : ℝ) ∧ ∀ᶠ y in 𝓝 (0 : ℝ), φ b (G y) = y := fun b ↦ by
    obtain ⟨F, hF, hF', hFφ⟩ := exists_increasing_of_germ (hs b) (hd b)
    obtain ⟨G, hG, hG', hG0, -, hFG⟩ := exists_increasing_inverse hF hF' ((b : ℕ) : ℝ)
    rw [show F ((b : ℕ) : ℝ) = 0 from hFφ.self_of_nhds.trans (h0 b)] at hG0 hFG
    refine ⟨G, hG, hG', hG0, ?_⟩
    filter_upwards [hFG, (hG.continuous.tendsto' 0 _ hG0).eventually hFφ] with y hy hy'
    rw [← hy', hy]
  choose G hG hG' hG0 hGφ using key
  set f : ℝ → ℝ := G 0
  set g : ℝ → ℝ := fun t ↦ G 1 (t - 1)
  have hgd : deriv g 1 = deriv (G 1) 0 := by
    rw [show deriv g 1 = deriv (fun t ↦ G 1 (t - 1)) 1 from rfl, deriv_comp_sub_const, sub_self]
  obtain ⟨h, hh, hhf, hhg, hhd⟩ := exists_increasing_germs (f := f) (g := g) zero_lt_one
    isOpen_univ (mem_univ _) (hG 0).contDiffOn isOpen_univ (mem_univ _)
    ((hG 1).comp (contDiff_id.sub contDiff_const)).contDiffOn (hG' 0 0) (by rw [hgd]; exact hG' 1 0)
    (by
      show G 0 0 < G 1 (1 - 1)
      rw [sub_self, hG0, hG0]
      norm_num)
  obtain ⟨ε, hε, hεh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
    (isOpen_Ioi.preimage (hh.continuous_deriv (by simp))) hhd
  have hsub : ∀ t ∈ Icc (-ε) (1 + ε), 0 < deriv h t := fun t ht ↦ by
    refine hεh (Metric.mem_cthickening_of_dist_le t (max 0 (min 1 t)) ε _
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    rcases le_total t 0 with a | a <;> rcases le_total 1 t with a' | a' <;>
      constructor <;> simp [a, a'] <;> linarith [ht.1, ht.2]
  obtain ⟨H, hH, hH', hHs, hHh⟩ := exists_extension_deriv_pos isOpen_univ
    (by linarith : -ε ≤ 1 + ε) (subset_univ _) hh.contDiffOn hsub
  have hnear : ∀ b : Fin 2, ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), H t = G b (t - ((b : ℕ) : ℝ)) := fun b ↦ by
    have hI : Icc (-ε) (1 + ε) ∈ 𝓝 ((b : ℕ) : ℝ) :=
      Icc_mem_nhds (by fin_cases b <;> simp [hε]; linarith) (by fin_cases b <;> simp [hε]; linarith)
    fin_cases b
    · filter_upwards [hI, (show h =ᶠ[𝓝 ((((0 : Fin 2) : ℕ)) : ℝ)] f by simpa using hhf)] with t a e
      simpa [f] using (hHh a).trans e
    · filter_upwards [hI, (show h =ᶠ[𝓝 ((((1 : Fin 2) : ℕ)) : ℝ)] g by simpa using hhg)] with t a e
      simpa [g] using (hHh a).trans e
  refine ⟨⟨H, hH, hH', ?_, ?_, hHs⟩, fun b ↦ ?_⟩
  · simpa [hG0] using (hnear 0).self_of_nhds
  · simpa [hG0] using (hnear 1).self_of_nhds
  · filter_upwards [hnear b, ((continuous_id.sub continuous_const).tendsto' _ _
      (sub_self ((b : ℕ) : ℝ))).eventually (hGφ b)] with t h1 h2
    exact (congrArg (φ b) h1).trans h2

end Canon

end
