/-
Bounds on all derivatives of the metrics of a family of flows in a chart.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.InitialBound
import Canon.Lemmas.Riemannian.Surgery.Compactness.MetricBound
import Canon.Lemmas.Riemannian.Surgery.Compactness.SliceDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Uniform bounds for flows in a chart

`Riemannian.Coord.IsFlowOn.exists_bound_uniform`: for a family of flows on an open set of
coordinates, if at one time the metrics are bounded below on a compact set and all their
derivatives are bounded there, and if every `|∇^m Ric|` is bounded on closed time intervals
around it with a common beginning and bounded length, then on these intervals the metrics are
bounded below, all their space derivatives are bounded and all of these are Lipschitz in time,
uniformly in the family.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 4

namespace Riemannian

namespace Coord

variable {n : ℕ} {U : Set (Space n)} {b len : ℝ} {ι : Type*} {I : ι → Set ℝ} {T : ι → ℝ}
  {G : ι → ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- Where the covariant derivatives of the Ricci tensor are bounded and the metrics are bounded
above, so are their components. -/
theorem exists_bound_ricJetVal {g : ι → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hg : ∀ i, IsMetricOn (g i) U) {K : Set (Space n)} (hKU : K ⊆ U) {Λ C : ℝ}
    (hhi : ∀ i, ∀ y ∈ K, ∀ v, g i y v v ≤ Λ * ‖v‖ ^ 2) {m : ℕ}
    (hR : ∀ i, ∀ y ∈ K, compSq (g i) (covIter (g i) m (ricComp (g i))) y ≤ C) :
    ∀ i, ∀ y ∈ K, ‖ricJetVal (g i) m y‖ ≤ √(C * Λ ^ (2 + m)) := fun i y hy =>
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a =>
    abs_apply_le (hg i) (hKU hy) (hhi i y hy) (hR i y hy) a

/-- The space derivatives of the Ricci components are bounded once those of the Christoffel
symbols and of `∇Ric` are. -/
theorem exists_bound_iteratedFDeriv_ric {g : ι → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hg : ∀ i, IsMetricOn (g i) U) {K : Set (Space n)} (hKU : K ⊆ U)
    (hΓ : ∀ l, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (gammaVal (g i)) y‖ ≤ C)
    (h1 : ∀ l, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (ricJetVal (g i) 1) y‖ ≤ C)
    (h0 : ∃ C, ∀ i, ∀ y ∈ K, ‖ricJetVal (g i) 0 y‖ ≤ C) (l : ℕ) :
    ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (ricJetVal (g i) 0) y‖ ≤ C := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases l with - | l
    · exact h0.imp fun C hC i y hy => by simpa using hC i y hy
    obtain ⟨C₁, hC₁⟩ := h1 l
    obtain ⟨CΓ, hCΓ0, hCΓ⟩ := SmoothLimit.exists_bound_le
      (f := fun j (x : ι × K) => ‖iteratedFDeriv ℝ j (gammaVal (g x.1)) x.2‖) (j := l)
      fun j _ => (hΓ j).imp fun C hC x => hC _ _ x.2.2
    obtain ⟨C₀, hC₀0, hC₀⟩ := SmoothLimit.exists_bound_le
      (f := fun j (x : ι × K) => ‖iteratedFDeriv ℝ j (ricJetVal (g x.1) 0) x.2‖) (j := l)
      fun j hj => (ih j (Nat.lt_succ_of_le hj)).imp fun C hC x => hC _ _ x.2.2
    refine ⟨‖shiftMap n 2‖ * |C₁| + ‖christoffelMap n 2‖ * 2 ^ l * (CΓ * C₀), fun i y hy => ?_⟩
    have hyU := hKU hy
    have hU := (hg i).isOpen
    have hs : ∀ m, ContDiffOn ℝ ∞ (ricJetVal (g i) m) U := fun m =>
      contDiffOn_pi.2 fun a => contDiffOn_covIter (hg i) (contDiffOn_ricComp (hg i)) m a
    have hgam : ContDiffOn ℝ ∞ (gammaVal (g i)) U := contDiffOn_pi.2 fun k =>
      contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => contDiffOn_gamma (hg i) k a b
    have he : EqOn (fderiv ℝ (ricJetVal (g i) 0))
        (fun z => shiftMap n 2 (ricJetVal (g i) 1 z) +
          christoffelMap n 2 (gammaVal (g i) z) (ricJetVal (g i) 0 z)) U := fun z hz =>
      fderiv_components (hg i) (m := 2) (S := ricComp (g i)) (contDiffOn_ricComp (hg i)) hz
    have hsA : ContDiffOn ℝ ∞ (fun z => shiftMap n 2 (ricJetVal (g i) 1 z)) U :=
      (shiftMap n 2).contDiff.comp_contDiffOn (hs 1)
    have hsB : ContDiffOn ℝ ∞
        (fun z => christoffelMap n 2 (gammaVal (g i) z) (ricJetVal (g i) 0 z)) U :=
      (christoffelMap n 2).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hgam (hs 0)
    rw [SmoothLimit.norm_iteratedFDeriv_succ_eq hU he hyU,
      ← iteratedFDerivWithin_of_isOpen l hU hyU,
      fun_iteratedFDerivWithin_add_apply
        ((hsA.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU)
        ((hsB.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU) hU.uniqueDiffOn hyU,
      iteratedFDerivWithin_of_isOpen l hU hyU, iteratedFDerivWithin_of_isOpen l hU hyU]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((shiftMap n 2).norm_iteratedFDeriv_comp_left ((hs 1).contDiffAt (hU.mem_nhds hyU))
        (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left
          ((hC₁ i y hy).trans (le_abs_self _)) (norm_nonneg _))
    · exact SmoothLimit.norm_iteratedFDeriv_bilin_le hU (christoffelMap n 2) hgam (hs 0) hyU
        (fun j hj => hCΓ j hj (i, ⟨y, hy⟩)) (fun j hj => hC₀ j hj (i, ⟨y, hy⟩))

/-- **Uniform bounds of all derivatives of flows.**  From bounds at one time and bounds of all
`|∇^m Ric|` on closed intervals around it of bounded length. -/
theorem IsFlowOn.exists_bound_uniform (hG : ∀ i, IsFlowOn (G i) (I i) U)
    (hI : ∀ i, (I i).OrdConnected)
    (hbT : ∀ i, b < T i) (hlen : ∀ i, T i - b ≤ len)
    (hsub : ∀ i, Icc b (T i) ⊆ I i) {K : Set (Space n)} (hKU : K ⊆ U) {t₀ : ℝ}
    (ht₀ : ∀ i, t₀ ∈ Icc b (T i))
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G i t₀ y v v)
    (hb : ∀ l, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G i t₀) y‖ ≤ C)
    (hR : ∀ m, ∃ C, ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K,
      compSq (G i t) (covIter (G i t) m (ricComp (G i t))) y ≤ C) :
    (∃ c : ℝ, 0 < c ∧ ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G i t y v v) ∧
      ∀ l, ∃ C, ∀ i, ∀ y ∈ K, (∀ t ∈ Icc b (T i), ‖iteratedFDeriv ℝ l (G i t) y‖ ≤ C) ∧
        ∀ s ∈ Icc b (T i), ∀ t ∈ Icc b (T i),
          ‖iteratedFDeriv ℝ l (G i t) y - iteratedFDeriv ℝ l (G i s) y‖ ≤ C * |t - s| := by
  have hI' : ∀ i, (I i).Nontrivial := fun i => nontrivial_of_mem_mem_ne
    (hsub i (left_mem_Icc.2 (hbT i).le)) (hsub i (right_mem_Icc.2 (hbT i).le)) (hbT i).ne
  have hIoo : ∀ i, Ioo b (T i) ⊆ I i := fun i => Ioo_subset_Icc_self.trans (hsub i)
  -- the metrics are comparable with those at `t₀`
  obtain ⟨c₀, hc₀, hlo⟩ := hlo
  obtain ⟨Λ₀, hΛ₀⟩ := hb 0
  obtain ⟨R₀, hR₀⟩ := hR 0
  set e := Real.exp (2 * √R₀ * len) with he
  have hcmp : ∀ i, ∀ y ∈ K, ∀ s ∈ Icc b (T i), ∀ t ∈ Icc b (T i), ∀ v,
      G i t y v v ≤ e * G i s y v v := fun i y hy s hs t ht v => by
    refine ((hG i).apply_le_exp_mul (hsub i) (hKU hy) (fun r hr => hR₀ i r hr y hy) hs ht v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
        (by positivity))) ?_)
    · exact abs_sub_le_iff.2 ⟨by linarith [ht.2, hs.1, hlen i], by linarith [ht.1, hs.2, hlen i]⟩
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (((hG i).isMetricOn s).pos y (hKU hy) v hv).le
  have hlo' : ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ∀ v, c₀ / e * ‖v‖ ^ 2 ≤ G i t y v v :=
    fun i t ht y hy v => by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm (G i t y v v)]
      exact (hlo i y hy v).trans (hcmp i y hy t ht t₀ (ht₀ i) v)
  have hhi : ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ∀ v, G i t y v v ≤ e * |Λ₀| * ‖v‖ ^ 2 :=
    fun i t ht y hy v => by
      refine (hcmp i y hy t₀ (ht₀ i) t ht v).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hn : ‖G i t₀ y‖ ≤ |Λ₀| :=
        (by simpa using hΛ₀ i y hy : ‖G i t₀ y‖ ≤ Λ₀).trans (le_abs_self _)
      calc G i t₀ y v v ≤ ‖G i t₀ y v v‖ := le_abs_self _
        _ ≤ ‖G i t₀ y‖ * ‖v‖ * ‖v‖ := (G i t₀ y).le_opNorm₂ v v
        _ ≤ |Λ₀| * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  refine ⟨⟨c₀ / e, by positivity, hlo'⟩, ?_⟩
  -- sizes of the components
  have hJet : ∀ m, ∃ C, ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ‖ricJetVal (G i t) m y‖ ≤ C := fun m => by
    obtain ⟨C, hC⟩ := hR m
    exact ⟨_, fun i t ht => exists_bound_ricJetVal (g := fun x : Σ i, Icc b (T i) => G x.1 x.2)
      (fun x => (hG x.1).isMetricOn x.2) hKU (fun x => hhi x.1 x.2 x.2.2)
      (fun x => hC x.1 x.2 x.2.2) ⟨i, ⟨t, ht⟩⟩⟩
  have hW : ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖ginvVal (G i t) y‖ ≤ C :=
    ⟨n / (c₀ / e), fun i t ht y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a' => abs_ginv_le ((hG i).isMetricOn t)
        (hKU hy) (by positivity) (hlo' i t (Ioo_subset_Icc_self ht) y hy) a a'⟩
  -- the bootstrap
  have hB := fun j => SmoothLimit.BootstrapData.exists_bound_uniform
    (fun i => (hG i).bootstrapData (hI i) (hI' i) (hIoo i)) ⟨‖rateMap n‖, fun _ => le_rfl⟩
    ⟨‖ginvMap n‖, fun _ => le_rfl⟩
    (fun m => ⟨max ‖shiftMap n (2 + m)‖ ‖christoffelMap n (2 + m)‖,
      fun _ => ⟨le_max_left _ _, le_max_right _ _⟩⟩) hKU ht₀ hbT hlen
    (fun i j y hy => SmoothLimit.continuousOn_iteratedFDeriv_slice
      (f := fun t => gammaVal (G i t)) (uniqueDiffOn_Icc (hbT i)) ((hG i).isMetricOn 0).isOpen
      ((contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun a =>
        contDiffOn_pi.2 fun a' => ((hG i).isMetricFamilyOn (hI i) (hI' i)).contDiffOn_gamma k a a').mono
          (prod_mono (hsub i) subset_rfl)) j (hKU hy))
    (fun j => (exists_bound_gammaVal (fun i => (hG i).isMetricOn t₀) hKU hc₀ hlo hb j).2)
    hW (fun m _ => (hJet m).imp fun C hC i t ht => hC i t (Ioo_subset_Icc_self ht)) j
  have hRic := fun l => exists_bound_iteratedFDeriv_ric
    (g := fun x : Σ i, Ioo b (T i) => G x.1 x.2) (fun x => (hG x.1).isMetricOn x.2) hKU
    (fun j => (hB j).1.imp fun C hC x => hC x.1 x.2 (Ioo_subset_Icc_self x.2.2))
    (fun j => ((hB j).2.2 1 le_rfl).imp fun C hC x => hC x.1 x.2 x.2.2)
    ((hJet 0).imp fun C hC x => hC x.1 x.2 (Ioo_subset_Icc_self x.2.2)) l
  intro l
  obtain ⟨C₀, hC₀⟩ := hb l
  obtain ⟨CR, hCR⟩ := hRic l
  set L := 2 * ‖tensorMap n‖ * |CR| with hL
  have hL0 : 0 ≤ L := by positivity
  have hlip : ∀ i, ∀ y ∈ K, ∀ s ∈ Icc b (T i), ∀ t ∈ Icc b (T i),
      ‖iteratedFDeriv ℝ l (G i t) y - iteratedFDeriv ℝ l (G i s) y‖ ≤ L * |t - s| := by
    intro i y hy s hs t ht
    have hU := ((hG i).isMetricOn 0).isOpen
    have hd := (SmoothLimit.hasDerivAt_iteratedFDeriv isOpen_Ioo hU
      ((hG i).contDiffOn.mono (prod_mono (hIoo i) subset_rfl))
      (f' := fun r z => (-2 : ℝ) • tensorMap n (ricJetVal (G i r) 0 z))
      (fun r hr z hz => ((hG i).hasDerivWithinAt_tensor (hIoo i hr) hz).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (hIoo i))) l).2
    refine SmoothLimit.norm_sub_le_of_hasDerivAt_interior (hbT i)
      (SmoothLimit.continuousOn_iteratedFDeriv_slice (uniqueDiffOn_Icc (hbT i)) hU
        ((hG i).contDiffOn.mono (prod_mono (hsub i) subset_rfl)) l (hKU hy))
      (fun r hr => hd r hr y (hKU hy)) (fun r hr => ?_) hs ht
    have hs0 : ContDiffOn ℝ ∞ (ricJetVal (G i r) 0) U := contDiffOn_pi.2 fun a =>
      contDiffOn_covIter ((hG i).isMetricOn r) (contDiffOn_ricComp ((hG i).isMetricOn r)) 0 a
    calc ‖iteratedFDeriv ℝ l (fun z => (-2 : ℝ) • tensorMap n (ricJetVal (G i r) 0 z)) y‖
        ≤ ‖(-2 : ℝ) • tensorMap n‖ * ‖iteratedFDeriv ℝ l (ricJetVal (G i r) 0) y‖ :=
          ((-2 : ℝ) • tensorMap n).norm_iteratedFDeriv_comp_left
            (hs0.contDiffAt (hU.mem_nhds (hKU hy))) (WithTop.coe_le_coe.2 le_top)
      _ ≤ ‖(-2 : ℝ) • tensorMap n‖ * |CR| := mul_le_mul_of_nonneg_left
          ((hCR ⟨i, ⟨r, hr⟩⟩ y hy).trans (le_abs_self _)) (norm_nonneg _)
      _ = L := by rw [norm_smul, hL]; simp
  refine ⟨max (C₀ + L * len) L, fun i y hy => ⟨fun t ht => ?_, fun s hs t ht =>
    (hlip i y hy s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩⟩
  refine le_trans ?_ (le_max_left _ _)
  have habs : |t - t₀| ≤ len := abs_sub_le_iff.2
    ⟨by linarith [ht.2, (ht₀ i).1, hlen i], by linarith [ht.1, (ht₀ i).2, hlen i]⟩
  exact (norm_le_insert' _ (iteratedFDeriv ℝ l (G i t₀) y)).trans (add_le_add (hC₀ i y hy)
    ((hlip i y hy t₀ (ht₀ i) t ht).trans (mul_le_mul_of_nonneg_left habs hL0)))

end Coord

end Riemannian
