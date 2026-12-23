/-
Lemmas only: a marked translate of one family keeps a multi-diagram admissible.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.GuardFaces
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamilyAdmissible
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Admissibility with a marked translate

A wave in bands about one family of an admissible multi-diagram is given, and points off the bands
see all regions.  A multi-periodic domain of the multi-diagram with the wave is one without it plus
chains between the cores and the wave.  When it is nowhere negative the first summand vanishes, as
it is read off at the points, and each chain takes both signs.

## Main results

* `RefinedNotions.isAdmissible_addTranslate`.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.MultiDiagram
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (wave bandCurve)
open scoped Real

noncomputable section

namespace RefinedNotions

/-- The weight between a core and a graph is the sign of the graph half way. -/
theorem eventually_graphWeight_eq {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ} (hθ : f θ ≠ 0) :
    ∀ᶠ q in 𝓝 (θ, f θ / 2), graphWeight (f q.1) q.2 = SignType.sign (f θ) := by
  have h₁ : Tendsto (fun q : ℝ × ℝ => f q.1) (𝓝 (θ, f θ / 2)) (𝓝 (f θ)) :=
    (hf.comp continuous_fst).tendsto _
  have h₂ : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (θ, f θ / 2)) (𝓝 (f θ / 2)) :=
    continuous_snd.tendsto _
  rcases hθ.lt_or_gt with h | h
  · filter_upwards [h₁.eventually_lt h₂ (by linarith),
      h₂.eventually_lt_const (show f θ / 2 < 0 by linarith)] with q h₁ h₂
    simp [graphWeight, h₁.le.not_gt, h₂, sign_neg h]
  · filter_upwards [h₂.eventually_lt h₁ (half_lt_self h), h₂.eventually_const_lt (half_pos h)]
      with q h₁ h₂
    simp [graphWeight, h₁, h₂.le.not_gt, sign_pos h]

variable {N : ℕ} {M : MultiDiagram N} {j : Fin N} {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ}

/-- **A marked translate** keeps a multi-diagram admissible. -/
theorem isAdmissible_addTranslate (hM : M.IsAdmissible) (hT : IsMarkedTranslate M j G u)
    (h : M.IsFurtherFamily (bandCurve G u)) : (M.addFamily h).IsAdmissible := by
  have : T2Space M.Surface := M.isOfType.t2Space
  obtain ⟨hj, hu, hu0, Q, hw, hG, hQ⟩ := hT
  have hsys : IsBandSystem G := Isotopy.isBandSystem hG.isBand hG.eq_of_apply_eq
  have hper := Isotopy.periodic_wave u
  have hsub : ⋃ i, ⋃ c, range (M.curve i c) ⊆ ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) :=
    iUnion_subset fun i => subset_iUnion_of_subset i.castSucc (by simp)
  refine isAdmissible_of_nonneg fun φ hφ hpos => ?_
  obtain ⟨c, ψ, hψ, e⟩ := M.exists_periodic_add_bandWeight (i₀ := j)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hm => hG.notMem i p hp (hw hm)⟩
    (fun k s => by rw [hj, hG.bandCurve_exp (by simp)]; simp [wave]) hu h hφ
  -- the domain without the wave
  have hψ0 : ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ψ p = 0 := fun p hp =>
    hM.eq_zero_of_nonneg hψ (fun p hp => by
      obtain ⟨z, hz, hzp⟩ := hQ p hp
      have hzG : ∀ k q, |q.2| < 1 → G k q ≠ z := fun k q hq e => hG.notMem k q hq (e ▸ hz)
      have hzM := connectedComponentIn_subset _ _ hzp
      have hzX : z ∉ ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) := fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        cases i using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, mem_iUnion, hG.range_bandCurve] at hi
          obtain ⟨k, t, ht⟩ := hi
          exact hzG k _ ((Isotopy.abs_wave_le u t).trans_lt hu) ht
        | cast i =>
          simp only [Fin.snoc_castSucc] at hi
          exact hzM (mem_iUnion.2 ⟨i, hi⟩)
      have h0 := e z hzX
      rw [Finset.sum_eq_zero fun k _ => by
        rw [bandWeight, dif_neg fun ⟨q, hq, e⟩ => hzG k q (abs_lt.2 hq.2) e, mul_zero],
        add_zero] at h0
      have hY : univ \ ((⋃ m, range (M.curve j m)) ∪ ⋃ i ∈ {i | i ≠ j}, ⋃ m, range (M.curve i m)) =
          (⋃ i, ⋃ m, range (M.curve i m))ᶜ := by
        refine Set.ext fun x => ⟨fun hx hm => ?_, fun hx => ⟨mem_univ x, fun hm => hx ?_⟩⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          rcases eq_or_ne i j with rfl | hij
          exacts [hx.2 (.inl hi), hx.2 (.inr (mem_biUnion hij hi))]
        · rcases hm with hm | hm
          · exact mem_iUnion.2 ⟨j, hm⟩
          · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hm
            exact mem_iUnion.2 ⟨i, hi⟩
      rw [← (hψ j).1 p (hY ▸ hp) z (hY ▸ hzp), ← h0]
      exact hpos z hzX) hp
  -- the chains
  have hc : ∀ (k : Fin M.d) (θ : ℝ), wave u θ ≠ 0 → 0 ≤ c k * SignType.sign (wave u θ) := by
    intro k θ hθ
    have hlt := (Isotopy.abs_wave_le u θ).trans_lt hu
    have hev : ∀ᶠ q in 𝓝 (θ, wave u θ / 2), q ∈ bandStrip ∧
        graphWeight (wave u q.1) q.2 = SignType.sign (wave u θ) :=
      (eventually_mem_set.2 ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, abs_lt.1 (by
        rw [abs_div, abs_two]
        linarith [abs_nonneg (wave u θ)])⟩)).and
          (eventually_graphWeight_eq (Isotopy.contDiff_wave u).continuous hθ)
    obtain ⟨O, hO, hOo, hmem⟩ := eventually_nhds_iff.1 hev
    obtain ⟨_, ⟨q, hq, rfl⟩, hqX⟩ := (M.addFamily h).dense_compl_curves.inter_open_nonempty _
      (hsys.isOpen_image k O hOo fun q hq => (hO q hq).1) ⟨_, _, hmem, rfl⟩
    have h0 := hpos _ hqX
    rwa [e _ hqX, hψ0 _ fun hm => hqX (hsub hm), zero_add, Finset.sum_eq_single k
      (fun l _ hl => by rw [hsys.bandWeight_apply_of_ne hl (hO q hq).1, mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), hsys.bandWeight_apply hper (hO q hq).1,
      (hO q hq).2] at h0
  have hc0 : ∀ k, c k = 0 := fun k => by
    obtain ⟨θ, hθ⟩ : ∃ θ, wave u θ ≠ 0 := by
      by_contra! h0
      refine hu0 (Prod.ext ?_ ?_)
      · simpa [wave] using h0 (π / 2)
      · simpa [wave] using h0 0
    have hπ : wave u (θ + π) = -wave u θ := by
      simp [wave]
      ring
    have h₁ := hc k θ hθ
    have h₂ := hc k (θ + π) (by rwa [hπ, neg_ne_zero])
    rw [hπ, Left.sign_neg] at h₂
    rcases hθ.lt_or_gt with h | h
    · simp only [sign_neg h] at h₁ h₂
      simp at h₁ h₂
      omega
    · simp only [sign_pos h] at h₁ h₂
      simp at h₁ h₂
      omega
  intro p hp
  rw [e p hp, hψ0 p fun hm => hp (hsub hm)]
  simp [hc0]

end RefinedNotions
