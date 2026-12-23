import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Lines

/-!
# Lines of a tame family that meet

Two lines of parallel transport in a tame family that meet agree.  So the image of a point under
rescaled transport, and the vanishing cycles, are known where one line is.

## Main results

* `SeidelSmith.Transport.IsTameFamily.eqOn_of_isLine`
* `SeidelSmith.Transport.IsTameFamily.transport_eq_iff`
* `SeidelSmith.Transport.IsTameFamily.mem_vanishingSet_iff`
-/

open EmbeddedKahler Filter Function Set Topology
open scoped ContDiff

namespace SeidelSmith.Transport.IsTameFamily

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) {σ : ℝ} {u : ℝ → E}
include h hβ

/-- **Lines that meet agree.** -/
theorem eqOn_of_isLine {a b : ℝ} (hO : ∀ s ∈ Icc a b, β s ∈ O) {u' : ℝ → E}
    (hu : IsLine G β σ u (Icc a b)) (hu' : IsLine G β σ u' (Icc a b)) {r : ℝ} (hr : r ∈ Icc a b)
    (h0 : u r = u' r) : EqOn u u' (Icc a b) := by
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous) (image_subset_iff.2 hO)
    (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ) contDiff_const
    (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem β hs
  have h1 := hφ.unique 0 trivial a b subset_rfl u hu
  have h2 := hφ.unique 0 trivial a b subset_rfl u' hu'
  have h3 := congrArg (φ 0 r a) ((h1 r hr).symm.trans (h0.trans (h2 r hr)))
  rw [hφ.comp, hφ.comp, hφ.self, hφ.self] at h3
  exact fun s hs => by rw [h1 s hs, h2 s hs, h3]

/-- If a line ends in a zero of the Liouville field, only its first point is carried there by
rescaled transport. -/
theorem transport_eq_iff (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (β s)) c σ U)
    (hu : IsTransportLine (fun s => level G (β s)) σ u (Icc 0 1))
    (hu' : IsLiouvilleLine (level G (β 1)) (fun _ => u 1) univ) {v : E} (hv : v ∈ level G (β 0))
    (hc : ‖v‖ ^ 2 / 4 ≤ c) : U v (1 + σ) = u 1 ↔ v = u 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 : (1 : ℝ) ∈ Icc 1 (1 + σ) := left_mem_Icc.2 (by linarith [hU.rescaling_pos])
  have h3 : 1 + σ ∈ Icc 1 (1 + σ) := right_mem_Icc.2 (by linarith [hU.rescaling_pos])
  have h4 : ∀ r ∈ Icc (0 : ℝ) 1, U v r = u r → EqOn (U v) u (Icc 0 1) := fun _ hr =>
    h.eqOn_of_isLine hβ hO ((h.isTransportLine_iff hO).1 (hU.isTransportLine v hv hc))
      ((h.isTransportLine_iff hO).1 hu) hr
  have h5 : ∀ r ∈ Icc 1 (1 + σ), U v r = u 1 → EqOn (U v) (fun _ => u 1) (Icc 1 (1 + σ)) :=
    fun _ hr => h.eqOn_of_isLine contDiff_const (fun _ _ => hO 1 h1)
      (h.isLine_of_isLiouvilleLine (hO 1 h1) (hU.isLiouvilleLine v hv hc))
      ((h.isLine_of_isLiouvilleLine (hO 1 h1) hu').mono (subset_univ _)) hr
  exact ⟨fun h6 => (hU.start v hv hc).symm.trans (h4 1 h1 (h5 _ h3 h6 h2) h0), fun h6 =>
    h5 1 h2 (h4 0 h0 ((hU.start v hv hc).trans h6) h1) h3⟩

/-- A horizontal line begins in the vanishing cycle of a set if it ends in this set. -/
theorem mem_vanishingSet_iff {s₀ : ℝ} (hs₀ : s₀ < 1) (hO : ∀ s ∈ Ico s₀ 1, β s ∈ O)
    (hu : Continuous u) (hu' : IsTransportLine (fun s => level G (β s)) 0 u (Ico s₀ 1))
    {K : Set E} : u s₀ ∈ vanishingSet (fun s => level G (β s)) K s₀ ↔ u 1 ∈ K := by
  have hlim : Tendsto u (𝓝[<] 1) (𝓝 (u 1)) := hu.continuousWithinAt
  refine ⟨fun ⟨w, hw, hw', k, hk, hwk⟩ => ?_, fun hk => ⟨u, rfl, hu', u 1, hk, hlim⟩⟩
  have h1 : ∀ t ∈ Ico s₀ 1, w t = u t := fun t ht => by
    have h2 : Icc s₀ t ⊆ Ico s₀ 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact h.eqOn_of_isLine hβ (fun s hs => hO s (h2 hs))
      (((h.isTransportLine_iff hO).1 hw').mono h2) (((h.isTransportLine_iff hO).1 hu').mono h2)
      (left_mem_Icc.2 ht.1) hw (right_mem_Icc.2 ht.1)
  have h2 : Tendsto w (𝓝[<] 1) (𝓝 (u 1)) := hlim.congr' (by
    filter_upwards [Ico_mem_nhdsLT hs₀] with t ht using (h1 t ht).symm)
  rwa [← tendsto_nhds_unique hwk h2]

end SeidelSmith.Transport.IsTameFamily
