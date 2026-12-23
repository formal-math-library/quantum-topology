/-
Rescaled transport along a constant path.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.TransportPath

/-!
# Rescaled transport along a constant path

The Liouville flow undoes the rescaling: transport along a constant path moves no point.

## Main result

* `KahlerPotential.IsRescaledTransport.eq_self`
-/

open SeidelSmith SeidelSmith.Transport Set

namespace KahlerPotential

/-- A line of rescaled transport in one submanifold, run through backwards. -/
theorem IsTransportLine.reverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) {Y : Set E} {σ : ℝ} {u : ℝ → E}
    (hu : IsTransportLine Φ (fun _ => Y) σ u (Icc 0 1)) :
    IsTransportLine Φ (fun _ => Y) (-σ) (fun s => u (1 - s)) (Icc 0 1) := fun s hs => by
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  obtain ⟨h1, V, hV, h2⟩ := hu _ (hm hs)
  refine ⟨h1, (-1 : ℝ) • V, hV.scomp s ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt hm,
    fun w hw => ?_⟩
  rw [kahlerForm_smul_left hΦ]
  linarith [h2 w hw]

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {Φ : E → ℝ} {b : B}

/-- **Transport along a constant path** moves no point. -/
theorem IsRescaledTransport.eq_self (h : IsTameFamily G O) (hb : b ∈ O)
    (hc : ∀ a, IsCompact {y | Φ y ≤ a}) {c σ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport Φ (fun _ => level G b) c σ U) {y : E} (hy : y ∈ level G b)
    (hyc : Φ y ≤ c) : U y (1 + σ) = y := by
  have hΦ := hU.isKahlerPotential
  have h1 := (hU.isTransportLine y hy hyc).reverse (contDiff_infty.1 hΦ.contDiff 2)
  have h2 := (hU.isLiouvilleLine y hy hyc).isTransportLine hΦ.contDiff hU.rescaling_pos.le
  have h3 := IsTransportLine.eqOn h hΦ hc (β := fun _ => b) contDiff_const (fun _ _ => hb) h2 h1
    (left_mem_Icc.2 zero_le_one) (by simp) (right_mem_Icc.2 zero_le_one)
  simpa [hU.start y hy hyc] using h3

end KahlerPotential
