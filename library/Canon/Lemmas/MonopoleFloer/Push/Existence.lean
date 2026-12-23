/-
Regular data of monopole Floer theory with hills exist.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.Push.HillPoints
import Canon.Lemmas.MonopoleFloer.Push.SectionFamily

/-!
# Regular data with hills exist

Take hills which avoid the irreducible critical points and whose radii tend to zero.  In the end all
their critical points are non-degenerate.  So small members of one family make the data regular, and
then there are small generic sections.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.nonempty_push`: the data exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **Regular data with hills exist** near a regular datum of a torsion class. -/
theorem nonempty_push (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) {R : ℝ} {k : ℝ → ℝ}
    (hk : D.IsHillFor R k) : Nonempty (D.Push p σ k) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  -- the hills
  obtain ⟨ρ, hρ, hρ'⟩ := exists_forall_le_radius hu hu0 D.isTame ha.1
  have hδ0 : Tendsto (fun n : ℕ => ρ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ
  have hq' : IsPush D.frame k D.perturbation (fun n : ℕ => ρ * (1 / ((n : ℝ) + 1))) fun n =>
      D.perturbation + radialTerm D.frame fun x => k (x / (ρ * (1 / ((n : ℝ) + 1))) ^ 2) :=
    ⟨fun n => by positivity, hδ0, fun _ => rfl⟩
  have hr (c : BlownUp D.Slice) (h : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
      (h0 : c.radius = 0) := And.intro (hk.rate_ne c h h0 0 (by simp))
        (hk.rate_ne c h h0 (1 / 2) (by simp))
  have hδ (n : ℕ) (c : BlownUp D.Slice)
      (h : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c) (h0 : 0 < c.radius) :
      ρ * (1 / ((n : ℝ) + 1)) ≤ c.radius :=
    (mul_le_of_le_one_right hρ.le (by rw [div_le_one (by positivity)]; simp)).trans (hρ' c h h0)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hq'.eventually_isNondegenerate hu hu0 D.isTame ha.1 hk' hr)
  have hp := hq'.comp (φ := fun n => n + N) fun _ _ h => Nat.add_lt_add_right h N
  -- small perturbations
  have hT (n : ℕ) := hp.isTame hu hu0 D.isTame hk' n
  obtain ⟨Q, hQ⟩ := exists_forall_isAdmissiblePerturbation hu hu0 hT
    (fun n => hN (n + N) (Nat.le_add_left N n)) fun _ h => absurd hf h
  choose ε hε hA hA' hA0 using fun n : ℕ => hQ n (1 / ((n : ℝ) + 1)) (by positivity)
  have hT' (n : ℕ) := isTame_add hu hu0 (hT n) (Q.isTame (ε n))
  -- sections
  obtain ⟨S, hS, hS0, hS'⟩ := exists_isSectionFamily hσ
  choose κ hκ hκ' using fun n : ℕ => ((hS' _ (hT' n) (hA n)).and_eventually
    (Metric.ball_mem_nhds 0 (show 0 < 1 / ((n : ℝ) + 1) by positivity))).exists
  exact ⟨{
    radius := _
    hill := _
    isPush := hp
    radius_le := fun n => hδ _
    family := Q
    small := ε
    tendsto_small := squeeze_zero_norm (fun n => (hε n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    isTame := hT'
    isAdmissiblePerturbation := hA
    isCriticalPoint_iff := hA'
    fieldDerivative_family := fun {n c h} hc hh => by
      have h1 := isStationary_blowDown hu hu0 (hT n) hc
      exact hA0 n _ h1.smooth h1.gradient_eq_zero 1 one_le_two _ (by simpa using hh)
    sections := S
    isSectionFamily := hS
    sections_zero := hS0
    parameter := κ
    tendsto_parameter := squeeze_zero_norm (fun n => (mem_ball_zero_iff.1 (hκ' n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    isGenericSection := hκ }⟩

end FurtherProofs.MonopoleKnot.SliceDatum
