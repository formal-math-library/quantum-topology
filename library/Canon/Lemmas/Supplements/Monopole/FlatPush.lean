/-
Regular data with hills whose further perturbations vanish to third order at the critical points.
-/
import Canon.Lemmas.MonopoleFloer.Push.Existence

/-!
# Data with hills and flat further perturbations

Next to a regular datum of a torsion class there are regular data with hills.  The small further
perturbations which make them regular may be chosen flat at all zeros of the gradient: they vanish
there with their first and second derivatives.

## Main result

* `Supplements.Monopole.exists_push`
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

variable {D : SliceDatum}

/-- **Regular data with hills exist** near a regular datum of a torsion class, and the small further
perturbations vanish at the zeros of the gradients with their first and second derivatives. -/
theorem exists_push (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) {R : ℝ} {k : ℝ → ℝ}
    (hk : D.IsHillFor R k) : ∃ P : D.Push p σ k, ∀ n y, IsSmoothField y →
      gradient D.isLocalFrameOn D.field (P.hill n) y = 0 → ∀ m ≤ 2,
        ∀ hs : Fin m → MonopoleFloer.Field D.Slice, (∀ i, IsSmoothField (hs i)) →
          fieldDerivative (P.family.map (P.small n)) hs y = 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨P⟩ := SliceDatum.nonempty_push hf ha hσ hk
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  have hT (n : ℕ) := P.isPush.isTame hu hu0 D.isTame hk' n
  -- the data with hills alone
  have hN (n : ℕ) (c : BlownUp D.Slice)
      (hc : IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c) :
      IsNondegenerate D.isLocalFrameOn D.field (P.hill n) c := by
    have h1 := (P.isCriticalPoint_iff n c).2 hc
    have h2 := isStationary_blowDown hu hu0 (hT n) hc
    refine (h1.of_eq hu hu0 (P.isTame n) (hT n) h2.2 fun h hh => ?_).2
      ((P.isAdmissiblePerturbation n).1 c h1)
    rw [fieldDerivative_gradient_eq_add hn (P.isTame n).isSmoothMap h2.1 hh,
      fieldDerivative_gradient_eq_add hn (hT n).isSmoothMap h2.1 hh]
    refine congrArg _ ?_
    exact ((fieldDerivative_fun_add (hT n).isSmoothMap (P.family.isTame _).isSmoothMap h2.1
      hh).trans (by rw [P.fieldDerivative_family hc hh, add_zero])).symm
  -- the further perturbations
  obtain ⟨Q, hQ⟩ := exists_forall_isAdmissiblePerturbation hu hu0 hT hN fun _ h => absurd hf h
  choose ε hε hA hA' hA0 using fun n : ℕ => hQ n (1 / ((n : ℝ) + 1)) (by positivity)
  have hT' (n : ℕ) := isTame_add hu hu0 (hT n) (Q.isTame (ε n))
  obtain ⟨S, hS, hS0, hS'⟩ := SliceDatum.exists_isSectionFamily hσ
  choose κ hκ hκ' using fun n : ℕ => ((hS' _ (hT' n) (hA n)).and_eventually
    (Metric.ball_mem_nhds 0 (show 0 < 1 / ((n : ℝ) + 1) by positivity))).exists
  exact ⟨{
    P with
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
    isGenericSection := hκ }, hA0⟩

end Supplements.Monopole
