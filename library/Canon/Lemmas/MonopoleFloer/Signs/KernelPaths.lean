/-
The kernel of the linearised equation along a trajectory, over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.LineSignExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# The kernel over the cylinder

The solutions of the linearised equation along a trajectory are the kernel of an operator over the
cylinder.  So the moduli space has dimension `k` at the trajectory if this operator becomes
invertible with `k` further conditions.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_jet`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_path`: solutions and elements of the kernel.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasDimension_of_isInvertible`: **the dimension**.
-/

open scoped BoundedContinuousFunction
open Set Filter MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Paths which decay as square integrable sections over the cylinder. -/
theorem pairLp_pathLp {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) :
    D.pairLp (D.pathLp w) = D.decayingSpaces.value ⟨w, hw⟩ := by
  rw [pathLp, dif_pos hw, D.pairLp.apply_symm_apply]

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))

include hD hγ h₀ h₁ hc

/-- Solutions of the linearised equation along a trajectory are in the kernel of the operator over
the cylinder. -/
theorem exists_jet {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice)
    (hw0 : pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) w = 0) :
    ∃ v : D.spinc.pairs.jets, D.spinc.pairs.jetValue v = D.pathLp w ∧ D.line c v = 0 := by
  obtain ⟨v, hv, hv0⟩ := (realises_decayingSpaces hD hγ h₀ h₁ hc).exists_weak ⟨w, hw⟩ 0 hw0
  obtain ⟨v, rfl⟩ := D.pairJets.surjective v
  refine ⟨v, D.pairLp.injective ?_, D.pairLp.injective ?_⟩
  · exact (jetValue_pairJets v).symm.trans (hv.trans (pairLp_pathLp hw).symm)
  · exact (evolution_pairJets c v).symm.trans (hv0.trans ((map_zero _).trans (map_zero _).symm))

/-- The kernel of the operator over the cylinder consists of solutions of the linearised equation
along the trajectory. -/
theorem exists_path {v : D.spinc.pairs.jets} (hv : D.line c v = 0) :
    ∃ w ∈ decayingPaths D.Slice,
      pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) w = 0 ∧
      D.spinc.pairs.jetValue v = D.pathLp w := by
  obtain ⟨⟨w, hw⟩, hvw, hw0⟩ := (realises_decayingSpaces hD hγ h₀ h₁ hc).exists_good (D.pairJets v)
    0 ((evolution_pairJets c v).trans (by rw [hv, map_zero, map_zero]))
  exact ⟨w, hw, hw0, D.pairLp.injective
    ((jetValue_pairJets v).symm.trans (hvw.trans (pairLp_pathLp hw).symm))⟩

/-- **The dimension of the moduli space** at a trajectory is `k` if the operator over the cylinder
is invertible with `k` further conditions. -/
theorem hasDimension_of_isInvertible {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hi : (withForms (D.line c) ℓ).IsInvertible) :
    HasDimension D.isLocalFrameOn D.field D.perturbation γ k := by
  obtain ⟨n, hn⟩ := (exists_hasDimension D.contMDiff_field D.field_ne_zero D.isTame hγ hD.1).1
  have hx := hD.1 _ x.2
  have hy := hD.1 _ y.2
  obtain ⟨w, hw, hw0, hspan⟩ := hn.exists_basis D.contMDiff_field D.field_ne_zero D.isTame hγ hx hy
    h₀ h₁ (mem_univ _)
  have hdec (i) : w i ∈ decayingPaths D.Slice := gains_decayingPaths D.contMDiff_field
    D.field_ne_zero D.isTame hγ hx hy h₀ h₁ (w i) (hw0 i).1 ((hw0 i).2.1 ▸ zero_mem _)
  choose v hv hv0 using fun i => exists_jet hD hγ h₀ h₁ hc (hdec i) (hw0 i).2.1
  have h1 (r : Fin n → ℝ) : D.pairLp (D.spinc.pairs.jetValue (∑ i, r i • v i)) =
      D.decayingSpaces.value (∑ i, r i • ⟨w i, hdec i⟩) := by
    simp only [map_sum, map_smul, hv, pairLp_pathLp (hdec _)]
  let f : (Fin n → ℝ) →ₗ[ℝ] Fin k → ℝ := ℓ.toLinearMap ∘ₗ Fintype.linearCombination ℝ v
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun r => ?_⟩
    · have h2 : D.line c (∑ i, r i • v i) = 0 := by simp [hv0]
      have h3 : ∑ i, r i • v i = 0 := congrArg Prod.fst
        (hi.injective (a₁ := (∑ i, r i • v i, 0)) (a₂ := (0, 0)) ((Prod.ext h2 hr).trans
          (map_zero (withForms (D.line c) ℓ)).symm))
      have h4 := D.decayingSpaces.value_injective (a₂ := 0)
        ((h1 r).symm.trans (by rw [h3]; simp only [map_zero]))
      exact funext (Fintype.linearIndependent_iff.1 hw r (by simpa using congrArg Subtype.val h4))
    · obtain ⟨⟨u, p⟩, hu⟩ := hi.surjective (0, r)
      obtain ⟨w', hw', hw1, hu'⟩ := exists_path hD hγ h₀ h₁ hc (congrArg Prod.fst hu)
      obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (hspan w' hw'.1 hw1 fun _ => trivial)
      refine ⟨s, (congrArg ℓ ?_).trans (congrArg Prod.snd hu)⟩
      refine D.spinc.pairs.injective_jetValue (D.pairLp.injective ((h1 s).trans ?_))
      rw [hu', pairLp_pathLp hw']
      exact congrArg _ (Subtype.ext (by simp))
  have h2 : n = k := by simpa using (LinearEquiv.ofBijective f hf).finrank_eq
  exact h2 ▸ hn

end FurtherProofs.MonopoleKnot.SliceDatum
