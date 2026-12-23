/-
Smooth transitions between framed charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition

/-!
# Transitions of framed charts

The holomorphic transitions of framed charts are smooth maps of the total spaces over open sets
of parameters, in the form used for lifts of smooth families of framed curves.

## Main definitions

* `StableMappingClass.Recon.HasTransitions g n d`: the transitions of framed charts.

## Main results

* `StableMappingClass.Recon.hasTransitions`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- A family and a framed chart meeting at a point are joined near it by a smooth map of the total
spaces made of the isomorphisms of framed curves. -/
def HasTransitions (g n d : ℕ) : Prop :=
  ∀ (B B' : BallFamilyData g n d) (v : Framing B) (v' : Framing B')
    (W' : Set (BallBase d × (Fin n → ℂˣ))), v.IsHolomorphic → v'.IsHolomorphic → IsOpen W' →
    IsOpenEmbedding (W'.domRestrict fun q => q.2 • v'.classMap q.1) →
    ∀ (q q' : BallBase d × (Fin n → ℂˣ)), q' ∈ W' →
      q.2 • v.classMap q.1 = q'.2 • v'.classMap q'.1 →
      ∃ (U : Set (BallBase d)) (φ : BallBase d → BallBase d) (L : B.total → B'.total)
          (τ : BallBase d → Fin n → ℂˣ) (O : Set B.total),
        IsOpen U ∧ q.1 ∈ U ∧ ContinuousAt φ q.1 ∧ ContinuousAt τ q.1 ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ L O ∧
        ∀ b ∈ U, (φ b, τ b) ∈ W' ∧ (∀ z, B.incl b z ∈ O) ∧
          ∃ e, IsFramedIso ((v.scale q.2).framedCurve b) ((v'.scale (τ b)).framedCurve (φ b)) e ∧
            ∀ z, B'.incl (φ b) (e.toEquiv z) = L (B.incl b z)

variable {g n d : ℕ}

/-- **Framed charts have smooth transitions.** -/
theorem hasTransitions (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) : HasTransitions g n d := by
  classical
  intro B B' v v' W' _ _ hW hemb q q' hq' h
  obtain ⟨U, hU, φ, L, t, hφ, ht, hL, hval⟩ := exists_transition hn hg hS v v' hW hemb hq' h
  set ψ : BallBase d → BallBase d := fun b =>
    if hb : φ b ∈ ball (0 : Fin d → ℂ) 1 then ⟨φ b, hb⟩ else b
  have hq : (q.1 : Fin d → ℂ) ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hψ (b : BallBase d) (hb : (b : Fin d → ℂ) ∈ interior U) : (ψ b : Fin d → ℂ) = φ b :=
    congrArg Subtype.val (dif_pos (hval b (interior_subset hb)).choose)
  refine ⟨(fun b : BallBase d => (b : Fin d → ℂ)) ⁻¹' interior U, ψ, L, fun b => t b,
    B.proj ⁻¹' interior U,
    isOpen_interior.preimage continuous_subtype_val, hq, ?_, ?_,
    isOpen_interior.preimage B.continuous_proj, ?_, fun b hb => ?_⟩
  · refine IsInducing.subtypeVal.continuousAt_iff.2 (((hφ.continuousOn.continuousAt hU).comp
      continuous_subtype_val.continuousAt).congr ?_)
    filter_upwards [(isOpen_interior.preimage continuous_subtype_val).eventually_mem hq] with b hb
    exact (hψ b hb).symm
  · exact (ht.continuousAt hU).comp continuous_subtype_val.continuousAt
  · exact contMDiffOn_real_of_mdifferentiableOn (isOpen_interior.preimage B.continuous_proj)
      fun y hy => (hL y (interior_subset hy)).mdifferentiableWithinAt
  · obtain ⟨hb', hmem, e, he, hLe⟩ := hval b (interior_subset hb)
    have key : ∀ c : BallBase d, ⟨φ b, hb'⟩ = c → (c, t b) ∈ W' ∧
        ∃ e, IsFramedIso ((v.scale q.2).framedCurve b) ((v'.scale (t b)).framedCurve c) e ∧
          ∀ z, B'.incl c (e.toEquiv z) = L (B.incl b z) := by
      rintro _ rfl
      exact ⟨hmem, e, he, hLe⟩
    obtain ⟨hmem', he'⟩ := key (ψ b) (dif_pos hb').symm
    refine ⟨hmem', fun z => ?_, he'⟩
    rw [mem_preimage, B.proj_incl]
    exact hb

end StableMappingClass.Recon
