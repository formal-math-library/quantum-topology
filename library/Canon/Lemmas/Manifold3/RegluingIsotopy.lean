/-
Regluings by isotopic maps of a two-sided surface are homeomorphic.
-/
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Manifold3.OrientedRegluing
import Canon.Manifold3.Regluing

/-!
# Regluing by isotopic maps

An isotopy between two homeomorphisms of a compact two-sided surface is run in a collar of the
second piece, so it carries one regluing to the other.

## Main results

* `Manifold3.IsRegluing.nonempty_homeomorph_of_isotopic`: regluings by isotopic maps are
  homeomorphic.
-/

open Set Function Topology unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
  {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']

/-- **Regluings by isotopic maps are homeomorphic.** -/
theorem IsRegluing.nonempty_homeomorph_of_isotopic (hs : IsTwoSidedSplitting H₁ H₂)
    {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} (F : C(I × ↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂)))
    (hF : ∀ t, Bijective fun x => F (t, x)) (h0 : ∀ x, F (0, x) = ψ x)
    (h1 : ∀ x, F (1, x) = ψ' x) (hN : IsRegluing H₁ H₂ ψ N) (hN' : IsRegluing H₁ H₂ ψ' N') :
    Nonempty (N ≃ₜ N') := by
  obtain ⟨-, -, -, hcpt, c, hc, hcE⟩ := hs
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨f⟩ := hN
  obtain ⟨f'⟩ := hN'
  let τ : ℝ → I := fun t => projIcc 0 1 zero_le_one (1 - t)
  let T : ℝ → ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂) := fun t =>
    ψ.symm.trans (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hF (τ t)))
      (F.continuous.comp (continuous_const.prodMk continuous_id)))
  have hTc : Continuous fun p : ℝ × ↥(H₁ ∩ H₂) => T p.1 p.2 :=
    F.continuous.comp ((continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk
      (ψ.symm.continuous.comp continuous_snd))
  have hτ : τ 0 = 1 ∧ τ 1 = 0 := by
    constructor <;> refine Subtype.ext ?_ <;> simp [τ]
  refine (GluePieces.nonempty_homeomorph_quot_of_isotopy
    (e := fun x : ↥(H₁ ∩ H₂) => (x : M)) (h := ψ) (h' := ψ') (fun a b => ?_) (fun a b => ?_)
    (fun z => c (z.1, z.2.1)) (hc.continuous.comp (by fun_prop)) (fun z w h => ?_) ?_
    (fun x => (hcE x).1) ⟨c '' (Prod.snd ⁻¹' Iio 1), ?_, ?_⟩ T hTc (fun x => ?_)
    (fun x => ?_)).map fun g => f.trans (g.trans f'.symm)
  · constructor
    · rintro ⟨x, rfl, rfl⟩; exact ⟨_, _, x, rfl, rfl, rfl, rfl⟩
    · rintro ⟨p, q, x, rfl, rfl, hp, hq⟩
      exact ⟨x, congrArg Sum.inl (Subtype.ext hp), congrArg Sum.inr (Subtype.ext hq)⟩
  · constructor
    · rintro ⟨x, rfl, rfl⟩; exact ⟨_, _, x, rfl, rfl, rfl, rfl⟩
    · rintro ⟨p, q, x, rfl, rfl, hp, hq⟩
      exact ⟨x, congrArg Sum.inl (Subtype.ext hp), congrArg Sum.inr (Subtype.ext hq)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective h)
    exact Prod.ext h₁ (Subtype.ext h₂)
  · rintro _ ⟨z, rfl⟩
    exact ((hcE z.1).2 z.2.1).2.2 z.2.2.1
  · exact hc.isOpenMap _ (isOpen_Iio.preimage continuous_snd)
  · ext y
    constructor
    · rintro ⟨⟨⟨x, s⟩, hs, rfl⟩, hy⟩
      have hs' : s < 1 := hs
      exact ⟨(x, ⟨s, ((hcE x).2 s).2.1 hy, hs'.le⟩), hs', rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨(z.1, z.2.1), hz, rfl⟩, ((hcE z.1).2 z.2.1).2.2 z.2.2.1⟩
  · show F (τ 0, ψ.symm (ψ x)) = ψ' x
    rw [hτ.1, ψ.symm_apply_apply, h1]
  · show F (τ 1, ψ.symm x) = x
    rw [hτ.2, h0, ψ.apply_symm_apply]

end Manifold3
