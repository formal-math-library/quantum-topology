/-
Flat balls about different zeros of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatPotential

/-!
# Flat balls are disjoint

In a flat ball about a zero the field is linear, so its values and its derivatives determine the
coordinates. So two flat balls that meet are equal.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.disjoint_target`: they are disjoint.
-/

open Complex Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField.IsFlatZero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o} {σ σ' ρ : ℝ}
  {f f' : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- The derivative of the field in a flat ball. -/
private theorem frameDeriv_eq (hf : F.IsFlatZero σ ρ f) (hρ : ρ ≠ 0) {p : ℂ × ℝ}
    (hp : p ∈ f.source) : frameDeriv F.frame 0 F.field (f p) 0 = ρ⁻¹ * (σ / 2) := by
  let L : ℂ × ℝ →L[ℝ] Fin 3 → ℝ :=
    .pi ![reCLM ∘L .fst ℝ ℂ ℝ, imCLM ∘L .fst ℝ ℂ ℝ, (-2 : ℝ) • .snd ℝ ℂ ℝ]
  have h1 : (fun p => F.field (f p)) =ᶠ[𝓝 p] (σ / 2) • L := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq
    refine (hf.field_apply q hq).trans (congrArg (_ • ·) (funext fun k => ?_))
    fin_cases k <;> rfl
  rw [F.frameDeriv_field_eq hf.isSmoothChart hρ hp (hf.mfderiv_apply p hp)
    (((σ / 2) • L).hasFDerivAt.congr_of_eventuallyEq h1)]
  simp [L]

/-- A point has the same coordinates in all flat balls. -/
private theorem eq_of_apply_eq (hf : F.IsFlatZero σ ρ f) (hf' : F.IsFlatZero σ' ρ f') (hρ : 0 < ρ)
    (hσ : σ ≠ 0) {p q : ℂ × ℝ} (hp : p ∈ f.source) (hq : q ∈ f'.source) (h : f p = f' q) :
    p = q := by
  have h1 : σ = σ' := by
    have h2 := hf.frameDeriv_eq hρ.ne' hp
    rw [h, hf'.frameDeriv_eq hρ.ne' hq] at h2
    linarith [mul_left_cancel₀ (inv_ne_zero hρ.ne') h2]
  have h2 := hf.field_apply p hp
  rw [h, hf'.field_apply q hq, ← h1, smul_right_inj (div_ne_zero hσ two_ne_zero)] at h2
  exact Prod.ext (Complex.ext (congrFun h2 0).symm (congrFun h2 1).symm)
    (mul_left_cancel₀ (neg_ne_zero.2 two_ne_zero) (congrFun h2 2)).symm

/-- **Flat balls about different zeros are disjoint.** -/
theorem disjoint_target [T2Space M] (hf : F.IsFlatZero σ ρ f) (hf' : F.IsFlatZero σ' ρ f')
    (hρ : 0 < ρ) (hσ : σ ≠ 0) (h : f 0 ≠ f' 0) : Disjoint f.target f'.target := by
  have hs : f'.source = f.source := hf'.source_eq.trans hf.source_eq.symm
  have h1 {p : ℂ × ℝ} (hp : p ∈ f.source) (hp' : f p ∈ f'.target) : f p = f' p := by
    have h2 := hf.eq_of_apply_eq hf' hρ hσ hp (f'.map_target hp') (f'.right_inv hp').symm
    exact (f'.right_inv hp').symm.trans (congrArg f' h2.symm)
  have h2 : IsOpen (f.source ∩ (fun p => (f p, f' p)) ⁻¹' (diagonal M)ᶜ) :=
    (f.continuousOn.prodMk (hs ▸ f'.continuousOn)).isOpen_inter_preimage f.open_source
      isClosed_diagonal.isOpen_compl
  refine disjoint_left.2 fun x hx hx' => h ?_
  have h3 : f.source ⊆ f.source ∩ f ⁻¹' f'.target :=
    hf.convex_source.isPreconnected.subset_left_of_subset_union
      (f.isOpen_inter_preimage f'.open_target) h2
      (disjoint_left.2 fun p hp hp' => hp'.2 (h1 hp.1 hp.2)) (fun p hp => ?_)
      ⟨f.symm x, f.map_target hx, f.map_target hx, by rwa [mem_preimage, f.right_inv hx]⟩
  · have h0 : 0 ∈ f.source := by simp [hf.source_eq]
    exact h1 h0 (h3 h0).2
  · by_cases h4 : f p = f' p
    · exact .inl ⟨hp, by rw [mem_preimage, h4]; exact f'.map_source (hs ▸ hp)⟩
    · exact .inr ⟨hp, h4⟩

end SeibergWitten.HeegaardPlug.ExactField.IsFlatZero
