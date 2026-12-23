/-
The plan of a disc for thinner strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# Thinner strips for the plan of a disc

The disc of a plan does not depend on the plug and on its handles. Therefore it can be used in a
plug with thinner strips, with another handle, and with shorter edges.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.of_le`: the plan in another plug.
-/

open HeegaardFloer Manifold Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)} {T L w d d' : ℝ}
  {F : PlugField o ι a b c thin T L} {F' : PlugField o ι a b c thin' T L} {H : Handle w d}
  {H' : Handle w d'} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε ε' δ δ' K κ ℓ l l' a₀ a₀' a₁ a₁' b₁ b₁' : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The plan of a disc in another plug, with thinner strips and with shorter edges. -/
theorem IsDiscPlan.of_le (h : IsDiscPlan F' H' P ν ε' δ' K κ ℓ l' a₀' a₁' b₁' q X)
    (hH : H.HasLongRay l a₀ a₁ b₁) (hd : 2 < d) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {K₁ ℓ₁ : ℝ} (hK : K ≤ K₁) (hδ : δ ≤ δ') (hℓ : ℓ₁ ∈ Ioc 0 ℓ) (hℓδ : 2 * K₁ * ℓ₁ ≤ δ) :
    IsDiscPlan F H P ν ε δ K₁ κ ℓ₁ l a₀ a₁ b₁ q X where
  toHasLongRay := hH
  circumference_pos := h.circumference_pos
  two_lt := hd
  mem_Ioc := hε
  isProductAt := hF
  one_le_bound := h.one_le_bound.trans hK
  exponent_pos := h.exponent_pos
  edge_mem_Ioc := ⟨hℓ.1, hℓ.2.trans h.edge_mem_Ioc.2⟩
  edge_le := by nlinarith [h.one_le_bound.trans hK, hℓ.1]
  collar j z hz := h.collar j z (hz.trans_le hδ)
  isSqueeze j := (h.isSqueeze j).mono hδ
  linearIndependent := h.linearIndependent
  contDiffOn j := (h.contDiffOn j).mono fun _ hz => ⟨hz.1, hz.2.trans_le hℓ.2⟩
  norm_le j z hz := by
    obtain ⟨-, h1, h2⟩ := h.norm_le j z ⟨hz.1, hz.2.trans_le hℓ.2⟩
    have h3 : |(X j z).im| ≤ K₁ * z.re := h1.trans (mul_le_mul_of_nonneg_right hK hz.1.le)
    have h4 : K₁ * z.re ≤ K₁ * ℓ₁ :=
      mul_le_mul_of_nonneg_left hz.2.le (zero_le_one.trans (h.one_le_bound.trans hK))
    exact ⟨by linarith, h3, h2.trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩
  mem_points_iff j z hz := h.mem_points_iff j z ⟨hz.1, hz.2.trans_le hℓ.2⟩
  nodup j z hz := h.nodup j z ⟨hz.1, hz.2.trans_le hℓ.2⟩
  contMDiffAt := h.contMDiffAt
  isCleanAt := h.isCleanAt
  finite := h.finite
  exists_limit := h.exists_limit

end SeibergWitten.HeegaardPlug
