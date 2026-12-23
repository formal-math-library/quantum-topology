/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPieces
import Canon.Lemmas.Teichmuller.Penner.PantsSeamPartner
import Canon.Lemmas.Teichmuller.Penner.RegionPair

/-!
# The partner of a boundary element in every model

In every model the partner of a boundary element of a piece, or its inverse, is a seam partner of
the component: with the deck element it generates the elements keeping the component, it and
their product turn two other ends, and it moves the axis to an unlinked one.

## Main statements

* `Teichmuller.Penner.IsPieceGenerators.exists_chart_conj`: charts of translated pieces.
* `Teichmuller.Penner.IsPieceGenerators.exists_seam_data`: **the seam partner in a model**.
-/

open UpperHalfPlane Topology Filter Set Matrix MeasureTheory FareySet
  FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} {c : κ → C(Circle, S)} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  {hdet : ∀ g y, (ρ g y).det = 1} {l : κ → C(ℝ, E)} {γ : κ → G} {A₀ A₁ : Set E → G}
  {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
  (hP : IsPieceGenerators T B j hdet c l γ A₀ A₁) (hM : IsDeckModel T B j hdet y Φ Δ)

include hM

omit hP in
/-- The image of a translate in a model. -/
theorem IsDeckModel.image_smul (g : G) (R : Set E) :
    Φ '' ((fun e => g • e) '' R) = (fun z => slHolonomy hdet y g • z) '' (Φ '' R) := by
  rw [← image_comp, ← image_comp]
  exact image_congr fun e _ => hM.map_smul g e

omit hP in
/-- An element that keeps a piece keeps its component in a model. -/
theorem IsDeckModel.smul_mem_image {g : G} {R : Set E} (hg : (fun e => g • e) '' R = R) {z : ℍ}
    (hz : z ∈ Φ '' R) : slHolonomy hdet y g • z ∈ Φ '' R := by
  rw [← hg, hM.image_smul]
  exact mem_image_of_mem _ hz

include hP

/-- **Charts of translated pieces.** -/
theorem IsPieceGenerators.exists_chart_conj {R : Set E} (hR : IsPiece p c R) (g : G) :
    ∃ (q : ℍ → ℂ) (F : Fin 3 → C(leftHalfPlane, ℍ)),
      IsPieceChart Δ (Φ '' ((fun e => g • e) '' R)) q ∧
      ∀ k, IsEndMap Δ (Φ '' ((fun e => g • e) '' R)) (fun z => toZero k (q z)) (F k)
        (pieceTurn (slHolonomy hdet y (g * A₀ R * g⁻¹)) (slHolonomy hdet y (g * A₁ R * g⁻¹)) k) := by
  obtain ⟨q, F, hq, hF⟩ := hP.exists_chart R y Φ Δ hR hM
  let Ψ : ℍ ≃ₜ ℍ := Homeomorph.smul (slHolonomy hdet y g)
  have himg : Ψ '' (Φ '' R) = Φ '' ((fun e => g • e) '' R) := (hM.image_smul g R).symm
  refine ⟨q ∘ Ψ.symm, fun k => (Ψ : C(ℍ, ℍ)).comp (F k), himg ▸ hq.map Ψ (fun N hN => ?_)
    (fun N hN => ?_), fun k => himg ▸ (hF k).map Ψ ?_ fun z => ?_⟩
  · exact ⟨_, Δ.mul_mem (Δ.mul_mem (hM.mem g) hN) (Δ.inv_mem (hM.mem g)), fun z => by
      show slHolonomy hdet y g • N • z = _
      rw [mul_smul, mul_smul, Homeomorph.smul_apply, inv_smul_smul]⟩
  · exact ⟨_, Δ.mul_mem (Δ.mul_mem (Δ.inv_mem (hM.mem g)) hN) (hM.mem g), fun z => by
      show slHolonomy hdet y g • _ = N • slHolonomy hdet y g • z
      rw [mul_smul, mul_smul, smul_inv_smul]⟩
  · fin_cases k
    · exact hM.mem _
    · exact hM.mem _
    · exact Δ.inv_mem (Δ.mul_mem (hM.mem _) (hM.mem _))
  · show slHolonomy hdet y g • _ = _ • slHolonomy hdet y g • z
    rw [hM.pieceTurn_smul, hM.pieceTurn_smul, ← hM.holonomy_mul_smul, ← hM.holonomy_mul_smul]
    congr 2
    fin_cases k <;> simp [mul_assoc]

variable [Finite κ] [T2Space S] (hc : IsPantsSystem c) {R₀ : Set E} (hR₀ : IsPiece p c R₀)
  {g₀ X Y N h : G} (hXY : (X, Y) ∈
    ({(A₀ R₀, A₁ R₀), (A₁ R₀, A₀ R₀), (A₀ R₀ * A₁ R₀, A₀ R₀)} : Set (G × G)))
  (hN : N = g₀ * X * g₀⁻¹ ∨ N = g₀ * X⁻¹ * g₀⁻¹) (hh : h = g₀ * Y * g₀⁻¹)
  (hneg : (ρ N y * ρ h y - ρ h y * ρ N y).det < 0)
  {i : κ} {m : C(ℝ, ℍ)} (hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s)
  (hmN : ∀ (n : ℤ) (s : ℝ), m (s + n) = slHolonomy hdet y N ^ n • m s)

include hc hR₀ hXY hN hh hneg hm hmN

/-- **The seam partner in a model.** -/
theorem IsPieceGenerators.exists_seam_data {gf : SL(2, ℝ)} {t b : ℝ} (ht : t ≠ 0)
    (hgf : ∀ w : ℍ, slHolonomy hdet y N • gf • w = gf • dil t • w)
    (hcone : ∀ z ∈ range m, |(gf⁻¹ • z).re| ≤ b * (gf⁻¹ • z).im) :
    ∃ h' : G, (h' = h ∨ h' = h⁻¹) ∧
      (fun e => h' • e) '' ((fun e => g₀ • e) '' R₀) = (fun e => g₀ • e) '' R₀ ∧
      (∀ δ ∈ Δ, ∀ z ∈ Φ '' ((fun e => g₀ • e) '' R₀), δ • z ∈ Φ '' ((fun e => g₀ • e) '' R₀) →
        ∃ w ∈ Subgroup.closure {slHolonomy hdet y N, slHolonomy hdet y h'},
          ∀ z : ℍ, δ • z = w • z) ∧
      (∀ Z ∈ ({slHolonomy hdet y h', slHolonomy hdet y N * slHolonomy hdet y h'} : Set SL(2, ℝ)),
        (∃ (g' : SL(2, ℝ)) (s : ℝ), s ≠ 0 ∧ (∀ w : ℍ, Z • g' • w = g' • trans s • w) ∧
          ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g' • w ∈ Φ '' ((fun e => g₀ • e) '' R₀)) ∨
        ∃ (i' : κ) (m' : C(ℝ, ℍ)) (M : SL(2, ℝ)),
          (∀ s, (p ∘ Φ.symm) (m' s) = turns (c i') s) ∧
          range m' ⊆ frontier (Φ '' ((fun e => g₀ • e) '' R₀)) ∧ range m' ≠ range m ∧ M ∈ Δ ∧
          (∀ (n : ℤ) (s : ℝ), m' (s + n) = M ^ n • m' s) ∧
          ((∀ z : ℍ, Z • z = M • z) ∨ ∀ z : ℍ, Z • z = M⁻¹ • z)) ∧
      0 < (gf⁻¹ * slHolonomy hdet y h' * gf) 0 0 * (gf⁻¹ * slHolonomy hdet y h' * gf) 0 1 *
        (gf⁻¹ * slHolonomy hdet y h' * gf) 1 0 * (gf⁻¹ * slHolonomy hdet y h' * gf) 1 1 := by
  obtain ⟨q, F, hq, hF⟩ := hP.exists_chart_conj hM hR₀ g₀
  obtain ⟨D, hDm, hDs, hDf⟩ := hM.exists_measurableSet
  set R := (fun e => g₀ • e) '' R₀ with hRdef
  have hR : IsPiece p c R := hR₀.smul T.isQuotientCoveringMap g₀
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  set A := g₀ * A₀ R₀ * g₀⁻¹ with hA
  set B' := g₀ * A₁ R₀ * g₀⁻¹ with hB
  obtain ⟨h', hh', hZ, hcl⟩ := exists_turns_of_partner (A := A) (B := B') (γ := 1)
    (X := g₀ * X * g₀⁻¹) (Y := g₀ * Y * g₀⁻¹) (N := N) (h := h) (by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hXY ⊢
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨by simp [hA, hB, mul_assoc], rfl⟩))
    (by simpa [mul_assoc] using hN) (by simpa using hh)
  -- the stabiliser
  have himage : ∀ {a b : G}, (fun e => a • e) '' R = R → (fun e => b • e) '' R = R →
      (fun e => (a * b) • e) '' R = R := fun {a b} ha hb => by
    conv_rhs => rw [← ha, ← hb, ← image_comp]
    exact image_congr fun e _ => mul_smul a b e
  have hinv : ∀ {a : G}, (fun e => a • e) '' R = R → (fun e => a⁻¹ • e) '' R = R := fun {a} ha => by
    conv_lhs => rw [← ha, ← image_comp]
    simp
  have hconj : ∀ {a : G}, (fun e => a • e) '' R₀ = R₀ →
      (fun e => (g₀ * a * g₀⁻¹) • e) '' R = R := fun {a} ha => by
    rw [hRdef, ← image_comp]
    conv_rhs => rw [← ha, ← image_comp]
    exact image_congr fun e _ => by simp [mul_smul]
  have hkeep : ∀ σ ∈ Subgroup.closure ({A, B'} : Set G), (fun e => σ • e) '' R = R := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [hconj (hP.image_left R₀ hR₀), hconj (hP.image_right R₀ hR₀)]
    | one => simp
    | mul a b _ _ ha hb => exact himage ha hb
    | inv a _ ha => exact hinv ha
  have hkeepT : ∀ k : Fin 3, (fun e => ![A, B', (A * B')⁻¹] k • e) '' R = R := fun k => by
    fin_cases k
    exacts [hkeep _ (Subgroup.subset_closure (Or.inl rfl)),
      hkeep _ (Subgroup.subset_closure (Or.inr rfl)), hinv (himage
        (hkeep _ (Subgroup.subset_closure (Or.inl rfl)))
        (hkeep _ (Subgroup.subset_closure (Or.inr rfl))))]
  have hh'R : (fun e => h' • e) '' R = R := by
    obtain ⟨σ, hσ, k, e | e⟩ := hZ h' (Or.inl rfl) <;> rw [e, one_mul]
    · exact himage (himage (hkeep σ hσ) (hkeepT k)) (hinv (hkeep σ hσ))
    · exact himage (himage (hkeep σ hσ) (hinv (hkeepT k))) (hinv (hkeep σ hσ))
  have hneg' : ((slHolonomy hdet y N : Matrix (Fin 2) (Fin 2) ℝ) * slHolonomy hdet y h' -
      (slHolonomy hdet y h' : Matrix (Fin 2) (Fin 2) ℝ) * slHolonomy hdet y N).det < 0 := by
    rcases hh' with rfl | rfl
    · exact hneg
    · rcases eq_or_eq_neg_of_forall_smul (A := slHolonomy hdet y h⁻¹)
          (B := (slHolonomy hdet y h)⁻¹) (hM.holonomy_inv_smul h) with e | e <;> rw [e]
      · rw [det_commutator_swap, det_commutator_inv, det_commutator_swap]
        exact hneg
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_sub',
          Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, det_commutator_swap, det_commutator_inv,
          det_commutator_swap]
        exact hneg
  have hturn : ∀ (Z : SL(2, ℝ)) (Z' : G), (∀ z : ℍ, Z • z = slHolonomy hdet y Z' • z) →
      Z' ∈ ({h', N * h'} : Set G) → ∃ (σ : SL(2, ℝ)) (k : Fin 3), σ ∈ Δ ∧
        (∀ z ∈ Φ '' R, σ • z ∈ Φ '' R) ∧
        ((∀ z : ℍ, Z • σ • z = σ • pieceTurn (slHolonomy hdet y A) (slHolonomy hdet y B') k • z) ∨
          ∀ z : ℍ, Z • σ • z =
            σ • (pieceTurn (slHolonomy hdet y A) (slHolonomy hdet y B') k)⁻¹ • z) := by
    intro Z Z' hZZ hmem
    obtain ⟨σ, hσ, k, hor⟩ := hZ Z' hmem
    refine ⟨slHolonomy hdet y σ, k, hM.mem σ, fun z hz => hM.smul_mem_image (hkeep σ hσ) hz, ?_⟩
    rcases hor with e | e <;> [left; right] <;> intro z <;>
      rw [hZZ, ← hM.holonomy_mul_smul, e, one_mul, inv_mul_cancel_right, hM.holonomy_mul_smul]
    · rw [hM.pieceTurn_smul]
    · rw [hM.holonomy_inv_smul]
      congr 1
      rw [inv_smul_eq_iff, ← hM.pieceTurn_smul, smul_inv_smul]
  refine ⟨h', hh', hh'R, fun δ hδ z hz hδz => ?_, fun Z hZmem => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hM.exists_eq δ hδ
    have hgR : (fun e => g • e) '' R = R := hM.image_eq_of_smul_mem hR hz (hg z ▸ hδz)
    have hg₀ : (fun e => (g₀⁻¹ * g * g₀) • e) '' R₀ = R₀ := by
      have e : (fun e => (g₀⁻¹ * g * g₀) • e) '' R₀ = (fun e => g₀⁻¹ • e) '' ((fun e => g • e) '' R) := by
        rw [hRdef, ← image_comp, ← image_comp]
        exact image_congr fun e _ => by simp [mul_smul]
      rw [e, hgR, hRdef, ← image_comp]
      simp
    have hgAB : g ∈ Subgroup.closure ({A, B'} : Set G) := by
      have h1 : ∀ σ ∈ Subgroup.closure ({A₀ R₀, A₁ R₀} : Set G),
          g₀ * σ * g₀⁻¹ ∈ Subgroup.closure ({A, B'} : Set G) := by
        intro σ hσ
        induction hσ using Subgroup.closure_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          exacts [Subgroup.subset_closure (Or.inl rfl), Subgroup.subset_closure (Or.inr rfl)]
        | one => simp
        | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
        | inv a _ ha => simpa [mul_assoc] using inv_mem ha
      have := h1 _ (hP.mem_closure R₀ _ hR₀ hg₀)
      simpa [mul_assoc] using this
    have hgN := hcl g hgAB
    rw [one_mul, inv_one, mul_one] at hgN
    suffices key : ∀ σ ∈ Subgroup.closure ({N, h'} : Set G),
        ∃ w ∈ Subgroup.closure {slHolonomy hdet y N, slHolonomy hdet y h'},
          ∀ z : ℍ, slHolonomy hdet y σ • z = w • z by
      obtain ⟨w, hw, e⟩ := key g hgN
      exact ⟨w, hw, fun z => (hg z).trans (e z)⟩
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨_, Subgroup.subset_closure ?_, fun z => rfl⟩
      rcases hx with rfl | rfl <;> simp
    | one => exact ⟨1, one_mem _, fun z => by
        rw [one_smul, ← Φ.apply_symm_apply z, ← hM.map_smul, one_smul]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu, ea⟩ := ha
      obtain ⟨v, hv, eb⟩ := hb
      exact ⟨u * v, mul_mem hu hv, fun z => by rw [hM.holonomy_mul_smul, eb, ea, mul_smul]⟩
    | inv a _ ha =>
      obtain ⟨u, hu, ea⟩ := ha
      exact ⟨u⁻¹, inv_mem hu, fun z => by
        rw [hM.holonomy_inv_smul, inv_smul_eq_iff, ea, smul_inv_smul]⟩
  · rcases hZmem with rfl | rfl
    · obtain ⟨σ, k, hσ, hσR, hX⟩ := hturn _ h' (fun z => rfl) (Or.inl rfl)
      exact exists_horoball_or_lift_of_turn hM.isUniformization hc hR'.isOpen hR'.isPreconnected
        hR'.free hR'.frontier_over hDm hDs hDf hq hF hm (hM.mem N) hmN hσ hσR hneg' hX
    · obtain ⟨σ, k, hσ, hσR, hX⟩ := hturn (slHolonomy hdet y N * slHolonomy hdet y h') (N * h')
        (fun z => by rw [mul_smul, hM.holonomy_mul_smul]) (Or.inr rfl)
      refine exists_horoball_or_lift_of_turn hM.isUniformization hc hR'.isOpen hR'.isPreconnected
        hR'.free hR'.frontier_over hDm hDs hDf hq hF hm (hM.mem N) hmN hσ hσR ?_ hX
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc _ _ (slHolonomy hdet y N :
          Matrix (Fin 2) (Fin 2) ℝ), ← Matrix.mul_sub, det_mul, (slHolonomy hdet y N).det_coe,
        one_mul]
      exact hneg'
  · exact unlinked_of_det_commutator_neg hM.isUniformization hc hm (hM.mem N) hmN (hM.mem h') hneg'
      ht hgf hcone

end Teichmuller.Penner
