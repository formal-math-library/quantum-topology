/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Lemmas.Teichmuller.Penner.DecoratedPoint
import Canon.Lemmas.Teichmuller.Penner.Isotopy

/-!
# A decorated point is determined by the lambda lengths of its vectors

Two models by vectors in the cyclic order of the cusps with the same lambda lengths along the
edges differ by one matrix of `SL(2, ℝ)`; the metrics are then isotopic, and the horocycles have
the same lengths, so the two points of the decorated Teichmüller space are equal.

## Main statements

* `Teichmuller.eq_of_period`: the width of a cusp fixes the scale of its coordinate.
* `Teichmuller.IsVectorModel.eq_of_abs_vecDet_eq`: the uniqueness.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- Two coordinates at one vector in which a map has period one and no shorter period give the
vector the same scale. -/
theorem eq_of_period {S : Type*} (f : ℍ → S) {g g' : SL(2, ℝ)} {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') {v : ℝ × ℝ} (hg : mobVec g (t, 0) = v ∨ mobVec g (t, 0) = -v)
    (hg' : mobVec g' (t', 0) = v ∨ mobVec g' (t', 0) = -v)
    (h1 : ∀ z : ℍ, f (g • ((1 : ℝ) +ᵥ z)) = f (g • z))
    (h1' : ∀ z : ℍ, f (g' • ((1 : ℝ) +ᵥ z)) = f (g' • z))
    (h2 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, f (g • (τ +ᵥ z)) ≠ f (g • z))
    (h2' : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, f (g' • (τ +ᵥ z)) ≠ f (g' • z)) : t = t' := by
  set K := g⁻¹ * g' with hK
  have hK' : mobVec K (t', 0) = (t, 0) ∨ mobVec K (t', 0) = -(t, 0) := by
    have e : mobVec g⁻¹ (mobVec g (t, 0)) = (t, 0) := by
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
    rw [hK, mobVec_mul]
    rcases hg with h | h <;> rcases hg' with h' | h' <;> rw [h] at e <;> rw [h']
    · exact Or.inl e
    · exact Or.inr (by rw [mobVec_neg, e])
    · exact Or.inr (by rw [mobVec_neg] at e; rw [← e, neg_neg])
    · exact Or.inl e
  have hK10 : K 1 0 = 0 := by
    rcases hK' with h | h <;>
      · have := congrArg Prod.snd h
        simpa [mobVec, ht'.ne'] using this
  have hK00 : K 0 0 ^ 2 * t' ^ 2 = t ^ 2 := by
    rw [← mul_pow]
    rcases hK' with h | h <;>
      · have := congrArg Prod.fst h
        simp [mobVec] at this
        rw [this]
        try ring
  set a := K 0 0 ^ 2 with ha
  set β := K 0 0 * K 0 1
  have hKw : ∀ w : ℍ, ((K • w : ℍ) : ℂ) = (a : ℂ) * w + (β : ℂ) :=
    fun w => smul_coe_of_lower_left_eq_zero hK10 w
  have hg'K : ∀ w : ℍ, g' • w = g • K • w := fun w => by rw [hK, mul_smul, smul_inv_smul]
  have hshift : ∀ (r : ℝ) (w : ℍ), g' • (r +ᵥ w) = g • ((a * r) +ᵥ K • w) := by
    intro r w
    rw [hg'K]
    congr 1
    apply UpperHalfPlane.ext
    rw [hKw, coe_vadd, coe_vadd, hKw]
    push_cast
    ring
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
    rw [← e, zero_mul] at hK00
    exact (pow_ne_zero 2 ht.ne') hK00.symm
  have key : a = 1 := by
    rcases lt_trichotomy a 1 with h | h | h
    · obtain ⟨z, hz⟩ := h2 a ⟨ha0, h⟩
      refine absurd ?_ hz
      have := h1' (K⁻¹ • z)
      rwa [hshift, mul_one, hg'K, smul_inv_smul] at this
    · exact h
    · obtain ⟨z, hz⟩ := h2' (1 / a) ⟨by positivity, (div_lt_one ha0).2 h⟩
      refine absurd ?_ hz
      rw [hshift, mul_one_div_cancel ha0.ne', hg'K z]
      exact h1 _
  rw [key, one_mul] at hK00
  exact ((sq_eq_sq₀ ht'.le ht.le).1 hK00).symm

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {u u' : C → ℝ × ℝ} {Φ Φ' : E ≃ₜ ℍ} {x x' : DecoratedSpace j}

/-- **A decorated point is determined by the lambda lengths of its vectors.** -/
theorem IsVectorModel.eq_of_abs_vecDet_eq {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (B : Developing.BaseFace T) (hx : IsVectorModel T j u Φ x) (hx' : IsVectorModel T j u' Φ' x')
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hu' : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u' a) (u' c) (u' b))
    (hd : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| = |vecDet (u' a) (u' b)|) : x = x' := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨N, hN⟩ := exists_mobVec_eq_or_neg B hu hu' hd
  -- one action of the deck group on the upper half-plane
  choose D hD using hx.exists_matrix
  have hD' : ∀ a c, mobVec (N * D a * N⁻¹) (u' c) = u' (a • c) ∨
      mobVec (N * D a * N⁻¹) (u' c) = -u' (a • c) := by
    intro a c
    have key : mobVec N⁻¹ (mobVec N (u c)) = u c := by
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
    rw [mobVec_mul, mobVec_mul]
    rcases hN c with h | h <;> rw [h] at key
    · rw [key]
      rcases hD a c with h1 | h1 <;> rw [h1] <;> rcases hN (a • c) with h2 | h2 <;>
        simp [h2, mobVec_neg]
    · rw [mobVec_neg, neg_eq_iff_eq_neg] at key
      rw [key, mobVec_neg, mobVec_neg]
      rcases hD a c with h1 | h1 <;> rw [h1] <;> rcases hN (a • c) with h2 | h2 <;>
        simp [h2, mobVec_neg]
  let Θ : ℍ ≃ₜ E := (Φ.trans (Homeomorph.smul N)).symm
  have hΘ : ∀ e, Θ (N • Φ e) = e := fun e => (Φ.trans (Homeomorph.smul N)).symm_apply_apply e
  obtain ⟨h, hh, hcomp⟩ := T.exists_isotopicB_comp_eq
    (T.exists_ne_one_smul_eq_of_isOfType hS.isOfType) Θ Φ'.symm
    (fun a z => (N * D a * N⁻¹) • z)
    (fun a z => by
      obtain ⟨e, rfl⟩ := (Φ.trans (Homeomorph.smul N)).surjective z
      change Θ ((N * D a * N⁻¹) • N • Φ e) = a • Θ (N • Φ e)
      rw [hΘ, mul_smul, mul_smul, inv_smul_smul, ← hx.map_smul a (D a) (hD a), hΘ])
    (fun a z => Φ'.symm_apply_eq.2 (by
      rw [hx'.map_smul a _ (hD' a), Φ'.apply_symm_apply]))
  have hcomp' : ∀ w : ℍ, h (p (Φ.symm w)) = p (Φ'.symm (N • w)) := fun w => by
    have e := hcomp (N • w)
    have e1 := hΘ (Φ.symm w)
    rw [Φ.apply_symm_apply] at e1
    rwa [e1] at e
  obtain ⟨hp, hfor⟩ := hx.forget_eq
  obtain ⟨hp', hfor'⟩ := hx'.forget_eq
  refine DecoratedSpace.ext ?_ (funext fun q => Subtype.ext ?_)
  · rw [hfor, hfor']
    exact Quot.sound ⟨h, IsometryEquiv.constSMul N, hh.symm, funext hcomp'⟩
  -- the horocycles
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
  obtain ⟨q₁, g₁, t₁, hq₁, ht₁, hu₁, ⟨-, hper₁, hmin₁⟩, hlen₁⟩ := hx.exists_coordinate c
  obtain ⟨q₂, g₂, t₂, hq₂, ht₂, hu₂, ⟨-, hper₂, hmin₂⟩, hlen₂⟩ := hx'.exists_coordinate c
  have := T.cusp_neBot c
  obtain rfl : q₁ = q := Subtype.ext (tendsto_nhds_unique hq₁ (hc ▸ hpt c))
  obtain rfl : q₂ = q₁ := Subtype.ext (tendsto_nhds_unique hq₂ hq₁)
  rw [hlen₁, hlen₂]
  suffices t₁ = t₂ by rw [this]
  have htr : ∀ w : ℍ, (p ∘ Φ'.symm) ((N * g₁) • w) = h ((p ∘ Φ.symm) (g₁ • w)) := fun w => by
    rw [mul_smul]
    exact (hcomp' _).symm
  refine eq_of_period (p ∘ Φ'.symm) (g := N * g₁) (g' := g₂) ht₁ ht₂ (v := u' c) ?_ hu₂
    (fun z => by rw [htr, htr, hper₁]) hper₂ (fun τ hτ => ?_) hmin₂
  · rw [mobVec_mul]
    rcases hu₁ with h1 | h1 <;> rw [h1] <;> rcases hN c with h2 | h2 <;> simp [h2, mobVec_neg]
  · obtain ⟨z, hz⟩ := hmin₁ τ hτ
    exact ⟨z, by rw [htr, htr]; exact fun e => hz (h.injective e)⟩

end Teichmuller
