/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPieces
import Canon.Lemmas.Teichmuller.Penner.PantsReflection
import Canon.Lemmas.Teichmuller.Penner.WPTwistField

/-!
# Partners of the ends of the pieces, and the reflection

Every end of a piece has a partner, the next turn.  Equal feet of two partners on the axis of an
end give the same reflection; when this is so at both sides of every curve, all pieces have one
reflection, which normalises the holonomy and gives the reflection of the surface.

## Main statements

* `Teichmuller.Penner.reflMat_eq_or_eq_neg_of_footCoord_eq`: **equal feet, equal reflections**.
* `Teichmuller.Penner.exists_piece_partners`: **the partners and the reflection of the surface**.
-/

open UpperHalfPlane Topology Filter Set Matrix MeasureTheory FareySet
  FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {κ : Type*} {c : κ → C(Circle, S)} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))

include hdet hsgn

/-- **Equal feet give equal reflections.** -/
theorem reflMat_eq_or_eq_neg_of_footCoord_eq {g h h' : G} {y : ι → ℝ}
    (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|) (hh : (ρ g y * ρ h y - ρ h y * ρ g y).det < 0)
    (hh' : (ρ g y * ρ h' y - ρ h' y * ρ g y).det < 0) {b : C}
    (e : footCoord T B ρ g b h y = footCoord T B ρ g b h' y) :
    reflMat (ρ g y) (ρ h y) = reflMat (ρ g y) (ρ h' y) ∨
      reflMat (ρ g y) (ρ h y) = -reflMat (ρ g y) (ρ h' y) := by
  obtain ⟨ε, a, s, hε, hs, hsa, hsq, hA2, hdec⟩ := exists_hyperbolic_decomp (hdet g y) (hyp y)
  set A := axisMat (ρ g y)
  have hA : A 0 0 + A 1 1 = 0 := axisMat_trace _
  set v := logVec T B y b
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : ∀ (t : ℝ) (w : Fin 2 → ℝ), A *ᵥ w = t • w →
      ρ g y *ᵥ w = (ε * (a + 2 * s * t)) • w := fun t w hw => by
    have h1 : ρ g y = ε • (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * s) • A) := by
      rw [← hdec, smul_smul, hεε, one_smul]
    rw [h1, smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hw, smul_smul,
      ← add_smul, smul_smul]
  set ep := endPlus A v
  set em := endMinus A v
  have hep := hM _ ep (mulVec_endPlus hA hA2 v)
  have hem := hM _ em (mulVec_endMinus hA hA2 v)
  obtain ⟨hep0, hem0⟩ := endPlus_ne_zero (axisForm_ne_zero hdet hsgn hyp y b)
  set μ := ε * (a + 2 * s * (1 / 2))
  have hμν : ε * (a + 2 * s * -(1 / 2)) = μ⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    linear_combination (a ^ 2 - s ^ 2) * hεε + hsq
  have hμ0 : μ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (by linarith)
  have hμ : μ * μ ≠ 1 := by
    have h1 : 1 < a + 2 * s * (1 / 2) := by nlinarith
    rw [show μ * μ = (a + 2 * s * (1 / 2)) * (a + 2 * s * (1 / 2)) by
      linear_combination (a + 2 * s * (1 / 2)) ^ 2 * hεε]
    exact (one_lt_mul h1.le h1).ne'
  rw [hμν] at hem
  have hne : det (of ![ep, em]) ≠ 0 := fun h0 => by
    have p0 := congrFun hep 0
    have p1 := congrFun hep 1
    have m0 := congrFun hem 0
    have m1 := congrFun hem 1
    simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at p0 p1 m0 m1
    simp only [det_pair] at h0
    have hd : μ - μ⁻¹ ≠ 0 := sub_ne_zero.2 fun e' => hμ (by
      conv_lhs => arg 2; rw [e']
      exact mul_inv_cancel₀ hμ0)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hem0
    refine mul_ne_zero hd hi ?_
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hep0
    refine mul_left_cancel₀ hk ?_
    fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, mul_zero]
    · linear_combination -em 0 * p0 + ep 0 * m0 - ρ g y 0 1 * h0
    · linear_combination -em 0 * p1 + ep 0 * m1 + (μ⁻¹ - ρ g y 1 1) * h0
    · linear_combination -em 1 * p0 + ep 1 * m0 + (ρ g y 0 0 - μ⁻¹) * h0
    · linear_combination -em 1 * p1 + ep 1 * m1 + ρ g y 1 0 * h0
  have hnd : ∀ k, (ρ g y * ρ k y - ρ k y * ρ g y).det < 0 →
      det (of ![ρ k y *ᵥ em, em]) ≠ 0 ∧ det (of ![ep, ρ k y *ᵥ ep]) ≠ 0 := fun k hk => by
    have h := det_commutator_mul_sq (ρ g y) (ρ k y) hep hem
    have h0 : (ρ g y * ρ k y - ρ k y * ρ g y).det * det (of ![ep, em]) ^ 2 ≠ 0 :=
      mul_ne_zero hk.ne (pow_ne_zero 2 hne)
    rw [h] at h0
    exact ⟨fun z => h0 (by rw [z]; ring), fun z => h0 (by rw [z]; ring)⟩
  obtain ⟨d1, d2⟩ := hnd h hh
  obtain ⟨d1', d2'⟩ := hnd h' hh'
  refine reflMat_eq_or_eq_neg_of_foot (hdet g y) (hdet h' y) (hdet h y) hh' hh hep hem hμ hμ0 hne
    d2' d2 ?_
  rw [abs_div, abs_div]
  refine Real.log_injOn_pos (div_pos (abs_pos.2 d1') (abs_pos.2 d2'))
    (div_pos (abs_pos.2 d1) (abs_pos.2 d2)) ?_
  rw [Real.log_div (abs_ne_zero.2 d1') (abs_ne_zero.2 d2'),
    Real.log_div (abs_ne_zero.2 d1) (abs_ne_zero.2 d2)]
  simp only [footCoord] at e
  linarith

omit hsgn in
/-- An element whose commutator with another has negative determinant moves the coset of the
powers of the other. -/
theorem smul_coset_ne (hmul : ∀ y a b, ρ (a * b) y = ρ a y * ρ b y ∨ ρ (a * b) y = -(ρ a y * ρ b y))
    {g h : G} {y : ι → ℝ} (hh : (ρ g y * ρ h y - ρ h y * ρ g y).det < 0) :
    h • ((1 : G) : G ⧸ Subgroup.zpowers g) ≠ ((1 : G) : G ⧸ Subgroup.zpowers g) := by
  intro e
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
    Subgroup.inv_mem_iff] at e
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 e
  have h1 := hmul y g (g ^ m)
  have h2 := hmul y (g ^ m) g
  rw [((Commute.refl g).zpow_right m).eq] at h1
  have hsym : ρ g y * ρ (g ^ m) y = ρ (g ^ m) y * ρ g y ∨
      ρ g y * ρ (g ^ m) y = -(ρ (g ^ m) y * ρ g y) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h2] at h1
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
    · exact Or.inr (by rw [h1, neg_neg])
    · exact Or.inl (neg_injective h1).symm
  rcases hsym with e' | e' <;> rw [e'] at hh
  · simp at hh
  · rw [← neg_add', Matrix.det_neg, ← two_smul ℝ, det_smul, det_mul, hdet, hdet,
      Fintype.card_fin] at hh
    norm_num at hh

/-- **The partners and the reflection of the surface.**  Every end of a piece has a partner that
keeps the piece, the next turn; if at some lambda lengths the reflections at the two sides of
every curve agree, there a reflection of the surface keeps the lambda lengths. -/
theorem exists_piece_partners [Finite κ] [Finite ι] (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hc : IsPantsSystem c) {l : κ → C(ℝ, E)} {γ : κ → G}
    (hl : ∀ i s, p (l i s) = c i (Circle.exp (2 * Real.pi * s))) {A₀ A₁ : Set E → G}
    (hA : IsPieceGenerators T B j hdet c l γ A₀ A₁) :
    ∃ h : Set E → G → G,
      (∀ R N, IsPiece p c R → IsPieceEnd cusp l γ R N →
        (fun e => h R N • e) '' R = R ∧
        (∀ y, (ρ N y * ρ (h R N) y - ρ (h R N) y * ρ N y).det < 0) ∧
        ∃ (R₀ : Set E) (σ : G), IsPiece p c R₀ ∧ (fun e => σ • e) '' R₀ = R ∧
          ∃ XY ∈ ({(A₀ R₀, A₁ R₀), (A₁ R₀, A₀ R₀), (A₀ R₀ * A₁ R₀, A₀ R₀)} : Set (G × G)),
            (N = σ * XY.1 * σ⁻¹ ∨ N = σ * XY.1⁻¹ * σ⁻¹) ∧ h R N = σ * XY.2 * σ⁻¹) ∧
      ∀ z, (∀ i R R', IsPiece p c R → IsPiece p c R' → range (l i) ⊆ frontier R →
          range (l i) ⊆ frontier R' →
          reflMat (ρ (γ i) z) (ρ (h R (γ i)) z) = reflMat (ρ (γ i) z) (ρ (h R' (γ i)) z) ∨
            reflMat (ρ (γ i) z) (ρ (h R (γ i)) z) = -reflMat (ρ (γ i) z) (ρ (h R' (γ i)) z)) →
        ∃ (m : S ≃ₜ S) (Θ : E ≃ₜ E) (φ : C ≃ C), (∀ e, m (p e) = p (Θ e)) ∧
          (∀ d, map Θ (cusp d) = cusp (φ d)) ∧
          (∀ u v w, sbtw u v w → sbtw (φ w) (φ v) (φ u)) ∧
          ∀ u v i, T.label s(u, v) = some i →
            |det (of ![logVec T B z (φ u), logVec T B z (φ v)])| =
              |det (of ![logVec T B z u, logVec T B z v])| := by
  classical
  have hq := T.isQuotientCoveringMap
  let : MulAction G {R : Set E // IsPiece p c R} :=
    { smul := fun g R => ⟨_, R.2.smul hq g⟩
      one_smul := fun R => Subtype.ext (by
        show (fun e => (1 : G) • e) '' R.1 = R.1
        simp)
      mul_smul := fun g g' R => Subtype.ext (by
        show (fun e => (g * g') • e) '' R.1 = (fun e => g • e) '' ((fun e => g' • e) '' R.1)
        rw [image_image]
        simp_rw [mul_smul]) }
  have hcoe : ∀ (g : G) (R : {R : Set E // IsPiece p c R}),
      (g • R).1 = (fun e => g • e) '' R.1 := fun g R => rfl
  obtain ⟨h₀, h₁, h₂⟩ := exists_partners (α := {R : Set E // IsPiece p c R}) (fun a => A₀ a.1)
    (fun a => A₁ a.1) (fun a N => IsPieceEnd cusp l γ a.1 N)
    (fun a g hg => hA.mem_closure a.1 g a.2 (congrArg Subtype.val hg))
    (fun a N g hN => hN.smul T g)
    (fun a N hN => by
      obtain ⟨σ, hσ, h⟩ := hA.end_eq a.1 N a.2 hN
      exact ⟨σ, Subtype.ext hσ, h⟩)
  let h : Set E → G → G := fun R N => if hR : IsPiece p c R then h₀ ⟨R, hR⟩ N else 1
  have hh : ∀ (a : {R : Set E // IsPiece p c R}) N, h a.1 N = h₀ a N := fun a N => dif_pos a.2
  have hmul : ∀ y a b, ρ (a * b) y = ρ a y * ρ b y ∨ ρ (a * b) y = -(ρ a y * ρ b y) :=
    fun y a b => holonomy_mul hsgn a b y
  have hneg : ∀ y, _ := fun y => h₂ (fun g => ρ g y) (fun g => hdet g y) (hmul y)
    fun a => hA.det_neg a.1 y a.2
  refine ⟨h, fun R N hR hN => ?_, fun z hz => ?_⟩
  · obtain ⟨b, σ, hσ, XY, hXY, hN', hh'⟩ := h₁ ⟨R, hR⟩ N hN
    have hY : XY.2 • b = b := by
      rcases hXY with rfl | rfl | rfl
      · exact Subtype.ext (hA.image_right b.1 b.2)
      · exact Subtype.ext (hA.image_left b.1 b.2)
      · exact Subtype.ext (hA.image_left b.1 b.2)
    rw [show h R N = h₀ ⟨R, hR⟩ N from hh ⟨R, hR⟩ N]
    refine ⟨?_, fun y => (hneg y).1 ⟨R, hR⟩ N hN, b.1, σ, b.2, congrArg Subtype.val hσ, XY, hXY,
      hN', hh'⟩
    have e : h₀ ⟨R, hR⟩ N • (⟨R, hR⟩ : {R : Set E // IsPiece p c R}) = ⟨R, hR⟩ := by
      conv_lhs => rw [hh', ← hσ, mul_smul, mul_smul, inv_smul_smul, hY, hσ]
    exact congrArg Subtype.val e
  obtain ⟨Φ, Δ, hM⟩ := exists_deckModel (hdet := hdet) hsgn hS hπ hL z
  obtain ⟨x, hx⟩ := hM.exists_isVectorModel
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨d₀, -, -, -⟩ := T.exists_three
  obtain ⟨R₁, hR₁, -⟩ := exists_isPiece_mem_cusp hS hx hM.isUniformization c d₀
  let L : {R : Set E // IsPiece p c R} → {R : Set E // IsPiece p c R} → G → Prop := fun a a' N =>
    ∃ i, N = γ i ∧ range (l i) ⊆ frontier a.1 ∧ range (l i) ⊆ frontier a'.1
  have hend : ∀ (a : {R : Set E // IsPiece p c R}) i, range (l i) ⊆ frontier a.1 →
      IsPieceEnd cusp l γ a.1 (γ i) := fun a i ha =>
    Or.inl ⟨i, 1, by simpa using ha, by simp⟩
  have hconn : ∀ P : {R : Set E // IsPiece p c R} → Prop,
      (∀ a a' N, L a a' N → ∀ g : G, (P (g • a) ↔ P (g • a'))) → ∀ a a', P a → P a' := by
    intro P hP a a' ha
    let Q : Set ℍ → Prop := fun V => ∃ b : {R : Set E // IsPiece p c R}, Φ '' b.1 = V ∧ P b
    have hQ : ∀ b : {R : Set E // IsPiece p c R}, Q (Φ '' b.1) ↔ P b := fun b =>
      ⟨fun ⟨b', e, hb'⟩ => Subtype.ext (Φ.injective.image_injective e) ▸ hb', fun hb => ⟨b, rfl, hb⟩⟩
    have him : ∀ b : {R : Set E // IsPiece p c R}, IsPiece (p ∘ Φ.symm) c (Φ '' b.1) := fun b =>
      b.2.image Φ fun e => congrArg p (Φ.symm_apply_apply e)
    refine (hQ a').1 ((iff_of_linked hM.isUniformization hc Q ?_ (him a).isOpen
      (him a).isPreconnected (him a).nonempty (him a).free (him a).frontier_over (him a').isOpen
      (him a').isPreconnected (him a').nonempty (him a').free (him a').frontier_over).1
      ((hQ a).2 ha))
    intro V W hV1 hV2 hV3 hV4 hV5 hW1 hW2 hW3 hW4 hW5 i m hm hmV hmW
    let bV : {R : Set E // IsPiece p c R} := ⟨_, IsPiece.preimage ⟨hV1, hV2, hV3, hV4, hV5⟩⟩
    let bW : {R : Set E // IsPiece p c R} := ⟨_, IsPiece.preimage ⟨hW1, hW2, hW3, hW4, hW5⟩⟩
    rw [show V = Φ '' bV.1 from (Φ.image_preimage V).symm,
      show W = Φ '' bW.1 from (Φ.image_preimage W).symm, hQ, hQ]
    -- the translate of the standard lift
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (show p (Φ.symm (m 0)) = p (l i 0) by
      rw [hl]
      exact hm 0)
    have hgl : ∀ s, g • l i s = Φ.symm (m s) := congrFun (hq.isCoveringMap.eq_of_comp_eq
      (g₁ := fun s => g • l i s) (g₂ := fun s => Φ.symm (m s))
      ((hq.toContinuousConstSMul.continuous_const_smul g).comp (l i).continuous)
      (Φ.symm.continuous.comp m.continuous) (funext fun s => by
        simp only [Function.comp_apply]
        rw [hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, hl]
        exact (hm s).symm) 0 hg)
    have hfront : ∀ b : {R : Set E // IsPiece p c R}, range m ⊆ frontier (Φ '' b.1) →
        range (l i) ⊆ frontier (g⁻¹ • b).1 := by
      intro b hb
      have := hq.toContinuousConstSMul
      rw [hcoe, show (fun e => g⁻¹ • e) '' b.1 = Homeomorph.smul g⁻¹ '' b.1 from rfl,
        ← Homeomorph.image_frontier]
      rintro _ ⟨s, rfl⟩
      have h' := hb (mem_range_self s)
      rw [← Φ.image_frontier, ← Φ.apply_symm_apply (m s), Φ.injective.mem_set_image] at h'
      exact ⟨_, h', show g⁻¹ • Φ.symm (m s) = l i s by rw [← hgl, inv_smul_smul]⟩
    have h' := hP (g⁻¹ • bV) (g⁻¹ • bW) (γ i) ⟨i, rfl,
      hfront bV (by rwa [show Φ '' bV.1 = V from Φ.image_preimage V]),
      hfront bW (by rwa [show Φ '' bW.1 = W from Φ.image_preimage W])⟩ g
    rwa [smul_inv_smul, smul_inv_smul] at h'
  obtain ⟨J, hJd, hJJ, hnorm, hinv⟩ := (hneg z).2 L
    (fun a a' N => fun ⟨i, hN, ha, ha'⟩ => hN ▸ ⟨hend a i ha, hend a' i ha'⟩)
    (fun a a' N => fun ⟨i, hN, ha, ha'⟩ => by
      have h' := hz i a.1 a'.1 a.2 a'.2 ha ha'
      rw [hh, hh] at h'
      exact hN ▸ h')
    hconn ⟨⟨R₁, hR₁⟩⟩
  refine exists_reflection_of_normalises hx hdet hsgn hJd hJJ hnorm fun d => ?_
  -- the reflection at a cusp
  obtain ⟨R, hR, hRd⟩ := exists_isPiece_mem_cusp hS hx hM.isUniformization c d
  obtain ⟨n', T₁, π', hpat⟩ := T.exists_isPatternUnder hS.isOfType
  obtain ⟨N, hN, hN'⟩ := hpat.exists_stabilizer_eq_zpowers d
  have hN1 : N ≠ 1 := fun e => one_ne_zero (hN' 1 (by rw [_root_.zpow_one, e]))
  have hfix : ∀ g : G, g • d = d ↔ g ∈ Subgroup.zpowers N := fun g => by
    rw [← hN, MulAction.mem_stabilizer_iff]
  obtain ⟨δ, htr, hδ⟩ := hinv ⟨R, hR⟩ N (Or.inr ⟨d, hRd, hfix⟩)
  set v := logVec T B z d
  obtain ⟨s, hs, hv⟩ := hsgn N d
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hNv : ρ N z *ᵥ v = s • v := by
    have := congrArg (s • ·) (hv z)
    rw [(hfix N).2 (Subgroup.mem_zpowers N), smul_smul, hss, one_smul] at this
    exact this.symm
  have hne : ρ N z ≠ 1 ∧ ρ N z ≠ -1 := by
    constructor <;> intro e <;> refine hN1 (hM.eq_of_smul_eq (z := UpperHalfPlane.I) ?_)
    · rw [show slHolonomy hdet z N = 1 from Subtype.ext e, one_smul,
        ← Φ.apply_symm_apply UpperHalfPlane.I, ← hM.map_smul, one_smul]
    · rw [show slHolonomy hdet z N = -1 from Subtype.ext e, neg_smul_eq, one_smul,
        ← Φ.apply_symm_apply UpperHalfPlane.I, ← hM.map_smul, one_smul]
  have hXd : (ρ δ z * J).det = -1 := by rw [det_mul, hdet, hJd, one_mul]
  obtain ⟨s', hs', hv'⟩ := hsgn δ⁻¹ d
  refine ⟨δ⁻¹, ?_⟩
  have key := mulVec_eq_or_eq_neg_of_inverts (hdet N z) hne (logVec_ne_zero z d) hss hNv hXd htr hδ
  have hJv : J *ᵥ v = (ρ δ z).adjugate *ᵥ v ∨ J *ᵥ v = -((ρ δ z).adjugate *ᵥ v) := by
    have e : (ρ δ z).adjugate *ᵥ ((ρ δ z * J) *ᵥ v) = J *ᵥ v := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.one_mul]
    rcases key with k | k <;> rw [k] at e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [← e, mulVec_neg])
  have hadj : (ρ δ z).adjugate *ᵥ v = logVec T B z (δ⁻¹ • d) ∨
      (ρ δ z).adjugate *ᵥ v = -logVec T B z (δ⁻¹ • d) := by
    rw [hv' z]
    rcases map_inv_eq_or_neg (fun g => hdet g z) (hmul z) δ with e | e <;>
      rcases hs' with rfl | rfl <;> simp [e, v, neg_mulVec]
  rcases hJv with h1 | h1 <;> rcases hadj with h2 | h2 <;> rw [h2] at h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact Or.inr h1
  · exact Or.inl (by rw [h1, neg_neg])

end Teichmuller.Penner
