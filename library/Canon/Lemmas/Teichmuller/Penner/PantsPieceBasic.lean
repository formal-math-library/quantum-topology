/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.DeckMatrices
import Canon.Lemmas.Teichmuller.Penner.PantsLinked
import Canon.Lemmas.Teichmuller.Penner.WPFrame

/-!
# The pieces in the universal cover

A piece is an open connected set over the complement of the curves bounded over the curves.  A
developing homeomorphism carries the pieces to the components in the half-plane, the deck group
permutes them, every cusp lies in one, and an end of a piece is a translate of the deck element
of a curve at the boundary or a generator of the stabiliser of a cusp in the piece.

## Main definitions and statements

* `Teichmuller.Penner.IsPiece`, `IsPieceEnd`: pieces and their ends.
* `Teichmuller.Penner.IsPiece.smul`, `IsPieceEnd.smul`: the deck group permutes them.
* `Teichmuller.Penner.exists_isPiece_mem_cusp`: every cusp lies in a piece.
* `Teichmuller.Penner.exists_trans_fixing_cusp`: the parabolic of a cusp.
-/

open UpperHalfPlane Topology Filter Set Matrix FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {κ : Type*}

/-- A piece: an open connected set over the complement of the curves, bounded over the curves. -/
structure IsPiece (p : E → S) (c : κ → C(Circle, S)) (R : Set E) : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen R
  /-- The piece is connected. -/
  isPreconnected : IsPreconnected R
  /-- The piece is not empty. -/
  nonempty : R.Nonempty
  /-- No point is over the curves. -/
  free : ∀ e ∈ R, p e ∉ ⋃ i, range (c i)
  /-- The frontier is over the curves. -/
  frontier_over : ∀ e ∈ frontier R, p e ∈ ⋃ i, range (c i)

variable {p : E → S} {c : κ → C(Circle, S)} {R R' : Set E}

/-- A homeomorphism over the surface carries pieces to pieces. -/
theorem IsPiece.image {E' : Type*} [TopologicalSpace E'] {p' : E' → S} (hR : IsPiece p c R)
    (Φ : E ≃ₜ E') (hp' : ∀ e, p' (Φ e) = p e) : IsPiece p' c (Φ '' R) := by
  refine ⟨Φ.isOpenMap _ hR.isOpen, hR.isPreconnected.image _ Φ.continuous.continuousOn,
    hR.nonempty.image _, ?_, fun e he => ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    rw [hp']
    exact hR.free e he
  · rw [← Φ.image_frontier] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [hp']
    exact hR.frontier_over e' he'

/-- A piece in the half-plane carried back. -/
theorem IsPiece.preimage {Φ : E ≃ₜ ℍ} {R : Set ℍ} (hR : IsPiece (p ∘ Φ.symm) c R) :
    IsPiece p c (Φ ⁻¹' R) := by
  rw [← Φ.image_symm]
  exact hR.image Φ.symm fun z => rfl

/-- Two pieces that meet are equal. -/
theorem IsPiece.eq_of_inter_nonempty (hR : IsPiece p c R) (hR' : IsPiece p c R') (Φ : E ≃ₜ ℍ)
    (h : (R ∩ R').Nonempty) : R = R' := by
  have h1 := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have h2 := hR'.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  refine Φ.injective.image_injective (Teichmuller.eq_of_inter_nonempty h1.isOpen h1.isPreconnected
    h1.free h1.frontier_over h2.isOpen h2.isPreconnected h2.free h2.frontier_over ?_)
  obtain ⟨e, he, he'⟩ := h
  exact ⟨Φ e, mem_image_of_mem Φ he, mem_image_of_mem Φ he'⟩

variable {G : Type*} [Group G] [MulAction G E]

/-- A deck element carries pieces to pieces. -/
theorem IsPiece.smul (hp : IsQuotientCoveringMap p G) (hR : IsPiece p c R) (g : G) :
    IsPiece p c ((fun e => g • e) '' R) := by
  have := hp.toContinuousConstSMul
  exact hR.image (Homeomorph.smul g) fun e => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩

/-- An element that keeps one point of a piece in it keeps the piece. -/
theorem IsPiece.image_smul_eq (hp : IsQuotientCoveringMap p G) (hR : IsPiece p c R) (Φ : E ≃ₜ ℍ)
    {g : G} {e : E} (he : e ∈ R) (hge : g • e ∈ R) : (fun e => g • e) '' R = R :=
  (hR.smul hp g).eq_of_inter_nonempty hR Φ ⟨g • e, mem_image_of_mem _ he, hge⟩

variable {C : Type*} [MulAction G C]

/-- An end of a piece: the translate of the deck element of a curve at a boundary lift, or a
generator of the stabiliser of a cusp in the piece. -/
def IsPieceEnd (cusp : C → Filter E) (l : κ → C(ℝ, E)) (γ : κ → G) (R : Set E) (N : G) :
    Prop :=
  (∃ (i : κ) (g : G), (fun e => g • e) '' range (l i) ⊆ frontier R ∧ N = g * γ i * g⁻¹) ∨
    ∃ d, R ∈ cusp d ∧ ∀ a : G, a • d = d ↔ a ∈ Subgroup.zpowers N

variable [CircularOrder C] [SimplyConnectedSpace E] {cusp : C → Filter E} {ι : Type*}
  {T : IdealTriangulation G p cusp ι}

/-- The deck group carries ends to ends. -/
theorem IsPieceEnd.smul (T : IdealTriangulation G p cusp ι) {l : κ → C(ℝ, E)} {γ : κ → G} {N : G}
    (h : IsPieceEnd cusp l γ R N) (g : G) :
    IsPieceEnd cusp l γ ((fun e => g • e) '' R) (g * N * g⁻¹) := by
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  rcases h with ⟨i, a, ha, rfl⟩ | ⟨d, hd, hN⟩
  · refine Or.inl ⟨i, g * a, ?_, by group⟩
    rw [show (fun e => g • e) '' R = Homeomorph.smul g '' R from rfl, ← Homeomorph.image_frontier]
    rintro _ ⟨e, he, rfl⟩
    exact ⟨a • e, ha (mem_image_of_mem _ he), (mul_smul g a e).symm⟩
  · refine Or.inr ⟨g • d, by rw [← T.map_smul_cusp]; exact image_mem_map hd, fun a => ?_⟩
    have e : a • g • d = g • d ↔ (g⁻¹ * a * g) • d = d := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
    rw [e, hN, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    refine exists_congr fun k => ?_
    rw [conj_zpow, ← mul_right_inj g, ← mul_left_inj g⁻¹]
    constructor <;> intro h <;> rw [h] <;> group

variable {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ}
  {x : DecoratedSpace j} {Δ : Subgroup SL(2, ℝ)}

/-- **Every cusp lies in a piece.** -/
theorem exists_isPiece_mem_cusp [Finite κ] {g₀ k₀ : ℕ} (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hx : IsVectorModel T j u Φ x) (hp : IsUniformization Δ (p ∘ Φ.symm))
    (c : κ → C(Circle, S)) (d : C) : ∃ R, IsPiece p c R ∧ R ∈ cusp d := by
  have : T2Space Sbar := hS.1.t2Space
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨q, g, t, hq, ht, hu, -, -⟩ := hx.exists_coordinate d
  have hK : IsClosed (j '' ⋃ i, range (c i)) :=
    ((isCompact_iUnion fun i => isCompact_range (c i).continuous).image
      hS.2.1.continuous).isClosed
  have hev : ∀ᶠ e in cusp d, p e ∉ ⋃ i, range (c i) := by
    filter_upwards [hq (hK.isOpen_compl.mem_nhds fun ⟨s, _, hs⟩ => q.2 ⟨s, hs⟩)] with e he hmem
    exact he (mem_image_of_mem j hmem)
  have hmap : map Φ (cusp d) = comap (fun z => horoHeight z (u d)) (𝓝 0) := hx.map_cusp d
  have hu' : ∀ z, horoHeight z (u d) = t ^ 2 / (g⁻¹ • z).im := fun z => by
    have h := horoHeight_smul_fst g t (g⁻¹ • z)
    rw [smul_inv_smul] at h
    rcases hu with e | e
    · rwa [e] at h
    · rwa [e, horoHeight_neg] at h
  have hmem : {z : ℍ | (p ∘ Φ.symm) z ∉ ⋃ i, range (c i)} ∈ map Φ (cusp d) := by
    refine mem_of_superset (image_mem_map hev) ?_
    rintro _ ⟨e, he, rfl⟩
    simpa using he
  rw [hmap, mem_comap] at hmem
  obtain ⟨W, hW, hWsub⟩ := hmem
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  set Y := t ^ 2 / ε
  have hY : 0 < Y := div_pos (pow_pos ht 2) hε
  have hball : ∀ z ∈ cuspHoroball g Y, (p ∘ Φ.symm) z ∉ ⋃ i, range (c i) := fun z hz =>
    hWsub (hεW (by
      have h : Y < (g⁻¹ • z).im := hz
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      simp only [hu']
      rw [abs_of_pos (by positivity),
        div_lt_iff₀ (g⁻¹ • z).im_pos, ← div_lt_iff₀' hε]
      exact h))
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∈ cuspHoroball g Y :=
    ⟨g • (⟨⟨0, Y + 1⟩, show 0 < Y + 1 by linarith⟩ : ℍ),
      smul_mem_cuspHoroball.2 (show Y < Y + 1 from lt_add_one Y)⟩
  obtain ⟨R, hzR, h1, h2, h3, h4⟩ := exists_component hp (hball z₀ hz₀)
  refine ⟨Φ ⁻¹' R, IsPiece.preimage ⟨h1, h2, ⟨z₀, hzR⟩, h3, h4⟩, ?_⟩
  have hsub : cuspHoroball g Y ⊆ R :=
    mem_of_isPreconnected h1 h4 (isPreconnected_cuspHoroball g hY.le) hball ⟨z₀, hzR, hz₀⟩
  show R ∈ map Φ (cusp d)
  rw [hmap]
  refine mem_comap.2 ⟨Iio ε, Iio_mem_nhds hε, fun z hz => hsub ?_⟩
  have hz' : horoHeight z (u d) < ε := hz
  rw [hu', div_lt_iff₀ (g⁻¹ • z).im_pos, ← div_lt_iff₀' hε] at hz'
  exact hz'

/-- **The parabolic of a cusp.**  Some element of the group that moves a point fixes the vector of
the cusp up to sign. -/
theorem exists_trans_fixing_cusp (hx : IsVectorModel T j u Φ x)
    (hp : IsUniformization Δ (p ∘ Φ.symm)) (d : C) :
    ∃ δ ∈ Δ, (mobVec δ (u d) = u d ∨ mobVec δ (u d) = -u d) ∧ ∃ z : ℍ, δ • z ≠ z := by
  obtain ⟨q, g, t, -, -, hu, ⟨-, hper, -⟩, -⟩ := hx.exists_coordinate d
  obtain ⟨δ, hδ, hδ0⟩ := (hp.2.2.2 _ _).1 (hper UpperHalfPlane.I).symm
  have cov : IsCoveringMap (p ∘ Φ.symm) :=
    isCoveringMap_of_orbits Δ _ hp.2.1 hp.2.2.1 hp.2.2.2
  have hall : ∀ w : ℍ, δ • g • w = g • trans 1 • w := by
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun w => δ • g • w) (g₂ := fun w => g • trans 1 • w)
      ((continuous_const_smul δ).comp (continuous_const_smul g))
      ((continuous_const_smul g).comp (continuous_const_smul (trans 1)))
      (funext fun w => ?_) UpperHalfPlane.I (by rw [trans_smul_eq_vadd]; exact hδ0))
    show (p ∘ Φ.symm) (δ • g • w) = (p ∘ Φ.symm) (g • trans 1 • w)
    rw [hp.apply_smul hδ, trans_smul_eq_vadd, hper]
  have hfix : ∀ w : ℍ, ((g * trans 1 * g⁻¹)⁻¹ * δ) • w = w := fun w => by
    obtain ⟨v, rfl⟩ : ∃ v, g • v = w := ⟨g⁻¹ • w, smul_inv_smul g w⟩
    rw [mul_smul, hall, inv_smul_eq_iff, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨δ, hδ, ?_, g • UpperHalfPlane.I, fun e => ?_⟩
  · have hT : mobVec (g * trans 1 * g⁻¹) (u d) = u d := by
      have e : mobVec (g * trans 1 * g⁻¹) (mobVec g (t, 0)) = mobVec g (t, 0) := by
        rw [← mobVec_mul, inv_mul_cancel_right, mobVec_mul]
        simp [mobVec, trans_apply]
      rcases hu with h | h <;> rw [h] at e
      · exact e
      · rw [mobVec_neg] at e
        exact neg_injective e
    rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I (Eventually.of_forall hfix)
      with h | h
    · rw [inv_mul_eq_one] at h
      exact Or.inl (h ▸ hT)
    · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at h
      refine Or.inr ?_
      rw [h]
      conv_rhs => rw [← hT]
      simp [mobVec, Prod.ext_iff]
      constructor <;> ring
  · rw [hall, smul_left_cancel_iff] at e
    have := congrArg UpperHalfPlane.re e
    rw [trans_smul_re] at this
    linarith

end Teichmuller.Penner
