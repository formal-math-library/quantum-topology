/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPieceBasic
import Canon.Lemmas.Teichmuller.Penner.PantsPieceModel
import Canon.Lemmas.Teichmuller.Penner.RegionCusp
import Canon.Lemmas.Teichmuller.Penner.RegionSign

/-!
# The generators of the pieces

Every piece in the universal cover has two deck elements that generate the elements keeping it,
such that every end of the piece is a translate, by an element keeping it, of one of the two, of
their product, or of an inverse.  In every model they are the turns at two ends of a chart of the
piece, so their commutator has negative determinant at every choice of lambda lengths.

## Main definitions and statements

* `Teichmuller.Penner.IsPieceGenerators`: generators of all pieces.
* `Teichmuller.Penner.exists_piece_generators`: **they exist**.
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

/-- Generators of the stabilisers of all pieces: they keep their piece and generate its
stabiliser, every end is conjugate to one of the three turns or its inverse, and in every model
they are the turns at two ends of a chart. -/
structure IsPieceGenerators (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (j : S → Sbar) {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hdet : ∀ g y, (ρ g y).det = 1)
    (c : κ → C(Circle, S)) (l : κ → C(ℝ, E)) (γ : κ → G) (A₀ A₁ : Set E → G) : Prop where
  /-- The first generator keeps the piece. -/
  image_left : ∀ R, IsPiece p c R → (fun e => A₀ R • e) '' R = R
  /-- The second generator keeps the piece. -/
  image_right : ∀ R, IsPiece p c R → (fun e => A₁ R • e) '' R = R
  /-- They generate the stabiliser. -/
  mem_closure : ∀ R (g : G), IsPiece p c R → (fun e => g • e) '' R = R →
    g ∈ Subgroup.closure {A₀ R, A₁ R}
  /-- Every end is a conjugate of a turn. -/
  end_eq : ∀ R N, IsPiece p c R → IsPieceEnd cusp l γ R N → ∃ σ : G,
    (fun e => σ • e) '' R = R ∧ ∃ X ∈ ({A₀ R, A₁ R, A₀ R * A₁ R} : Set G),
      N = σ * X * σ⁻¹ ∨ N = σ * X⁻¹ * σ⁻¹
  /-- In every model they are turns at ends. -/
  exists_chart : ∀ R y Φ Δ, IsPiece p c R → IsDeckModel T B j hdet y Φ Δ →
    ∃ (q : ℍ → ℂ) (F : Fin 3 → C(leftHalfPlane, ℍ)), IsPieceChart Δ (Φ '' R) q ∧
      ∀ k, IsEndMap Δ (Φ '' R) (fun z => toZero k (q z)) (F k)
        (pieceTurn (slHolonomy hdet y (A₀ R)) (slHolonomy hdet y (A₁ R)) k)
  /-- The commutator has negative determinant. -/
  det_neg : ∀ R y, IsPiece p c R → (ρ (A₀ R) y * ρ (A₁ R) y - ρ (A₁ R) y * ρ (A₀ R) y).det < 0

/-- The turns of two deck elements act as their holonomy. -/
theorem IsDeckModel.pieceTurn_smul {hdet : ∀ g y, (ρ g y).det = 1} {y : ι → ℝ} {Φ : E ≃ₜ ℍ}
    {Δ : Subgroup SL(2, ℝ)} (hM : IsDeckModel T B j hdet y Φ Δ) (a b : G) (k : Fin 3) (z : ℍ) :
    pieceTurn (slHolonomy hdet y a) (slHolonomy hdet y b) k • z =
      slHolonomy hdet y (![a, b, (a * b)⁻¹] k) • z := by
  fin_cases k
  · rfl
  · rfl
  · show (slHolonomy hdet y a * slHolonomy hdet y b)⁻¹ • z = slHolonomy hdet y (a * b)⁻¹ • z
    rw [hM.holonomy_inv_smul, inv_smul_eq_iff, mul_smul, ← hM.holonomy_mul_smul, smul_inv_smul]

variable (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))

include hsgn

/-- An element that fixes the vector of a cusp up to sign fixes the cusp. -/
theorem smul_eq_of_mulVec {g : G} {d : C} {y : ι → ℝ}
    (h : mobVec (slHolonomy hdet y g) (pennerVec T (fun i => Real.exp (y i)) B d) =
        pennerVec T (fun i => Real.exp (y i)) B d ∨
      mobVec (slHolonomy hdet y g) (pennerVec T (fun i => Real.exp (y i)) B d) =
        -pennerVec T (fun i => Real.exp (y i)) B d) : g • d = d := by
  by_contra hne
  refine det_logVec_ne_zero (T := T) (B := B) y hne ?_
  have h2 : pennerVec T (fun i => Real.exp (y i)) B (g • d) =
        pennerVec T (fun i => Real.exp (y i)) B d ∨
      pennerVec T (fun i => Real.exp (y i)) B (g • d) =
        -pennerVec T (fun i => Real.exp (y i)) B d := by
    rcases mobVec_holonomy hdet hsgn g y d with e | e <;> rcases h with h | h <;>
      simp only [slHolonomy] at h <;> rw [h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
    · exact Or.inr (neg_eq_iff_eq_neg.1 e.symm)
    · exact Or.inl (neg_injective e.symm)
  rcases h2 with h2 | h2 <;> simp [det_pair, logVec, h2] <;> ring

variable [Finite κ] {hdet} {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
  (hM : IsDeckModel T B j hdet y Φ Δ) (hc : IsPantsSystem c) {R : Set E} (hR : IsPiece p c R)

include hM hR

omit hsgn [Finite κ] in
/-- An element that carries one point of a piece into it in a model keeps the piece. -/
theorem IsDeckModel.image_eq_of_smul_mem {g : G} {z : ℍ} (hz : z ∈ Φ '' R)
    (h : slHolonomy hdet y g • z ∈ Φ '' R) : (fun e => g • e) '' R = R := by
  obtain ⟨e, he, rfl⟩ := hz
  rw [← hM.map_smul] at h
  exact hR.image_smul_eq T.isQuotientCoveringMap Φ he (Φ.injective.mem_set_image.1 h)

include hc

omit hsgn in
/-- A chart of a piece in a model, with the holonomy of two generators as turns. -/
theorem IsDeckModel.exists_generators [T2Space S] :
    ∃ (a b : G) (q : ℍ → ℂ) (F : Fin 3 → C(leftHalfPlane, ℍ)),
      (fun e => a • e) '' R = R ∧ (fun e => b • e) '' R = R ∧
      (∀ g : G, (fun e => g • e) '' R = R → g ∈ Subgroup.closure {a, b}) ∧
      IsPieceChart Δ (Φ '' R) q ∧ ∀ k, IsEndMap Δ (Φ '' R) (fun z => toZero k (q z)) (F k)
        (pieceTurn (slHolonomy hdet y a) (slHolonomy hdet y b) k) := by
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  obtain ⟨q, a', b', F, hqc, ha', hb', ha'R, hb'R, hgen, hF⟩ := exists_piece hM.isUniformization
    hc hR'.isOpen hR'.isPreconnected hR'.nonempty hR'.free hR'.frontier_over
  obtain ⟨a, ha⟩ := hM.exists_eq a' ha'
  obtain ⟨b, hb⟩ := hM.exists_eq b' hb'
  obtain ⟨z₀, hz₀⟩ := hR'.nonempty
  refine ⟨a, b, q, F, hM.image_eq_of_smul_mem hR hz₀ (ha z₀ ▸ ha'R z₀ hz₀),
    hM.image_eq_of_smul_mem hR hz₀ (hb z₀ ▸ hb'R z₀ hz₀), fun g hg => ?_, hqc,
    fun k => (hF k).congr ?_ fun z => ?_⟩
  · have hcl : ∀ h ∈ Subgroup.closure {a', b'}, ∃ g ∈ Subgroup.closure {a, b},
        ∀ z : ℍ, h • z = slHolonomy hdet y g • z := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨a, Subgroup.subset_closure (Or.inl rfl), ha⟩
        · exact ⟨b, Subgroup.subset_closure (Or.inr rfl), hb⟩
      | one => exact ⟨1, one_mem _, fun z => by
          rw [one_smul, ← Φ.apply_symm_apply z, ← hM.map_smul, one_smul]⟩
      | mul x x' _ _ hx hx' =>
        obtain ⟨g, hg, hgx⟩ := hx
        obtain ⟨g', hg', hgx'⟩ := hx'
        exact ⟨g * g', mul_mem hg hg', fun z => by
          rw [mul_smul, hgx', hgx, hM.holonomy_mul_smul]⟩
      | inv x _ hx =>
        obtain ⟨g, hg, hgx⟩ := hx
        exact ⟨g⁻¹, inv_mem hg, fun z => by
          rw [hM.holonomy_inv_smul, inv_smul_eq_iff, hgx, smul_inv_smul]⟩
    obtain ⟨e, he, rfl⟩ := hz₀
    have hge : slHolonomy hdet y g • Φ e ∈ Φ '' R := by
      rw [← hM.map_smul]
      exact mem_image_of_mem Φ (hg.subset (mem_image_of_mem (fun e => g • e) he))
    obtain ⟨h, hh, hgh⟩ := hgen _ (hM.mem g) _ (mem_image_of_mem Φ he) hge
    obtain ⟨g', hg', hgh'⟩ := hcl h hh
    rwa [hM.eq_of_smul_eq ((hgh (Φ e)).trans (hgh' (Φ e)))]
  · fin_cases k
    · exact hM.mem a
    · exact hM.mem b
    · exact Δ.inv_mem (Δ.mul_mem (hM.mem a) (hM.mem b))
  · fin_cases k
    · exact (ha z).symm
    · exact (hb z).symm
    · show (slHolonomy hdet y a * slHolonomy hdet y b)⁻¹ • z = (a' * b')⁻¹ • z
      rw [inv_smul_eq_iff, mul_smul, ← hb, ← ha, ← mul_smul, smul_inv_smul]

omit hsgn hc hR [Finite κ] in
/-- A chart of a piece in every model. -/
theorem IsDeckModel.exists_chart {a b : G} {q : ℍ → ℂ} {F : Fin 3 → C(leftHalfPlane, ℍ)}
    (hqc : IsPieceChart Δ (Φ '' R) q) (hF : ∀ k, IsEndMap Δ (Φ '' R) (fun z => toZero k (q z))
      (F k) (pieceTurn (slHolonomy hdet y a) (slHolonomy hdet y b) k))
    {y' : ι → ℝ} {Φ' : E ≃ₜ ℍ} {Δ' : Subgroup SL(2, ℝ)}
    (hM' : IsDeckModel T B j hdet y' Φ' Δ') :
    ∃ (q : ℍ → ℂ) (F : Fin 3 → C(leftHalfPlane, ℍ)), IsPieceChart Δ' (Φ' '' R) q ∧
      ∀ k, IsEndMap Δ' (Φ' '' R) (fun z => toZero k (q z)) (F k)
        (pieceTurn (slHolonomy hdet y' a) (slHolonomy hdet y' b) k) := by
  set Ψ := Φ.symm.trans Φ' with hΨ
  have himg : Ψ '' (Φ '' R) = Φ' '' R := by
    rw [← image_comp]
    exact image_congr fun e _ => by simp [hΨ]
  refine ⟨q ∘ Ψ.symm, fun k => (Ψ : C(ℍ, ℍ)).comp (F k), himg ▸ hqc.map Ψ (fun N hN => ?_)
    (fun N hN => ?_), fun k => himg ▸ (hF k).map Ψ ?_ fun z => ?_⟩
  · obtain ⟨g, hg⟩ := hM.exists_eq N hN
    exact ⟨_, hM'.mem g, fun z => by rw [hg]; exact hM.trans_smul hM' g z⟩
  · obtain ⟨g, hg⟩ := hM'.exists_eq N hN
    exact ⟨_, hM.mem g, fun z => by rw [hg]; exact hM.trans_smul hM' g z⟩
  · fin_cases k
    · exact hM'.mem a
    · exact hM'.mem b
    · exact Δ'.inv_mem (Δ'.mul_mem (hM'.mem a) (hM'.mem b))
  · rw [hM.pieceTurn_smul, hM'.pieceTurn_smul]
    exact hM.trans_smul hM' _ z

variable [T2Space S] {a b : G} {q : ℍ → ℂ} {F : Fin 3 → C(leftHalfPlane, ℍ)}
  (hqc : IsPieceChart Δ (Φ '' R) q)
  (hF : ∀ k, IsEndMap Δ (Φ '' R) (fun z => toZero k (q z)) (F k)
    (pieceTurn (slHolonomy hdet y a) (slHolonomy hdet y b) k))
include hqc hF

omit hsgn in
/-- The commutator of the generators in this model has negative determinant. -/
theorem IsDeckModel.det_neg : (ρ a y * ρ b y - ρ b y * ρ a y).det < 0 := by
  obtain ⟨D, hDm, hDs, hDf⟩ := hM.exists_measurableSet
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have h := det_commutator_pieceTurn_neg hM.isUniformization hc hR'.isOpen hR'.isPreconnected
    hR'.free hR'.frontier_over hDm hDs hDf (R := Φ '' R) (q := q) (A := slHolonomy hdet y a)
    (B := slHolonomy hdet y b) hqc (E := F) hF
  exact h

omit hsgn in
/-- The generators do not commute. -/
theorem IsDeckModel.mul_ne : a * b ≠ b * a := fun e => by
  have h := hM.det_neg hc hR hqc hF
  set A := slHolonomy hdet y a
  set A' := slHolonomy hdet y b
  have hAA : ρ a y * ρ b y = ρ b y * ρ a y ∨ ρ a y * ρ b y = -(ρ b y * ρ a y) := by
    rcases eq_or_eq_neg_of_forall_smul (A := A * A') (B := A' * A) fun z => by
      rw [mul_smul, mul_smul, ← hM.holonomy_mul_smul, e, hM.holonomy_mul_smul] with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  rcases hAA with e | e <;> rw [e] at h
  · simp at h
  · rw [← neg_add', Matrix.det_neg, ← two_smul ℝ, det_smul, det_mul, hdet, hdet, Fintype.card_fin] at h
    norm_num at h

omit hsgn in
/-- A boundary lift is a translate of a turn. -/
theorem IsDeckModel.end_eq_of_lift {l : κ → C(ℝ, E)} {γ : κ → G}
    (hl : ∀ i s, p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
    (hγ : ∀ i, γ i • l i 0 = l i 1) {i : κ} {g : G}
    (hgl : (fun e => g • e) '' range (l i) ⊆ frontier R) :
    ∃ (k : Fin 3) (σ : G), (fun e => σ • e) '' R = R ∧
      (g * γ i * g⁻¹ = σ * ![a, b, (a * b)⁻¹] k * σ⁻¹ ∨
        g * γ i * g⁻¹ = σ * (![a, b, (a * b)⁻¹] k)⁻¹ * σ⁻¹) := by
  have hq := T.isQuotientCoveringMap
  obtain ⟨D, hDm, hDs, hDf⟩ := hM.exists_measurableSet
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (g • l i s), Φ.continuous.comp
    ((hq.toContinuousConstSMul.continuous_const_smul g).comp (l i).continuous)⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by
    show p (Φ.symm (Φ (g • l i s))) = _
    rw [Φ.symm_apply_apply, hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, hl]
    rfl
  have hmR : range m ⊆ frontier (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    rw [← Φ.image_frontier]
    exact mem_image_of_mem Φ (hgl (mem_image_of_mem _ (mem_range_self s)))
  obtain ⟨N, hN, hNm⟩ := exists_deck_lift hM.isUniformization hm
  have hNact : ∀ z : ℍ, N • z = slHolonomy hdet y (g * γ i * g⁻¹) • z := by
    refine hM.isUniformization.smul_eq_smul hN (hM.mem _) (z := m 0) ?_
    rw [← _root_.zpow_one N, ← hNm 1 0]
    show Φ (g • l i (0 + ((1 : ℤ) : ℝ))) = slHolonomy hdet y _ • Φ (g • l i 0)
    rw [← hM.map_smul, mul_smul, mul_smul, inv_smul_smul, hγ]
    simp
  obtain ⟨k, x, hx, hxR, -, hk⟩ := exists_smul_eq_pieceTurn_of_lift hM.isUniformization hc
    hR'.isOpen hR'.isPreconnected hR'.free hR'.frontier_over hDm hDs hDf hm hmR hN hNm hqc hF
  obtain ⟨σ, hσ⟩ := hM.exists_eq x hx
  obtain ⟨z₀, hz₀⟩ := hR'.nonempty
  refine ⟨k, σ, hM.image_eq_of_smul_mem hR hz₀ (hσ z₀ ▸ hxR z₀ hz₀), ?_⟩
  rcases hk with h | h
  · refine Or.inl (eq_mul_inv_of_mul_eq (hM.eq_of_smul_eq (z := z₀) ?_))
    rw [hM.holonomy_mul_smul (g * γ i * g⁻¹) σ, ← hNact, ← hσ, h, hM.pieceTurn_smul, hσ,
      ← hM.holonomy_mul_smul]
  · refine Or.inr (eq_mul_inv_of_mul_eq (hM.eq_of_smul_eq (z := z₀) ?_))
    rw [hM.holonomy_mul_smul (g * γ i * g⁻¹) σ, ← hNact, ← hσ, h, hM.holonomy_mul_smul,
      hM.holonomy_inv_smul, hσ]
    congr 1
    rw [inv_smul_eq_iff, hM.pieceTurn_smul, smul_inv_smul]

/-- The generator of the stabiliser of a cusp in the piece is a translate of a turn. -/
theorem IsDeckModel.end_eq_of_cusp {d : C} {N : G} (hd : R ∈ cusp d)
    (hN : ∀ g : G, g • d = d ↔ g ∈ Subgroup.zpowers N) :
    ∃ (k : Fin 3) (σ : G), (fun e => σ • e) '' R = R ∧
      (N = σ * ![a, b, (a * b)⁻¹] k * σ⁻¹ ∨ N = σ * (![a, b, (a * b)⁻¹] k)⁻¹ * σ⁻¹) := by
  obtain ⟨D, hDm, hDs, hDf⟩ := hM.exists_measurableSet
  obtain ⟨x, hx⟩ := hM.exists_isVectorModel
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  obtain ⟨z₀, hz₀⟩ := hR'.nonempty
  set u := pennerVec T (fun i => Real.exp (y i)) B d
  have hu : u ≠ 0 := fun e => logVec_ne_zero (T := T) (B := B) y d (by
    rw [logVec, show pennerVec T (fun i => Real.exp (y i)) B d = 0 from e]
    simp)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, {z : ℍ | horoHeight z u < ε} ⊆ Φ '' R := by
    have h := image_mem_map (m := Φ) hd
    rw [hx.map_cusp, mem_comap] at h
    obtain ⟨W, hW, hWR⟩ := h
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨ε, hε, fun z hz => hWR (hεW ?_)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_neg_iff_pos.2 hε).trans_le (horoHeight_nonneg z u), hz⟩
  obtain ⟨k, x', hx', hx'R, hX, hall⟩ :=
    exists_pieceTurn_of_horoball hM.isUniformization hc hR'.isOpen hR'.isPreconnected hR'.free hR'.frontier_over
      hDm hDs hDf hqc hF hu hε hball (exists_trans_fixing_cusp hx hM.isUniformization d)
  obtain ⟨σ, hσ⟩ := hM.exists_eq x' hx'
  set τ := ![a, b, (a * b)⁻¹] k with hτ
  set X := σ * τ * σ⁻¹ with hXdef
  set X' := x' * pieceTurn (slHolonomy hdet y a) (slHolonomy hdet y b) k * x'⁻¹
  have hXact : ∀ z : ℍ, X' • z = slHolonomy hdet y X • z := fun z => by
    rw [hM.holonomy_mul_smul, hM.holonomy_mul_smul, hM.holonomy_inv_smul, mul_smul, mul_smul,
      hσ, hM.pieceTurn_smul]
    congr 2
    rw [inv_smul_eq_iff, hσ, smul_inv_smul]
  have hXd : X • d = d := by
    refine smul_eq_of_mulVec hdet hsgn (y := y) ?_
    have hneg : ∀ (M : SL(2, ℝ)) (v : ℝ × ℝ), mobVec (-M) v = -mobVec M v := fun M v => by
      simp [mobVec, Prod.ext_iff]
      constructor <;> ring
    rcases eq_or_eq_neg_of_forall_smul (A := slHolonomy hdet y X) (B := X')
      fun z => (hXact z).symm with e | e <;> rw [e]
    · exact hX
    · rw [hneg]
      rcases hX with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((hN X).1 hXd)
  obtain ⟨m', hm'⟩ := hall (slHolonomy hdet y N) (hM.mem N) (by
    have h := mobVec_holonomy hdet hsgn N y d
    rw [(hN N).2 (Subgroup.mem_zpowers N)] at h
    exact h)
  have hpow : ∀ (i : ℤ) (z : ℍ), X' ^ i • z = slHolonomy hdet y (X ^ i) • z := by
    intro i
    induction i using Int.induction_on with
    | zero => intro z; rw [_root_.zpow_zero, _root_.zpow_zero, one_smul, ← Φ.apply_symm_apply z,
        ← hM.map_smul, one_smul]
    | succ i ih => intro z; rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_smul, hXact, ih,
        ← hM.holonomy_mul_smul]
    | pred i ih => intro z; rw [_root_.zpow_sub_one, _root_.zpow_sub_one, mul_smul, ih,
        hM.holonomy_mul_smul, hM.holonomy_inv_smul]; congr 1; rw [inv_smul_eq_iff, hXact,
        smul_inv_smul]
  have hNX : N = X ^ m' := hM.eq_of_smul_eq ((hm' z₀).trans (hpow m' z₀))
  refine ⟨k, σ, hM.image_eq_of_smul_mem hR hz₀ (hσ z₀ ▸ hx'R z₀ hz₀), ?_⟩
  have hab := hM.mul_ne hc hR hqc hF
  have hN1 : N ≠ 1 := fun e => by
    rw [e, _root_.one_zpow] at hm
    have hτ1 : τ = 1 := by
      have := congrArg (fun w => σ⁻¹ * w * σ) hm.symm
      simpa [hXdef, mul_assoc] using this
    fin_cases k <;> simp [hτ] at hτ1
    · exact hab (by simp [hτ1])
    · exact hab (by simp [hτ1])
    · exact hab (by rw [← inv_inv b, ← eq_inv_of_mul_eq_one_right hτ1]; simp)
  have hmm : m' * m = 1 := by
    by_contra hne
    have h1 : N ^ (m * m' - 1) = 1 := by
      rw [_root_.zpow_sub_one, _root_.zpow_mul, hm, ← hNX, mul_inv_cancel]
    refine hN1 (hM.eq_of_smul_eq (z := z₀) ?_)
    rw [hM.isUniformization.smul_eq_of_zpow (hM.mem N) (sub_ne_zero.2 (mul_comm m m' ▸ hne))
        (z := z₀) ?_ z₀, ← Φ.apply_symm_apply z₀, ← hM.map_smul, one_smul]
    rw [← hM.holonomy_zpow_smul, h1, ← Φ.apply_symm_apply z₀, ← hM.map_smul, one_smul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with rfl | rfl
  · exact Or.inl (by simpa [hXdef, hτ] using hNX)
  · exact Or.inr (by simpa [hXdef, hτ, mul_assoc] using hNX)

omit hM hR hc hqc hF [T2Space S]

/-- **Generators of all pieces.** -/
theorem exists_piece_generators [Finite ι] (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hc : IsPantsSystem c) {l : κ → C(ℝ, E)} {γ : κ → G}
    (hl : ∀ i s, p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
    (hγ : ∀ i, γ i • l i 0 = l i 1) :
    ∃ A₀ A₁ : Set E → G, IsPieceGenerators T B j hdet c l γ A₀ A₁ := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨Φ, Δ, hM⟩ := exists_deckModel (hdet := hdet) hsgn hS hπ hL 0
  have key := fun (R : Set E) (hR : IsPiece p c R) => hM.exists_generators hc hR
  choose! A₀ A₁ q F h1 h2 h3 h4 h5 using key
  refine ⟨A₀, A₁, h1, h2, fun R g hR => h3 R hR g, fun R N hR hN => ?_,
    fun R y Φ' Δ' hR hM' => hM.exists_chart (h4 R hR) (h5 R hR) hM', fun R y hR => ?_⟩
  · suffices h : ∃ (k : Fin 3) (σ : G), (fun e => σ • e) '' R = R ∧
        (N = σ * ![A₀ R, A₁ R, (A₀ R * A₁ R)⁻¹] k * σ⁻¹ ∨
          N = σ * (![A₀ R, A₁ R, (A₀ R * A₁ R)⁻¹] k)⁻¹ * σ⁻¹) by
      obtain ⟨k, σ, hσ, h⟩ := h
      refine ⟨σ, hσ, ?_⟩
      fin_cases k
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), by simpa [or_comm] using h⟩
    rcases hN with ⟨i, g, hgl, rfl⟩ | ⟨d, hd, hN⟩
    · exact hM.end_eq_of_lift hc hR (h4 R hR) (h5 R hR) hl hγ hgl
    · exact hM.end_eq_of_cusp hsgn hc hR (h4 R hR) (h5 R hR) hd hN
  · obtain ⟨Φ', Δ', hM'⟩ := exists_deckModel (hdet := hdet) hsgn hS hπ hL y
    obtain ⟨q', F', hq', hF'⟩ := hM.exists_chart (h4 R hR) (h5 R hR) hM'
    exact hM'.det_neg hc hR hq' hF'

end Teichmuller.Penner
