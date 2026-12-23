/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.RegionPiece
import Canon.Lemmas.Teichmuller.Penner.WPFrame

/-!
# The deck group in the model of given lambda lengths

In the model of given lambda lengths the holonomy is a Fuchsian group isomorphic, as a group of
isometries, to the deck group.  Charts and end maps of pieces are topological: a homeomorphism of
the half-plane that carries one group to another carries them along.

## Main statements

* `Teichmuller.IsPieceChart.map`, `IsEndMap.map`: charts and ends in another model.
* `Teichmuller.Penner.exists_deckModel`: **the model and its group**.
* `Teichmuller.Penner.IsDeckModel.eq_of_smul_eq`: the holonomy is faithful on every point.
-/

open UpperHalfPlane Topology Filter Set Matrix MeasureTheory
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {Δ Δ' : Subgroup SL(2, ℝ)} {R : Set ℍ} {q : ℍ → ℂ} (Ψ : ℍ ≃ₜ ℍ)

/-- A chart of a piece in another model. -/
theorem IsPieceChart.map (hq : IsPieceChart Δ R q)
    (h : ∀ γ ∈ Δ, ∃ γ' ∈ Δ', ∀ z : ℍ, Ψ (γ • z) = γ' • Ψ z)
    (h' : ∀ γ' ∈ Δ', ∃ γ ∈ Δ, ∀ z : ℍ, Ψ (γ • z) = γ' • Ψ z) :
    IsPieceChart Δ' (Ψ '' R) (q ∘ Ψ.symm) := by
  have hmem : ∀ z : ℍ, z ∈ Ψ '' R ↔ Ψ.symm z ∈ R := fun z => by
    rw [← Homeomorph.preimage_symm, mem_preimage]
  refine ⟨fun z hz => hq.mem _ ((hmem z).1 hz), hq.continuousOn.comp Ψ.symm.continuous.continuousOn
    fun z hz => (hmem z).1 hz, fun z hz w hw => ?_, ?_, ?_, fun K hK hKc => ?_, ?_⟩
  · refine (hq.apply_eq_iff _ ((hmem z).1 hz) _ ((hmem w).1 hw)).trans ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, e⟩
      obtain ⟨γ', hγ', he⟩ := h γ hγ
      exact ⟨γ', hγ', by simpa [e] using (he (Ψ.symm z)).symm⟩
    · rintro ⟨γ', hγ', e⟩
      obtain ⟨γ, hγ, he⟩ := h' γ' hγ'
      exact ⟨γ, hγ, Ψ.injective (by simpa using (he (Ψ.symm z)).trans (by simp [e]))⟩
  · intro A _ _ _ f hf a₀ z hz hza
    obtain ⟨F, hF0, hF⟩ := hq.exists_lift A f hf a₀ _ ((hmem z).1 hz) hza
    exact ⟨(Ψ : C(ℍ, ℍ)).comp F, by simp [hF0], fun a =>
      ⟨mem_image_of_mem _ (hF a).1, by simpa using (hF a).2⟩⟩
  · intro A _ _ F F' hF hF' he a ha
    have e := hq.eq_of_lift A ((Ψ.symm : C(ℍ, ℍ)).comp F) ((Ψ.symm : C(ℍ, ℍ)).comp F')
      (fun b => (hmem _).1 (hF b)) (fun b => (hmem _).1 (hF' b)) he a
      (congrArg Ψ.symm ha)
    exact ContinuousMap.ext fun b => Ψ.symm.injective (DFunLike.congr_fun e b)
  · rw [preimage_comp, ← Homeomorph.preimage_symm, ← preimage_inter]
    exact (hq.isClosed_preimage K hK hKc).preimage Ψ.symm.continuous
  · intro γ' hγ' z hz hγz w hw
    obtain ⟨γ, hγ, he⟩ := h' γ' hγ'
    have e : ∀ u : ℍ, Ψ.symm (γ' • u) = γ • Ψ.symm u := fun u => Ψ.injective (by simp [he])
    rw [hmem, e] at hγz ⊢
    exact hq.smul_mem γ hγ _ ((hmem z).1 hz) hγz _ ((hmem w).1 hw)

/-- An end map in another model. -/
theorem IsEndMap.map {E : C(leftHalfPlane, ℍ)} {γ γ' : SL(2, ℝ)} (hE : IsEndMap Δ R q E γ)
    (hγ' : γ' ∈ Δ') (h : ∀ z : ℍ, Ψ (γ • z) = γ' • Ψ z) :
    IsEndMap Δ' (Ψ '' R) (q ∘ Ψ.symm) ((Ψ : C(ℍ, ℍ)).comp E) γ' :=
  ⟨fun w => mem_image_of_mem _ (hE.mem w), fun w => by simpa using hE.apply_eq w, hγ',
    fun w => by simp [hE.turn_eq, h]⟩

namespace Penner

open FareySet FareySet.IdealTriangulation FareySet.Developing

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))

/-- The holonomy as a special linear matrix. -/
def slHolonomy (hdet : ∀ g y, (ρ g y).det = 1) (y : ι → ℝ) (g : G) : SL(2, ℝ) :=
  ⟨ρ g y, hdet g y⟩

/-- A model of the lambda lengths `exp y` with the group `Δ` of its holonomy. -/
structure IsDeckModel (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T) (j : S → Sbar)
    {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hdet : ∀ g y, (ρ g y).det = 1) (y : ι → ℝ)
    (Φ : E ≃ₜ ℍ) (Δ : Subgroup SL(2, ℝ)) : Prop where
  /-- It is a model of the vectors. -/
  exists_isVectorModel :
    ∃ x : DecoratedSpace j, IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x
  /-- It uniformises the surface. -/
  isUniformization : IsUniformization Δ (p ∘ Φ.symm)
  /-- The holonomy lies in the group. -/
  mem : ∀ g, slHolonomy hdet y g ∈ Δ
  /-- The holonomy acts as the deck group. -/
  map_smul : ∀ g e, Φ (g • e) = slHolonomy hdet y g • Φ e
  /-- Every element of the group acts as the holonomy of a deck element. -/
  exists_eq : ∀ N ∈ Δ, ∃ g : G, ∀ z : ℍ, N • z = slHolonomy hdet y g • z

include hsgn in
/-- **The model and its group.** -/
theorem exists_deckModel [Finite ι] (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (y : ι → ℝ) : ∃ (Φ : E ≃ₜ ℍ) (Δ : Subgroup SL(2, ℝ)), IsDeckModel T B j hdet y Φ Δ := by
  obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp (y i)) fun i => Real.exp_pos _
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  refine ⟨Φ, Δ, ⟨x, hx⟩, hΔ, fun g => (hmem _).2 ⟨g, mobVec_holonomy hdet hsgn g y⟩,
    holonomy_smul_eq hdet hsgn hx, fun N hN => ?_⟩
  obtain ⟨g, hg⟩ := (hmem N).1 hN
  refine ⟨g, fun z => ?_⟩
  rw [← Φ.apply_symm_apply z, ← hx.map_smul g N hg, holonomy_smul_eq hdet hsgn hx]
  rfl

variable {hdet} {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
  (hM : IsDeckModel T B j hdet y Φ Δ)

include hM

/-- The holonomy of a product acts as the product. -/
theorem IsDeckModel.holonomy_mul_smul (g h : G) (z : ℍ) :
    slHolonomy hdet y (g * h) • z = slHolonomy hdet y g • slHolonomy hdet y h • z := by
  rw [← Φ.apply_symm_apply z, ← hM.map_smul, ← hM.map_smul, ← hM.map_smul, mul_smul]

/-- The holonomy of an inverse acts as the inverse. -/
theorem IsDeckModel.holonomy_inv_smul (g : G) (z : ℍ) :
    slHolonomy hdet y g⁻¹ • z = (slHolonomy hdet y g)⁻¹ • z := by
  rw [eq_inv_smul_iff, ← hM.holonomy_mul_smul, mul_inv_cancel, ← Φ.apply_symm_apply z, ← hM.map_smul,
    one_smul]

/-- The holonomy of a power acts as the power. -/
theorem IsDeckModel.holonomy_zpow_smul (g : G) (m : ℤ) (z : ℍ) :
    slHolonomy hdet y (g ^ m) • z = slHolonomy hdet y g ^ m • z := by
  induction m using Int.induction_on generalizing z with
  | zero => rw [zpow_zero, zpow_zero, one_smul, ← Φ.apply_symm_apply z, ← hM.map_smul, one_smul]
  | succ m ih => rw [_root_.zpow_add_one, _root_.zpow_add_one, hM.holonomy_mul_smul, ih, mul_smul]
  | pred m ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, hM.holonomy_mul_smul, ih, hM.holonomy_inv_smul, mul_smul]

/-- **The holonomy is faithful on every point.** -/
theorem IsDeckModel.eq_of_smul_eq {g h : G} {z : ℍ}
    (e : slHolonomy hdet y g • z = slHolonomy hdet y h • z) : g = h := by
  rw [← Φ.apply_symm_apply z, ← hM.map_smul, ← hM.map_smul] at e
  obtain ⟨U, hU, hd⟩ := T.isQuotientCoveringMap.disjoint (Φ.symm z)
  refine (inv_mul_eq_one.1 (hd (h⁻¹ * g) ⟨_, ⟨Φ.symm z, mem_of_mem_nhds hU, ?_⟩,
    mem_of_mem_nhds hU⟩)).symm
  show (h⁻¹ * g) • Φ.symm z = Φ.symm z
  rw [mul_smul, Φ.injective e, inv_smul_smul]

/-- The change to another model carries one holonomy to the other. -/
theorem IsDeckModel.trans_smul {y' : ι → ℝ} {Φ' : E ≃ₜ ℍ} {Δ' : Subgroup SL(2, ℝ)}
    (hM' : IsDeckModel T B j hdet y' Φ' Δ') (g : G) (z : ℍ) :
    Φ.symm.trans Φ' (slHolonomy hdet y g • z) = slHolonomy hdet y' g • Φ.symm.trans Φ' z := by
  obtain ⟨e, rfl⟩ := Φ.surjective z
  simp only [Homeomorph.trans_apply, ← hM.map_smul, Homeomorph.symm_apply_apply]
  exact hM'.map_smul g e

/-- A set of finite area that covers the surface. -/
theorem IsDeckModel.exists_measurableSet :
    ∃ D : Set ℍ, MeasurableSet D ∧ (p ∘ Φ.symm) '' D = univ ∧ volume D < ⊤ := by
  obtain ⟨x, hx⟩ := hM.exists_isVectorModel
  exact hx.forget_eq.1.exists_measurableSet

end Penner

end Teichmuller
