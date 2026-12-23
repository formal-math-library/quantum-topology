/-
Marked surfaces with renamed marks.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Classification
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport

/-!
# Renaming the marks of a marked surface

Marked surfaces whose components, marks and successors correspond are diffeomorphic.

## Main definitions and results

* `OpenClosedTFT.MarkedSurface.rename`: the surface with renamed marks.
* `OpenClosedTFT.MarkedSurface.exists_diffeomorph_of_succ_eq`: the classification of surfaces
  without windows, for marks with different names.
-/

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α γ' α' : Type}

/-- A marked surface with renamed marks. -/
def rename (M : MarkedSurface γ' α') (σ : γ ≃ γ') (τ : α ≃ α') : MarkedSurface γ α where
  carrier := M.carrier
  orientation := M.orientation
  circleCollar c := M.circleCollar (σ c)
  intervalCollar a := M.intervalCollar (τ a)
  isLocalDiffeomorph_circleCollar c := M.isLocalDiffeomorph_circleCollar (σ c)
  isLocalDiffeomorph_intervalCollar a := M.isLocalDiffeomorph_intervalCollar (τ a)
  injective_circleCollar c := M.injective_circleCollar (σ c)
  injective_intervalCollar a := M.injective_intervalCollar (τ a)
  preserves_circleCollar c := M.preserves_circleCollar (σ c)
  preserves_intervalCollar a := M.preserves_intervalCollar (τ a)
  disjoint_circle := M.disjoint_circle.comp_of_injective σ.injective
  disjoint_interval := M.disjoint_interval.comp_of_injective τ.injective
  disjoint_circle_interval c a := M.disjoint_circle_interval (σ c) (τ a)
  corner_mem w hw := by
    obtain ⟨a, h⟩ := M.corner_mem w hw
    obtain ⟨a, rfl⟩ := τ.surjective a
    exact ⟨a, h⟩

/-- Renaming does not change the free boundary. -/
theorem free_rename (M : MarkedSurface γ' α') (σ : γ ≃ γ') (τ : α ≃ α') :
    (M.rename σ τ).free = M.free := by
  ext x
  refine (M.rename σ τ).mem_free_iff.trans (Iff.trans ?_ M.mem_free_iff.symm)
  exact and_congr Iff.rfl (and_congr
    (σ.forall_congr_left (p := fun c => ∀ z, M.circleEnd (σ c) z ≠ x) |>.trans (by simp))
    (τ.forall_congr_left (p := fun a => ∀ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
      M.intervalEnd (τ a) s ≠ x) |>.trans (by simp)))

/-- **Marked surfaces without windows are diffeomorphic if their components, marks and successors
correspond.** -/
theorem exists_diffeomorph_of_succ_eq [Finite γ] [Finite α] {M : MarkedSurface γ α}
    {M' : MarkedSurface γ' α'} (σ : γ ≃ γ') (τ : α ≃ α')
    (E : ConnectedComponents M.carrier ≃ ConnectedComponents M'.carrier)
    {A : BoundaryArcs M.free α} (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1)
    {A' : BoundaryArcs M'.free α'} (hs' : ∀ a, (A'.start a : M'.carrier) = M'.intervalEnd a 0)
    (hf' : ∀ a, (A'.finish a : M'.carrier) = M'.intervalEnd a 1)
    (hA : IsEmpty A.Window) (hA' : IsEmpty A'.Window) (hsucc : ∀ a, A'.succ (τ a) = τ (A.succ a))
    (hc : ∀ c z, E (.mk (M.circleEnd c z)) = .mk (M'.circleEnd (σ c) z))
    (hi : ∀ a s, E (.mk (M.intervalEnd a s)) = .mk (M'.intervalEnd (τ a) s))
    (hχ : ∀ p, AlgebraicTopology.eulerCharacteristic (M'.component (E p)) =
      AlgebraicTopology.eulerCharacteristic (M.component p)) :
    ∃ ψ : M.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ M'.carrier,
      M.orientation.Preserves M'.orientation ψ ∧
        (∀ c z, ψ (M.circleEnd c z) = M'.circleEnd (σ c) z) ∧
        (∀ a s, ψ (M.intervalEnd a s) = M'.intervalEnd (τ a) s) ∧
          ∀ x, ConnectedComponents.mk (ψ x) = E (.mk x) := by
  obtain ⟨d, e, A₀, hs₀, hf₀, hsucc₀, hc₀, hi₀, hw₀⟩ := M.exists_hasDatum
  obtain rfl : A₀ = A := boundaryArcs_ext (fun a => Subtype.ext ((hs₀ a).trans (hs a).symm))
    fun a => Subtype.ext ((hf₀ a).trans (hf a).symm)
  let φ : M'.free ≃ₜ (M'.rename σ τ).free := .setCongr (M'.free_rename σ τ).symm
  have hN : (M'.rename σ τ).HasNamedDatum d (e.trans E) := by
    refine ⟨A'.map φ τ.symm, fun a => hs' (τ a), fun a => hf' (τ a), ?_,
      fun c z => (hc c z).symm.trans (congrArg E (hc₀ c z)),
      fun a s => (hi a s).symm.trans (congrArg E (hi₀ a s)),
      fun p => ⟨?_, (hχ _).trans (hw₀ p).2⟩⟩
    · rw [BoundaryArcs.map_succ, ← hsucc₀]
      ext a
      exact (τ.symm_apply_eq.2 (hsucc a))
    · have h : IsEmpty (A'.map φ τ.symm).Window :=
        (A'.windowCongr (A'.map φ τ.symm) φ τ.symm
          fun a => by simp [BoundaryArcs.map]).isEmpty_congr.1 hA'
      rw [(hw₀ p).1, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  obtain ⟨ψ, h1, h2, h3, h4⟩ :=
    HasNamedDatum.exists_diffeomorph ⟨A₀, hs₀, hf₀, hsucc₀, hc₀, hi₀, hw₀⟩ hN
  refine ⟨ψ, h1, h2, h3, fun x => ?_⟩
  have h5 := (Equiv.symm_apply_eq _).1 (h4 x)
  exact h5.trans (congrArg E (e.apply_symm_apply _))

end OpenClosedTFT.MarkedSurface
