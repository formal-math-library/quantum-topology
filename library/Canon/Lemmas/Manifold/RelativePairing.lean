/-
The integration pairing on relative de Rham cohomology.
-/
import Canon.Lemmas.Manifold.LocalCohomology.RelativeDuality
import Canon.Manifold.OrientedBoundary

/-!
# The integration pairing of relative cohomology classes

For a compact oriented manifold whose boundary is split into two open and closed parts, the
integral of the wedge product of closed forms vanishing on one part and on the other depends only
on their classes.

## Main results

* `Manifold.exists_relativePairing`: the bilinear pairing of the classes.
-/

open Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology

/-- A bilinear form which vanishes on two subspaces descends to the quotients by them. -/
theorem exists_bilinear_quotient {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (L : V →ₗ[R] W →ₗ[R] R) (E₁ : Submodule R V)
    (E₂ : Submodule R W) (h₁ : ∀ v ∈ E₁, ∀ w, L v w = 0) (h₂ : ∀ w ∈ E₂, ∀ v, L v w = 0) :
    ∃ B : (V ⧸ E₁) →ₗ[R] (W ⧸ E₂) →ₗ[R] R,
      ∀ v w, B (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = L v w :=
  ⟨(E₂.liftQ (E₁.liftQ L fun v hv => LinearMap.ext (h₁ v hv)).flip fun w hw =>
      LinearMap.ext fun b => Submodule.Quotient.induction_on E₁ b fun v => h₂ w hw v).flip,
    fun _ _ => rfl⟩

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N]
  {oN : Orientation (𝓡 k) N} {j : N → M} {oM : Orientation (𝓡∂ (k + 1)) M}

/-- **The integral of the product of two closed forms with complementary boundary conditions is a
bilinear pairing of their classes.** -/
theorem exists_relativePairing (h : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j) {s : Set N} (hs : IsClopen s) (p q : ℕ) :
    ∃ B :
      relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap ⟨sᶜ, hs.compl.isOpen⟩ q →ₗ[ℝ]
        relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap ⟨s, hs.isOpen⟩ p →ₗ[ℝ] ℝ,
      ∀ (β : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q))
        (α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s p)),
        B (relativeClass (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap ⟨sᶜ, hs.compl.isOpen⟩ q β)
            (relativeClass (𝓡∂ (k + 1)) M (𝓡 k) hj.toContMDiffMap ⟨s, hs.isOpen⟩ p α) =
          integral (𝓡∂ (k + 1)) oM (wedgeForms β.1.1 α.1.1) := by
  obtain ⟨-, hemb, hrange, hinj, -⟩ := h
  by_cases hdim : q + p = k + 1
  swap
  · refine ⟨0, fun β α => ?_⟩
    rw [integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact hdim)]
    rfl
  have hd : q + p = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [finrank_euclideanSpace_fin]; exact hdim
  obtain ⟨-, -, -, hb⟩ := isClosed_image_and_boundary_eq hrange hemb s hs
  have hsp : IsStokesPair (tangentialZero (j '' sᶜ)) (tangentialZero (j '' s)) oM :=
    isStokesPair_tangentialZero oM (hb.trans (union_comm _ _)).subset
  let K₁ := LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s p)
  let K₂ := LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q)
  have hβ : ∀ β : K₂, β.1.1 ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' sᶜ)) univ q :=
    fun β => mem_cocyclesOn_of_mem_ker hj hinj hrange sᶜ β
  have hα : ∀ α : K₁, α.1.1 ∈
      compactCocyclesIn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ p := fun α =>
    ⟨⟨(mem_cocyclesOn_of_mem_ker hj hinj hrange s α).1, univ, isCompact_univ, subset_rfl,
      fun x hx => absurd (mem_univ x) hx⟩, mem_cocyclesOn_of_mem_ker hj hinj hrange s α⟩
  let L : K₂ →ₗ[ℝ] K₁ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun β α => pairing oM β.1.1 α.1.1)
    (fun β β' α => pairing_add_left oM hd isOpen_univ (hβ β).1 (hβ β').1 (hα α).1)
    (fun c β α => pairing_smul_left oM hd c β.1.1 α.1.1)
    (fun β α α' => pairing_add_right oM hd isOpen_univ (hβ β).1 (hα α).1 (hα α').1)
    (fun c β α => pairing_smul_right oM hd c β.1.1 α.1.1)
  have hleft : ∀ β ∈ (relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q).comap
      ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j sᶜ q).subtype ∘ₗ K₂.subtype), ∀ α, L β α = 0 :=
    fun β hβ' α => pairing_eq_zero_of_mem_coboundariesOn hsp hd isOpen_univ
      ((mem_relativeExactForms_iff hj hrange.subset hinj sᶜ).1 hβ') (hα α)
  have hright : ∀ α ∈ (relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s p).comap
      ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j s p).subtype ∘ₗ K₁.subtype), ∀ β, L β α = 0 := by
    intro α hα' β
    refine pairing_coboundary_eq_zero hsp hd isOpen_univ (hβ β) ?_
    have hmem := (mem_relativeExactForms_iff hj hrange.subset hinj s).1 hα'
    cases p with
    | zero => exact funext fun x => hmem x trivial
    | succ r =>
      obtain ⟨ζ, hζ, hdζ⟩ := hmem
      exact ⟨ζ, ⟨hζ, univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩,
        fun x => hdζ x trivial⟩
  obtain ⟨B, hB⟩ := exists_bilinear_quotient L _ _ hleft hright
  exact ⟨B, hB⟩

end Manifold

end
