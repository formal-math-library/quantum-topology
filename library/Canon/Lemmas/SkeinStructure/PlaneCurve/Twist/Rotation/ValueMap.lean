/-
The values of two windows related by a linear equivalence.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient

/-!
# Values under a change of coordinates

A linear equivalence of two windows that keeps the multiples of `x` in an invariant subspace,
intertwines `y` up to a scalar modulo these multiples and keeps the top coefficient, keeps the
value of every function of the pairs that is invariant under conjugation and under adding a
scalar.  The sums over two sets of subspaces matched by an equivalence are then equal.

## Main results

* `SkeinStructure.PlaneCurve.idealValue_map`.
* `SkeinStructure.PlaneCurve.subspaceChi_image`.
* `SkeinStructure.PlaneCurve.subspaceSum_image`.
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A function of the pairs invariant under conjugation and adding a scalar is equal on two
pairs matched by an equivalence, whatever the bases. -/
theorem apply_eq_of_linearEquiv {A : Type*}
    {φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A}
    (hconj : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ d a η)
    (hscal : ∀ d (c : ℂ) a η, φ d (a + c • 1) η = φ d a η)
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {d d' : ℕ}
    (b : V ≃ₗ[ℂ] Fin d → ℂ) (b' : V' ≃ₗ[ℂ] Fin d' → ℂ) (E : V ≃ₗ[ℂ] V') {a : End ℂ V}
    {a' : End ℂ V'} {η : Dual ℂ V} {η' : Dual ℂ V'} (c : ℂ)
    (ha : ∀ v, E (a v) = a' (E v) - c • E v) (hη : ∀ v, η' (E v) = η v) :
    φ d' (b'.toLinearMap ∘ₗ a' ∘ₗ b'.symm.toLinearMap) (η' ∘ₗ b'.symm.toLinearMap) =
      φ d (b.toLinearMap ∘ₗ a ∘ₗ b.symm.toLinearMap) (η ∘ₗ b.symm.toLinearMap) := by
  obtain rfl : d' = d := by
    have h := ((b.symm.trans E).trans b').finrank_eq
    rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_fin] at h
    exact h.symm
  set T := (b.symm.trans E).trans b' with hT
  have h1 : b'.toLinearMap ∘ₗ a' ∘ₗ b'.symm.toLinearMap =
      T.toLinearMap ∘ₗ (b.toLinearMap ∘ₗ a ∘ₗ b.symm.toLinearMap) ∘ₗ T.symm.toLinearMap +
        c • 1 := by
    refine LinearMap.ext fun v => ?_
    have h := ha (E.symm (b'.symm v))
    rw [LinearEquiv.apply_symm_apply] at h
    simp [hT, h]
  have h2 : η' ∘ₗ b'.symm.toLinearMap =
      (η ∘ₗ b.symm.toLinearMap) ∘ₗ T.symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    have h := hη (E.symm (b'.symm v))
    rw [LinearEquiv.apply_symm_apply] at h
    simp [hT, h]
  rw [h1, h2, hscal, hconj]

variable {f g : Polynomial (PowerSeries ℂ)} {L : ℕ}

/-- An equivalence of windows that keeps the multiples of `x`, `y` up to a scalar, and the top
coefficient keeps the value of the pair. -/
theorem idealValue_map {A : Type*} [Zero A]
    {φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A}
    (hconj : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ d a η)
    (hscal : ∀ d (c : ℂ) a η, φ d (a + c • 1) η = φ d a η)
    (hf : f.Monic) (hg : g.Monic)
    (e : (Fin L × Fin f.natDegree → ℂ) ≃ₗ[ℂ] Fin L × Fin g.natDegree → ℂ)
    {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hW : ∀ v ∈ W, mulY f L f.natDegree v ∈ W)
    (hW' : ∀ v ∈ W.map e.toLinearMap, mulY g L g.natDegree v ∈ W.map e.toLinearMap)
    (hX : (W.map (mulX L f.natDegree)).map e.toLinearMap =
      (W.map e.toLinearMap).map (mulX L g.natDegree))
    (c : ℂ) (hY : ∀ v ∈ W, e (mulY f L f.natDegree v) - mulY g L g.natDegree (e v) + c • e v ∈
      (W.map e.toLinearMap).map (mulX L g.natDegree))
    (hT : ∀ v ∈ W, topCoeff L g.natDegree (e v) = topCoeff L f.natDegree v) :
    idealValue φ g L (W.map e.toLinearMap) = idealValue φ f L W := by
  unfold idealValue
  rw [dif_pos ⟨hW', shifted_le_ker_topCoeff _⟩, dif_pos (shifted_le_comap_mulY hg hW'),
    dif_pos ⟨hW, shifted_le_ker_topCoeff _⟩, dif_pos (shifted_le_comap_mulY hf hW)]
  have hmap : (shifted L f.natDegree W).map (e.submoduleMap W).toLinearMap =
      shifted L g.natDegree (W.map e.toLinearMap) := by
    ext ⟨w, hw⟩
    simp only [shifted, Submodule.mem_comap, Submodule.coe_subtype, ← hX]
    constructor
    · rintro ⟨⟨v, hv⟩, hvx, h⟩
      exact ⟨v, hvx, congrArg Subtype.val h⟩
    · obtain ⟨v, hv, rfl⟩ := hw
      rintro ⟨u, hu, h⟩
      exact ⟨⟨v, hv⟩, e.injective h ▸ hu, rfl⟩
  refine apply_eq_of_linearEquiv hconj hscal _ _
    (Submodule.Quotient.equiv _ _ (e.submoduleMap W) hmap) c (fun q => ?_) (fun q => ?_)
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.mapQ_apply, Submodule.Quotient.equiv_apply]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
    simp only [shifted, Submodule.mem_comap]
    convert hY v.1 v.2 using 1
    simp [sub_add]
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact hT v.1 v.2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An equivalence keeps the Euler characteristic of every set of subspaces. -/
theorem subspaceChi_image (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) (S : Set (Submodule ℂ (ι → ℂ))) :
    subspaceChi ((fun W => W.map e.toLinearMap) '' S) = subspaceChi S := by
  by_cases hS : IsConstructible (subspaceCoord '' S)
  · exact subspaceChi_image_linearEquiv e hS
  have hS' : ¬IsConstructible (subspaceCoord '' ((fun W => W.map e.toLinearMap) '' S)) := fun h =>
    hS (by
      have h' := isConstructible_image_linearEquiv e.symm h
      simpa [image_image, ← Submodule.map_comp] using h')
  unfold IsConstructible at hS hS'
  rw [subspaceChi, subspaceChi, chi, chi, integral, integral, dif_neg hS, dif_neg hS']

/-- Sums over sets of subspaces matched by an equivalence, with equal terms, are equal. -/
theorem subspaceSum_image {A : Type*} [AddCommGroup A] (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ)
    {S : Set (Submodule ℂ (ι → ℂ))} {ψ : Submodule ℂ (κ → ℂ) → A}
    {φ : Submodule ℂ (ι → ℂ) → A} (h : ∀ W ∈ S, ψ (W.map e.toLinearMap) = φ W) :
    subspaceSum ((fun W => W.map e.toLinearMap) '' S) ψ = subspaceSum S φ := by
  refine finsum_congr fun a => ?_
  congr 1
  rw [← subspaceChi_image e (S ∩ φ ⁻¹' {a})]
  congr 1
  ext U
  constructor
  · rintro ⟨⟨W, hW, rfl⟩, hU⟩
    exact ⟨W, ⟨hW, (h W hW).symm.trans hU⟩, rfl⟩
  · rintro ⟨W, ⟨hW, hWa⟩, rfl⟩
    exact ⟨⟨W, hW, rfl⟩, (h W hW).trans hWa⟩

end SkeinStructure.PlaneCurve

end
