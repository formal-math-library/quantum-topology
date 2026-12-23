/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# A standard basis for a surface less one point

The fundamental group of a closed surface less one point is free on the generators of the base,
and after the reversal if need be the small circle round the missing point is the relator of the
surface itself, not its inverse.

## Main definitions

* `NormalSurfaces.SeifertClass.reverseWordEquiv`: the reversal as an automorphism.

## Main results

* `NormalSurfaces.SeifertClass.exists_basis_rim_eq`: either direction of the rim can be had.
* `NormalSurfaces.SeifertClass.exists_basis_punctured`: the basis for an orientable surface.
-/

open Set Function Topology Surface Metric

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ}

/-- The reversal as an automorphism of the free group. -/
def reverseWordEquiv (ε : Bool) (g r : ℕ) : FreeGroup (Gen ε g r) ≃* FreeGroup (Gen ε g r) :=
  (reverseHom ε g r).toMulEquiv (reverseHom ε g r)
    (MonoidHom.ext fun u => reverseHom_involutive u)
    (MonoidHom.ext fun u => reverseHom_involutive u)

/-- **Either direction of the rim.** A basis in which a loop is the relator of the surface or its
inverse can be changed, keeping the orientation character, to one in which it is the relator. -/
theorem exists_basis_rim_eq {P : Type*} [Group P] (ψ : P ≃* FreeGroup (Gen ε g 0)) (s : ℤˣ) :
    ∃ ψ' : P ≃* FreeGroup (Gen ε g 0),
      ψ'.symm (surfaceWord ε g 0) = ψ.symm (surfaceWord ε g 0 ^ (s : ℤ)) ∧
        ∀ p, wordSign ε g 0 (ψ' p) = wordSign ε g 0 (ψ p) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨ψ, by simp, fun p => rfl⟩
  · refine ⟨ψ.trans (reverseWordEquiv ε g 0), ?_, fun p => wordSign_reverseHom (ψ p)⟩
    show ψ.symm (reverseHom ε g 0 (surfaceWord ε g 0)) = _
    simp [reverseHom_surfaceWord]

/-- The generators of the standard group of a punctured surface as those of the base. -/
def handleEquiv (g : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin 0 ≃ Gen true g 0 where
  toFun
    | Sum.inl (Sum.inl j) => Sum.inr (j, false)
    | Sum.inl (Sum.inr j) => Sum.inr (j, true)
    | Sum.inr k => k.elim0
  invFun
    | Sum.inl k => k.elim0
    | Sum.inr (j, false) => Sum.inl (Sum.inl j)
    | Sum.inr (j, true) => Sum.inl (Sum.inr j)
  left_inv := by rintro ((j | j) | k) <;> first | rfl | exact k.elim0
  right_inv := by rintro (k | ⟨j, _ | _⟩) <;> first | rfl | exact k.elim0

/-- The word of the one puncture is the inverse relator of the surface. -/
theorem map_handleEquiv_peripheralWord :
    FreeGroup.freeGroupCongr (handleEquiv g) (peripheralWord g 0 0) =
      (surfaceWord true g 0)⁻¹ := by
  rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, peripheralWord_last, List.ofFn_zero,
    List.prod_nil, mul_one, map_inv, surfaceWord_eq]
  refine congrArg _ ?_
  rw [surfaceRelator, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg _ (congrArg _ (funext fun j => by simp [handleWord, handleEquiv]))

variable {Sbar S : Type*} [TopologicalSpace Sbar] [T2Space Sbar] [TopologicalSpace S]

/-- **A standard basis for an orientable surface less one point.** -/
theorem exists_basis_punctured (hT : IsOfType Sbar g 0 0) {ι : S → Sbar} (hι : IsEmbedding ι)
    {D : EuclideanSpace ℝ (Fin 2) → Sbar} (hD : IsOpenEmbedding D) (hιr : range ι = {D 0}ᶜ)
    (x : S) :
    ∃ ψ : FundamentalGroup S x ≃* FreeGroup (Gen true g 0),
      ∀ c : C(Circle, S), (∀ z, ι (c z) = D (circlePlane z)) →
        FundamentalGroup.RepresentsLoop (ψ.symm (surfaceWord true g 0)) c := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_mulEquiv_freeGroup_punctured (m := 0) hT hι (D := fun _ => D)
    (fun _ => hD) (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (by rw [hιr, Set.range_const]) x
  obtain ⟨s, hs⟩ := hψ₀ 0
  obtain ⟨ψ, hψ, -⟩ :=
    exists_basis_rim_eq (ψ₀.trans (FreeGroup.freeGroupCongr (handleEquiv g))) (-s)
  refine ⟨ψ, fun c hc => ?_⟩
  have h := hs c hc
  rwa [show ψ.symm (surfaceWord true g 0) = ψ₀.symm (peripheralWord g 0 0 ^ (s : ℤ)) from ?_]
  rw [hψ, MulEquiv.symm_trans_apply, Units.val_neg, zpow_neg, ← inv_zpow,
    ← map_handleEquiv_peripheralWord, map_zpow, map_zpow, MulEquiv.symm_apply_apply, map_zpow]

end NormalSurfaces.SeifertClass
