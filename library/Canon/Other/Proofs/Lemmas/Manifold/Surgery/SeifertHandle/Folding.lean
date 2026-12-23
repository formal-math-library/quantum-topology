import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# Unfolding a homeomorphism of fundamental domains

A space folded onto a domain is the union of copies of it, one for each choice of signs, two
copies meeting over the walls in which their signs differ. A homeomorphism of two domains which
carries each wall onto the corresponding one unfolds to a homeomorphism of the spaces.

## Main definitions

* `Canon.SignFolding`: a space with such a folding;
* `Canon.SignFolding.unfold`: the homeomorphism of the spaces.
-/

noncomputable section

open Set Topology

namespace Canon

/-- A folding of a space onto a domain, with a section for each choice of signs; two sections
agree at a point exactly when the signs agree away from the walls containing it. -/
structure SignFolding (ι X K : Type*) [TopologicalSpace X] [TopologicalSpace K] where
  /-- The folding. -/
  fold : X → K
  /-- The sections. -/
  sheet : (ι → Bool) → K → X
  /-- The walls. -/
  wall : ι → Set K
  continuous_fold : Continuous fold
  continuous_sheet : ∀ σ, Continuous (sheet σ)
  fold_sheet : ∀ σ k, fold (sheet σ k) = k
  exists_sheet : ∀ x, ∃ σ, sheet σ (fold x) = x
  sheet_eq_iff : ∀ σ τ k, sheet σ k = sheet τ k ↔ ∀ i, σ i = τ i ∨ k ∈ wall i

namespace SignFolding

variable {ι X X' K K' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace K] [TopologicalSpace K'] (F : SignFolding ι X K) (F' : SignFolding ι X' K')

/-- Signs of a sheet through a point. -/
def sign (x : X) : ι → Bool := (F.exists_sheet x).choose

theorem sheet_sign (x : X) : F.sheet (F.sign x) (F.fold x) = x := (F.exists_sheet x).choose_spec

variable {F F'} (Φ : K → K') (hΦ : ∀ i k, Φ k ∈ F'.wall i ↔ k ∈ F.wall i)

/-- The unfolding of a map of the domains. -/
def unfoldMap (F : SignFolding ι X K) (F' : SignFolding ι X' K') (Φ : K → K') (x : X) : X' :=
  F'.sheet (F.sign x) (Φ (F.fold x))

include hΦ in
theorem unfoldMap_sheet (σ : ι → Bool) (k : K) :
    unfoldMap F F' Φ (F.sheet σ k) = F'.sheet σ (Φ k) := by
  have h := F.sheet_sign (F.sheet σ k)
  rw [F.fold_sheet] at h
  rw [unfoldMap, F.fold_sheet, F'.sheet_eq_iff]
  exact fun i => ((F.sheet_eq_iff _ _ k).1 h i).imp_right (hΦ i k).2

include hΦ in
theorem continuous_unfoldMap [Finite ι] [T2Space X] (hc : Continuous Φ) :
    Continuous (unfoldMap F F' Φ) := by
  refine (locallyFinite_of_finite fun σ : ι → Bool =>
    {x | F.sheet σ (F.fold x) = x}).continuous ?_
    (fun σ => isClosed_eq ((F.continuous_sheet σ).comp F.continuous_fold) continuous_id) ?_
  · exact eq_univ_of_forall fun x => mem_iUnion.2 (F.exists_sheet x)
  · intro σ
    refine ((F'.continuous_sheet σ).comp (hc.comp F.continuous_fold)).continuousOn.congr ?_
    intro x hx
    conv_lhs => rw [← show F.sheet σ (F.fold x) = x from hx]
    exact unfoldMap_sheet Φ hΦ σ _

variable (F F')

/-- The homeomorphism unfolded from one of the domains. -/
def unfold [Finite ι] [T2Space X] [T2Space X'] (Φ : K ≃ₜ K')
    (hΦ : ∀ i k, Φ k ∈ F'.wall i ↔ k ∈ F.wall i) : X ≃ₜ X' where
  toFun := unfoldMap F F' Φ
  invFun := unfoldMap F' F Φ.symm
  left_inv x := by
    conv_lhs => arg 4; rw [unfoldMap]
    rw [unfoldMap_sheet (F := F') (F' := F) Φ.symm
        (fun i k => by rw [← hΦ, Φ.apply_symm_apply]),
      Φ.symm_apply_apply, F.sheet_sign]
  right_inv x := by
    conv_lhs => arg 4; rw [unfoldMap]
    rw [unfoldMap_sheet (F := F) (F' := F') Φ hΦ,
      Φ.apply_symm_apply, F'.sheet_sign]
  continuous_toFun := continuous_unfoldMap Φ hΦ Φ.continuous
  continuous_invFun :=
    continuous_unfoldMap Φ.symm (fun i k => by rw [← hΦ, Φ.apply_symm_apply]) Φ.symm.continuous

theorem unfold_sheet [Finite ι] [T2Space X] [T2Space X'] (Φ : K ≃ₜ K')
    (hΦ : ∀ i k, Φ k ∈ F'.wall i ↔ k ∈ F.wall i) (σ : ι → Bool) (k : K) :
    F.unfold F' Φ hΦ (F.sheet σ k) = F'.sheet σ (Φ k) :=
  unfoldMap_sheet Φ hΦ σ k

end SignFolding

end Canon

end
