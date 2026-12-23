import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie

/-!
# Cocharacters along an isogeny

An isogeny of connected reductive groups takes the cocharacters of the torus of the first group to
those of the second.  This is injective and respects dominant cocharacters, positive coroots and the
dominance order, in both directions.

## Main results

* `MainEquivalence.IsIsogeny.isDominant_comp_iff`: dominant cocharacters.
* `MainEquivalence.IsIsogeny.dominanceLE_comp_iff`: the dominance order.
-/

noncomputable section

open RootPairing Set HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ X₁ X₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

/-- Every root of a connected reductive group has a coroot. -/
theorem exists_isCoroot [ConnectedSpace (PrimeSpectrum H₁)] (h₁ : IsReductive k H₁) {α : X₁}
    (hα : α ∈ P₁.roots) : ∃ c, P₁.IsCoroot α c := by
  obtain ⟨ι, -, R, b, -, -, -, -, hR, -⟩ := exists_decomposition h₁ P₁
  obtain ⟨i, rfl⟩ := hR.range_root.symm ▸ hα
  exact ⟨_, hR.isCoroot i⟩

namespace IsIsogeny

omit [CharZero k] in
/-- Cocharacters are determined by their images. -/
theorem injective_comp (h : IsIsogeny P₁ P₂ φ f) :
    Function.Injective fun l : X₁ →+ ℤ ↦ l.comp f := fun l m hlm ↦ by
  have := h.finite_quotient
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := AddSubgroup.nsmul_index_mem f.range x
  have hn : (f.range.index : ℤ) ≠ 0 := Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite
  refine mul_left_cancel₀ hn ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← hy]
  exact DFunLike.congr_fun hlm y

variable [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)

include h₁ h₂

/-- **An isogeny respects dominant cocharacters.** -/
theorem isDominant_comp_iff (h : IsIsogeny P₁ P₂ φ f) {l : X₁ →+ ℤ} :
    P₂.IsDominant (l.comp f) ↔ P₁.IsDominant l := by
  rw [BorelTorus.IsDominant, BorelTorus.IsDominant, ← h.image_positiveRoots h₁ h₂,
    forall_mem_image]
  rfl

/-- The positive coroots of the second group are the images of those of the first. -/
theorem image_positiveCoroots (h : IsIsogeny P₁ P₂ φ f) [Algebra.FiniteType k H₁]
    [Algebra.FiniteType k H₂] : (fun l : X₁ →+ ℤ ↦ l.comp f) '' P₁.positiveCoroots =
      P₂.positiveCoroots := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨c, ⟨β, hβ, hc⟩, rfl⟩
    obtain ⟨α, hα, rfl⟩ := (h.image_positiveRoots h₁ h₂).symm ▸ hβ
    exact ⟨α, hα, h.isCoroot_comp (P₂.positiveRoots_subset hα) hc⟩
  · rintro d ⟨α, hα, hd⟩
    have hα' : f α ∈ P₁.positiveRoots := h.image_positiveRoots h₁ h₂ ▸ mem_image_of_mem f hα
    obtain ⟨c, hc⟩ := exists_isCoroot h₁ (P₁.positiveRoots_subset hα')
    exact ⟨c, ⟨_, hα', hc⟩,
      BorelTorus.IsCoroot.unique _ (h.isCoroot_comp (P₂.positiveRoots_subset hα) hc) hd⟩

/-- **An isogeny respects the dominance order.** -/
theorem dominanceLE_comp_iff (h : IsIsogeny P₁ P₂ φ f) [Algebra.FiniteType k H₁]
    [Algebra.FiniteType k H₂] {l m : X₁ →+ ℤ} :
    P₂.DominanceLE (l.comp f) (m.comp f) ↔ P₁.DominanceLE l m := by
  let F : (X₁ →+ ℤ) →+ X₂ →+ ℤ := AddMonoidHom.compHom.flip f
  rw [BorelTorus.DominanceLE, BorelTorus.DominanceLE, ← h.image_positiveCoroots h₁ h₂]
  change F m - F l ∈ AddSubmonoid.closure (F '' _) ↔ _
  rw [← map_sub, ← AddMonoidHom.map_mclosure]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ h.injective_comp hxy ▸ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

end IsIsogeny

end MainEquivalence
