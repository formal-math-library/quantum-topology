import Canon.Lemmas.MainEquivalence.Groups.ProductRoots

/-!
# Coroots of a factor of a product

## Main results

* `MainEquivalence.IsProduct.comp_eq_zero_of_isCoroot`: the coroots of the first factor vanish on
  the characters of the second one.
-/

noncomputable section

open HopfAlgebra TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
  {X₁ X₂ X : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂]
  [Module.Free ℤ X₂] [Module.Finite ℤ X₂] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X}
  {j₂ : X₂ →+ X}

/-- **The coroots of the first factor of a product** vanish on the characters of the second one. -/
theorem IsProduct.comp_eq_zero_of_isCoroot (h : IsProduct P₁ P₂ P j₁ j₂) {α : X₁} {c : X →+ ℤ}
    (hc : P.IsCoroot (j₁ α) c) : c.comp j₂ = 0 := by
  have hα : α ≠ 0 := by
    rintro rfl
    exact hc.1.1 (map_zero _)
  obtain ⟨m, hm⟩ := FDComod.exists_apply_ne (k := k) hα
  obtain ⟨l, hl₁, hl₂⟩ := h.exists_comp_eq m 0
  let q := PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂)
  have hq {ξ} (hξ : ξ ∈ P.weightSpace (j₁ α)) : q ξ = 0 := by
    have hl := congrArg q (P.mem_weightSpace_iff_forall_lie.1 hξ l)
    rw [LieHom.map_lie, h.map_includeRight_torusLie, hl₂, ← torusLieHom_apply, map_zero, zero_lie,
      map_smul] at hl
    exact (smul_eq_zero.1 hl.symm).resolve_left fun h0 ↦
      hm (((DFunLike.congr_fun hl₁ α).symm.trans h0).trans (map_zero m).symm)
  have hc' : q (P.cocharacterDerivation c) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker q.toLinearMap)).2 ?_ hc.2.2
    rintro _ ⟨x, hx, y, -, rfl⟩
    exact (LieHom.map_lie q x y).trans (by rw [hq hx, zero_lie])
  rw [P.cocharacterDerivation_eq_torusLie, torusLieHom_apply, h.map_includeRight_torusLie] at hc'
  have h0 := torusLieHom_injective P₂.torus P₂.torus_surjective
    (hc'.trans (map_zero (torusLieHom P₂.torus)).symm)
  exact AddMonoidHom.ext fun t ↦ Int.cast_injective (α := k)
    ((DFunLike.congr_fun h0 t).trans Int.cast_zero.symm)

end MainEquivalence

end
