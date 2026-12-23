/-
The normalised invariant form of a semisimple Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm

/-!
# The normalised invariant form of a semisimple Lie algebra

Different simple ideals of a semisimple Lie algebra are orthogonal for every invariant form, so the
uniqueness of the normalised form on simple Lie algebras gives the one on semisimple Lie algebras.

## Main results

* `Supplements.eq_of_isLongRootNormalized`: there is only one normalised form.
-/

open LieAlgebra FurtherProofs

namespace Supplements

/-- **The normalised form** on a semisimple Lie algebra is unique, and it does not depend on the
Cartan subalgebra. -/
theorem eq_of_isLongRootNormalized {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
    [FiniteDimensional ℂ L] {T T' : LieSubalgebra ℂ L} {b b' : LinearMap.BilinForm ℂ L}
    (h : T.IsLongRootNormalized b) (h' : T'.IsLongRootNormalized b') : b = b' := by
  have key (I : LieIdeal ℂ L) (hI : IsAtom I) : I.toSubmodule ≤ LinearMap.eqLocus b b' := by
    have hs : IsSimple ℂ I := IsSemisimple.isSimple_of_isAtom I hI
    have hII : ⁅I, I⁆ = I := (hI.le_iff.1 (LieSubmodule.lie_le_right I I)).resolve_left fun h0 =>
      hs.non_abelian <| (LieSubmodule.lie_abelian_iff_lie_self_eq_bot I).2 h0
    have h0 {c : LinearMap.BilinForm ℂ L} (hc : c.lieInvariant L) {y : L} (hy : y ∈ Iᶜ) :
        I.toSubmodule ≤ LinearMap.ker (c.flip y) := by
      rw [← hII, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨u, hu, v, -, rfl⟩
      have huy : ⁅u, y⁆ ∈ I ⊓ Iᶜ := ⟨lie_mem_left ℂ L I u y hu, Iᶜ.lie_mem hy⟩
      rw [inf_compl_eq_bot, LieSubmodule.mem_bot] at huy
      simp [hc u v y, huy]
    intro x hx
    refine LinearMap.ext fun y => ?_
    have hy : y ∈ I ⊔ Iᶜ := by rw [sup_compl_eq_top]; trivial
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 hy
    rw [map_add, map_add, show b x y₂ = 0 from h0 h.2.2.2.1 h₂ hx,
      show b' x y₂ = 0 from h0 h'.2.2.2.1 h₂ hx, add_zero, add_zero]
    have hr : ∃ J : LieIdeal ℂ L, (J : Set L) = Set.range I.incl := ⟨I, Subtype.range_coe.symm⟩
    obtain ⟨S, hS⟩ := CompactFactors.exists_isLongRootNormalized_restrict h I.incl
      Subtype.val_injective hr
    obtain ⟨S', hS'⟩ := CompactFactors.exists_isLongRootNormalized_restrict h' I.incl
      Subtype.val_injective hr
    exact LinearMap.congr_fun₂ (CompactFactors.eq_of_isLongRootNormalized hS hS')
      ⟨x, hx⟩ ⟨y₁, h₁⟩
  have htop : (⊤ : Submodule ℂ L) ≤ LinearMap.eqLocus b b' := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := L), ← IsSemisimple.sSup_atoms_eq_top,
      LieSubmodule.sSup_toSubmodule_eq_iSup]
    exact iSup₂_le key
  exact LinearMap.ext fun x => htop Submodule.mem_top

end Supplements
