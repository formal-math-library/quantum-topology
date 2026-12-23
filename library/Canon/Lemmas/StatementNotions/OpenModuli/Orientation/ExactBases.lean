/-
Bases adapted to exact sequences.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Bases adapted to exact sequences

The free modules of finite rank in an exact sequence over a principal ideal domain have bases that
the maps of the sequence send to each other or to zero.

## Main statements

* `StatementNotions.OpenModuli.exists_basis_of_exact`: the bases for a short exact sequence.
* `StatementNotions.OpenModuli.exists_bases_of_exact`: those for an exact sequence of six modules.
-/

open Function Module

namespace StatementNotions.OpenModuli

variable {R : Type*} [CommRing R] {A₀ B₀ C₀ A₁ B₁ C₁ : Type*} [AddCommGroup A₀] [AddCommGroup B₀]
  [AddCommGroup C₀] [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁] [Module R A₀]
  [Module R B₀] [Module R C₀] [Module R A₁] [Module R B₁] [Module R C₁] {f₀ : A₀ →ₗ[R] B₀}
  {g₀ : B₀ →ₗ[R] C₀} {δ : C₀ →ₗ[R] A₁} {f₁ : A₁ →ₗ[R] B₁} {g₁ : B₁ →ₗ[R] C₁}

/-- Bases of the outer terms of a short exact sequence give one of the middle term. -/
theorem exists_basis_of_exact (hf : Injective f₀) (h : Exact f₀ g₀) (hg : Surjective g₀) {m n : ℕ}
    (b : Basis (Fin m) R A₀) (b' : Basis (Fin n) R C₀) : ∃ c : Basis (Fin (m + n)) R B₀,
      (∀ i, f₀ (b i) = c (i.castAdd n)) ∧ ∀ i, g₀ (c (i.natAdd m)) = b' i := by
  let e := h.linearEquivOfSurjective hg
  refine ⟨((b.map (LinearEquiv.ofInjective f₀ hf)).sumQuot (b'.map e.symm)).reindex finSumFinEquiv,
    fun i => ?_, fun i => ?_⟩
  · simp
  · have hi := Basis.sumQuot_inr (b.map (LinearEquiv.ofInjective f₀ hf)) (b'.map e.symm) i
    rw [← h.linearEquivOfSurjective_symm_apply hg, Basis.map_apply] at hi
    simpa using e.symm.injective hi

theorem exact_rangeRestrict (h : Exact f₀ g₀) : Exact f₀ g₀.rangeRestrict := fun y =>
  Subtype.ext_iff.trans (h y)

theorem exact_subtype_range (h : Exact f₀ g₀) : Exact (LinearMap.range f₀).subtype g₀ := fun y =>
  (h y).trans ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A₀] [Module.Finite R B₀]
  [Module.Finite R C₀] [Module.Finite R A₁] [Module.Finite R C₁] [IsTorsionFree R A₀]
  [IsTorsionFree R C₀] [IsTorsionFree R A₁] [IsTorsionFree R B₁] [IsTorsionFree R C₁]

/-- Six modules in an exact sequence have bases that the maps send to each other or to zero. -/
theorem exists_bases_of_exact (hf : Injective f₀) (h₁ : Exact f₀ g₀) (h₂ : Exact g₀ δ)
    (h₃ : Exact δ f₁) (h₄ : Exact f₁ g₁) (hg : Surjective g₁) :
    ∃ (a b c d e : ℕ) (x : Basis (Fin a) R A₀) (x' : Basis (Fin (c + d)) R A₁)
      (y : Basis (Fin (c + b)) R C₀) (y' : Basis (Fin e) R C₁) (z : Basis (Fin (a + b)) R B₀)
      (z' : Basis (Fin (d + e)) R B₁), (∀ i, f₀ (x i) = z (i.castAdd b)) ∧
        (∀ i : Fin b, g₀ (z (i.natAdd a)) = y (i.natAdd c)) ∧
        (∀ i : Fin c, δ (y (i.castAdd b)) = x' (i.castAdd d)) ∧
        (∀ i : Fin d, f₁ (x' (i.natAdd c)) = z' (i.castAdd e)) ∧
        ∀ i, g₁ (z' (i.natAdd d)) = y' i := by
  obtain ⟨a, x⟩ := basisOfFiniteTypeTorsionFree' (R := R) (M := A₀)
  obtain ⟨b, k⟩ := basisOfFiniteTypeTorsionFree' (R := R) (M := LinearMap.range g₀)
  obtain ⟨c, u⟩ := basisOfFiniteTypeTorsionFree' (R := R) (M := LinearMap.range δ)
  obtain ⟨d, v⟩ := basisOfFiniteTypeTorsionFree' (R := R) (M := LinearMap.range f₁)
  obtain ⟨e, y'⟩ := basisOfFiniteTypeTorsionFree' (R := R) (M := C₁)
  obtain ⟨z, hz, hz'⟩ := exists_basis_of_exact (g₀ := g₀.rangeRestrict) hf (exact_rangeRestrict h₁)
    g₀.surjective_rangeRestrict x k
  obtain ⟨y, hy, hy'⟩ := exists_basis_of_exact (f₀ := (LinearMap.range g₀).subtype)
    (g₀ := δ.rangeRestrict) Subtype.val_injective (exact_rangeRestrict (exact_subtype_range h₂))
    δ.surjective_rangeRestrict k u
  obtain ⟨x', hx, hx'⟩ := exists_basis_of_exact (f₀ := (LinearMap.range δ).subtype)
    (g₀ := f₁.rangeRestrict) Subtype.val_injective (exact_rangeRestrict (exact_subtype_range h₃))
    f₁.surjective_rangeRestrict u v
  obtain ⟨z', hw, hw'⟩ := exists_basis_of_exact (f₀ := (LinearMap.range f₁).subtype)
    (g₀ := g₁) Subtype.val_injective (exact_subtype_range h₄) hg v y'
  refine ⟨a, b, c, d, e, x, x', y.reindex finAddFlip, y', z, z', hz, fun i => ?_, fun i => ?_,
    fun i => ?_, hw'⟩
  · rw [Basis.reindex_apply, (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i c).symm, ← hy]
    exact congrArg Subtype.val (hz' i)
  · rw [Basis.reindex_apply, (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd i b).symm, ← hx]
    exact congrArg Subtype.val (hy' i)
  · rw [← hw]
    exact congrArg Subtype.val (hx' i)

end StatementNotions.OpenModuli
