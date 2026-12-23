/-
Free resolutions of complexes with finitely generated cohomology.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Complexes with finitely generated cohomology

A map of abelian groups, read as a complex in degrees `0` and `1`, has a finite free resolution if
its kernel and cokernel are finitely generated.

## Main statements

* `StatementNotions.OpenModuli.nonempty_res_of_finite`
-/

open DetCohomology LinearMap

universe v

namespace StatementNotions.OpenModuli

variable {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] {d : M₀ →ₗ[ℤ] M₁}

/-- A complex of abelian groups with finitely generated cohomology, torsion-free in degree `0`, has
a free resolution. -/
theorem nonempty_res_of_finite [IsAddTorsionFree M₀] [Module.Finite ℤ (ker d)]
    [Module.Finite ℤ (M₁ ⧸ range d)] : Nonempty (Res d) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' ℤ (M₁ ⧸ range d)
  choose v hv using fun i => (range d).mkQ_surjective (π (Pi.single i 1))
  let ψ : (Fin n → ℤ) →ₗ[ℤ] M₁ := ofColumns v
  have hψ : (range d).mkQ.comp ψ = π := ext_single fun i => by
    simp only [ψ, comp_apply, ofColumns_single, hv]
  have hs : ∀ m, ∃ y n, m = ψ y + d n := fun m => by
    obtain ⟨y, hy⟩ := hπ ((range d).mkQ m)
    rw [← hψ] at hy
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hy.symm
    exact ⟨y, x, by rw [hx]; abel⟩
  let K := ker (d.coprod ψ)
  have : Module.Finite ℤ K := by
    refine ⟨(Submodule.fg_top _).2 ?_⟩
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (snd ℤ M₀ (Fin n → ℤ))
      (IsNoetherian.noetherian _) ?_
    have h : K ⊓ ker (snd ℤ M₀ (Fin n → ℤ)) = (ker d).map (inl ℤ M₀ (Fin n → ℤ)) := by
      ext ⟨x, y⟩
      simp only [K, Submodule.mem_inf, mem_ker, coprod_apply, snd_apply, Submodule.mem_map,
        inl_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨x, by simpa using h, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        exact ⟨by simpa using hx, rfl⟩
    rw [h]
    exact ((Submodule.fg_top _).1 (Module.Finite.fg_top (R := ℤ) (M := ker d))).map _
  let b := Module.finBasis ℤ K
  let k : (Fin (Module.finrank ℤ K) → ℤ) →ₗ[ℤ] M₀ × (Fin n → ℤ) := K.subtype ∘ₗ b.equivFun.symm
  have hk : ∀ z, d z.1 + ψ z.2 = 0 → ∃ x, k x = z := fun z hz =>
    ⟨b.equivFun ⟨z, hz⟩, by simp [k]⟩
  have hki : Function.Injective k := K.injective_subtype.comp b.equivFun.symm.injective
  have hk0 : ∀ x, d (k x).1 + ψ (k x).2 = 0 := fun x => (b.equivFun.symm x).2
  let A := LinearMap.toMatrix' (-(snd ℤ M₀ (Fin n → ℤ)).comp k)
  have hA : ∀ x, A.mulVec x = -(k x).2 := fun x => by simp [A, Matrix.neg_mulVec]
  refine ⟨⟨⟨⟨_, n, A⟩, (fst ℤ M₀ (Fin n → ℤ)).comp k, ψ, fun x => ?_⟩, fun x hx hx' => hki ?_,
    fun m hm => ?_, fun y m hy => ?_, hs⟩⟩
  · rw [hA, map_neg, eq_neg_iff_add_eq_zero]
    exact hk0 x
  · change (k x).1 = 0 at hx'
    rw [hA, neg_eq_zero] at hx
    rw [map_zero]
    exact Prod.ext hx' hx
  · obtain ⟨x, hx⟩ := hk (m, 0) (by simp [hm])
    exact ⟨x, by rw [hA, hx, neg_zero], show (k x).1 = m by rw [hx]⟩
  · change ψ y = d m at hy
    obtain ⟨x, hx⟩ := hk (m, -y) (by simp [hy])
    exact ⟨x, by rw [hA, hx, neg_neg]⟩

end StatementNotions.OpenModuli
