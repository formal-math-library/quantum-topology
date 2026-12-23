import Mathlib.RingTheory.LaurentSeries

/-!
# Constant terms of a subspace over the Laurent series

A subspace `V` of `F((X))ⁿ` has a limit at `X = 0`: the constant terms of the vectors of `V` with
power series as entries form a subspace of `Fⁿ` whose dimension is at least that of `V`.

## Main results

* `LaurentSeries.exists_mul_eq_coe`: a nonzero vector has a multiple with power series as entries,
  one of which is one.
* `LaurentSeries.exists_submodule_constantCoeff`: the limit of a subspace.
-/

open scoped PowerSeries

namespace LaurentSeries

variable {F : Type*} [Field F] {ι : Type*} [Finite ι]

/-- A nonzero vector of Laurent series has a multiple whose entries are power series, one of which
is one. -/
theorem exists_mul_eq_coe {f : ι → F⸨X⸩} (hf : f ≠ 0) :
    ∃ (c : F⸨X⸩) (g : ι → F⟦X⟧), (∃ j, g j = 1) ∧ ∀ i, c * f i = g i := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hf
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ Valued.v (f i)
  have hj0 : f j ≠ 0 := fun h ↦ hi₀ ((Valuation.zero_iff _).1
    (le_zero_iff.1 ((hj i₀).trans (by rw [h, map_zero]))))
  choose g hg using fun i ↦ (val_le_one_iff_eq_coe F ((f j)⁻¹ * f i)).1 (by
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hj i) zero_le)
  refine ⟨(f j)⁻¹, g, ⟨j, ?_⟩, fun i ↦ (hg i).symm⟩
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((hg j).trans ?_)
  rw [inv_mul_cancel₀ hj0, map_one]

/-- **The limit of a subspace**: the constant terms of the vectors of power series in a subspace
over the Laurent series form a subspace of at least the same dimension. -/
theorem exists_submodule_constantCoeff (V : Submodule F⸨X⸩ (ι → F⸨X⸩)) :
    ∃ L : Submodule F (ι → F), Module.finrank F⸨X⸩ V ≤ Module.finrank F L ∧
      ∀ c ∈ L, ∃ v : ι → F⟦X⟧, (fun i ↦ (v i : F⸨X⸩)) ∈ V ∧
        ∀ i, PowerSeries.constantCoeff (v i) = c i := by
  have := Fintype.ofFinite ι
  let L : Submodule F (ι → F) :=
    { carrier := {c | ∃ v : ι → F⟦X⟧, (fun i ↦ (v i : F⸨X⸩)) ∈ V ∧
        ∀ i, PowerSeries.constantCoeff (v i) = c i}
      zero_mem' := ⟨0, (congrArg (· ∈ V) (funext fun _ ↦
        map_zero (HahnSeries.ofPowerSeries ℤ F))).mpr V.zero_mem, by simp⟩
      add_mem' := fun ⟨v, hv, hc⟩ ⟨w, hw, hd⟩ ↦
        ⟨v + w, (congrArg (· ∈ V) (funext fun _ ↦ map_add _ _ _)).mpr (V.add_mem hv hw),
          fun i ↦ by simp [hc, hd]⟩
      smul_mem' := fun a c ⟨v, hv, hc⟩ ↦ ⟨fun i ↦ PowerSeries.C a * v i,
        (congrArg (· ∈ V) (funext fun _ ↦ map_mul _ _ _)).mpr
          (V.smul_mem (PowerSeries.C a : F⟦X⟧) hv), fun i ↦ by simp [hc]⟩ }
  refine ⟨L, ?_, fun c hc ↦ hc⟩
  by_contra! hlt
  obtain ⟨C, hC⟩ := exists_isCompl L
  let e := Module.finBasis F C
  let T : (Fin (Module.finrank F C) → F⸨X⸩) →ₗ[F⸨X⸩] ι → F⸨X⸩ :=
    Fintype.linearCombination F⸨X⸩ fun j i ↦ (PowerSeries.C ((e j : ι → F) i) : F⟦X⟧)
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := V.mkQ ∘ₗ T) (by
      have h1 := Submodule.finrank_add_eq_of_isCompl hC
      have h2 := V.finrank_quotient_add_finrank
      rw [Module.finrank_fintype_fun_eq_card] at h1 h2 ⊢
      rw [Fintype.card_fin]
      omega))
  obtain ⟨c, g, ⟨j, hj⟩, hg⟩ := exists_mul_eq_coe hf0
  let u : C := ∑ m, PowerSeries.constantCoeff (g m) • e m
  have hu : (u : ι → F) ∈ L := by
    refine ⟨fun i ↦ ∑ m, g m * PowerSeries.C ((e m : ι → F) i), ?_, fun i ↦ ?_⟩
    · convert V.smul_mem c ((Submodule.Quotient.mk_eq_zero V).1 hf) using 1
      ext1 i
      rw [map_sum, Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← hg, Pi.smul_apply, smul_smul, smul_eq_mul]
    · simp [u, Finset.sum_apply]
  have hu0 : u = 0 := Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hu u.2)
  have h := Fintype.linearIndependent_iff.1 e.linearIndependent _ hu0 j
  rw [hj, map_one] at h
  exact one_ne_zero h

end LaurentSeries
