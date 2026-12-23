import Canon.Models.FiniteGaugeTau.Support

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace DijkgraafWitten.Tau

variable {F : Type} [Group F]

/-- Degree `0`: `π` is injective (nothing bounds into degree `0`). -/
theorem π_zero_injective : Function.Injective (π (coeff F) 0).hom := by
  have : IsIso (π (coeff F) 0) := (inhomogeneousCochains (coeff F)).isIso_homologyπ₀
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The sequence `Cⁿ → Zⁿ⁺¹ → Hⁿ⁺¹` (`toCocycles`, then `π`) is exact. -/
theorem exact_toCocycles_π (n : ℕ) :
    (ShortComplex.mk (toCocycles (coeff F) n (n + 1)) (π (coeff F) (n + 1))
      ((inhomogeneousCochains (coeff F)).toCycles_comp_homologyπ n (n + 1))).Exact :=
  ShortComplex.exact_of_g_is_cokernel _
    ((inhomogeneousCochains (coeff F)).homologyIsCokernel n (n + 1)
      (CochainComplex.prev_nat_succ n))

/-- The function of `toCocycles b` is the coboundary `d b`. -/
theorem cochainOf_toCocycles (n : ℕ) (b : (Fin n → F) → Additive ℂˣ) :
    cochainOf ((toCocycles (coeff F) n (n + 1)).hom b) =
      (inhomogeneousCochains.d (coeff F) n).hom b := by
  have h := (inhomogeneousCochains (coeff F)).toCycles_i n (n + 1)
  rw [inhomogeneousCochains.d_def] at h
  exact congrArg (fun f => f.hom b) h

/-- A cocycle is determined by its function. -/
theorem cochainOf_injective (n : ℕ) : Function.Injective (cochainOf (F := F) (n := n)) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- Degree `n + 1`: a cocycle has class `0` iff its function is a coboundary `d b`. -/
theorem π_succ_eq_zero_iff (n : ℕ) (x : cocycles (coeff F) (n + 1)) :
    (π (coeff F) (n + 1)).hom x = 0 ↔
      ∃ b : (Fin n → F) → Additive ℂˣ,
        (inhomogeneousCochains.d (coeff F) n).hom b = cochainOf x := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_toCocycles_π n) x h
    exact ⟨b, (cochainOf_toCocycles n b).symm.trans (congrArg cochainOf hb)⟩
  · rintro ⟨b, hb⟩
    have hx : (toCocycles (coeff F) n (n + 1)).hom b = x :=
      cochainOf_injective (n + 1) ((cochainOf_toCocycles n b).trans hb)
    rw [← hx]
    exact congrArg (fun f => f.hom b)
      ((inhomogeneousCochains (coeff F)).toCycles_comp_homologyπ n (n + 1))

/-- `ClassEqIff F`, exactly the named `Prop` of `Support.lean`. -/
theorem classEqIff : ClassEqIff F := by
  refine ⟨fun z z' h => π_zero_injective h, fun n z z' => ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub, π_succ_eq_zero_iff]
  refine exists_congr fun b => ?_
  rw [cochainOf, map_sub, ← cochainOf, ← cochainOf, eq_sub_iff_add_eq', eq_comm]

end DijkgraafWitten.Tau
