/-
Cocycles with values in the duals of a torsion first homology group are principal.
-/
import Mathlib.Algebra.Module.Injective
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Cocycles against torsion homology

Let `A` be a representation of a group over a domain `k` with fraction field `K`.  A crossed
homomorphism from the group to the functionals `A → K` is evaluated on one-chains and vanishes on
boundaries; if a non-zero scalar annihilates the first homology it vanishes on cycles, and is
then principal, as `K` is an injective `k`-module.

* `IsFractionRing.baer`: the fraction field of a domain satisfies Baer's criterion.
* `groupHomology.exists_eq_comp_sub_of_smul_eq_zero`: the crossed homomorphism is principal.
-/

universe u

open Finsupp

/-- The fraction field of a domain satisfies Baer's criterion. -/
theorem IsFractionRing.baer {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] : Module.Baer R K := by
  intro I g
  rcases eq_or_ne I ⊥ with rfl | hI
  · refine ⟨0, fun x hx => ?_⟩
    obtain rfl := (Submodule.mem_bot R).1 hx
    exact (map_zero g).symm
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hne : algebraMap R K a ≠ 0 := fun h => ha0 (IsFractionRing.injective R K (by simpa using h))
  refine ⟨(LinearMap.id : R →ₗ[R] R).smulRight (g ⟨a, ha⟩ / algebraMap R K a), fun x hx => ?_⟩
  have h : x • g ⟨a, ha⟩ = a • g ⟨x, hx⟩ := by
    rw [← map_smul, ← map_smul]
    exact congrArg g (Subtype.ext (mul_comm x a))
  rw [LinearMap.smulRight_apply, LinearMap.id_apply, Algebra.smul_def, mul_div_assoc',
    ← Algebra.smul_def, h, Algebra.smul_def, mul_div_cancel_left₀ _ hne]

namespace groupHomology

variable {k G : Type u} [CommRing k] [IsDomain k] [Group G] (A : Rep k G)
  {K : Type u} [Field K] [Algebra k K] [IsFractionRing k K]

/-- A crossed homomorphism to the functionals with values in the fraction field is principal when
a non-zero scalar annihilates the first homology. -/
theorem exists_eq_comp_sub_of_smul_eq_zero {r : k} (hr : r ≠ 0)
    (hH : ∀ x : groupHomology A 1, r • x = 0) (u : G → A →ₗ[k] K)
    (hu : ∀ g h, u (g * h) = u g + (u h).comp (A.ρ g⁻¹)) :
    ∃ a : A →ₗ[k] K, ∀ g, u g = a.comp (A.ρ g⁻¹) - a := by
  classical
  let Φ : (G →₀ A) →ₗ[k] K := Finsupp.lsum k u
  have hΦs : ∀ g m, Φ (single g m) = u g m := fun g m => Finsupp.lsum_single _ _ _ _
  have hB : ∀ y, Φ (d₂₁ A y) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single g m =>
      rw [d₂₁_single, map_add, map_sub, hΦs, hΦs, hΦs, hu]
      simp
  have hZ : ∀ z : cycles₁ A, Φ z.1 = 0 := by
    intro z
    have h1 : H1π A (r • z) = 0 := by rw [map_smul]; exact hH _
    obtain ⟨y, hy⟩ := (H1π_eq_zero_iff (A := A) (r • z)).1 h1
    have h2 : r • Φ z.1 = 0 := by
      rw [← map_smul, show r • z.1 = (r • z : cycles₁ A).1 from rfl, ← hy]
      exact hB y
    rw [Algebra.smul_def] at h2
    exact (mul_eq_zero.1 h2).resolve_left fun h =>
      hr (IsFractionRing.injective k K (by simpa using h))
  let q := (d₁₀ A).hom
  have hle : LinearMap.ker q ≤ LinearMap.ker Φ := fun z hz => hZ ⟨z, hz⟩
  let f : LinearMap.range q →ₗ[k] K :=
    (Submodule.liftQ (LinearMap.ker q) Φ hle).comp q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨a, ha⟩ := (IsFractionRing.baer K).extension_property (LinearMap.range q).subtype
    Subtype.val_injective f
  refine ⟨a, fun g => LinearMap.ext fun m => ?_⟩
  have h : a (q (single g m)) = Φ (single g m) := by
    have h0 := congrArg (fun l => l ⟨q (single g m), LinearMap.mem_range_self _ _⟩) ha
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h0
    rw [h0]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  rw [hΦs] at h
  rw [← h, show q (single g m) = A.ρ g⁻¹ m - m from d₁₀_single (A := A) g m, map_sub]
  rfl

end groupHomology
