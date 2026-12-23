import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.Basic

/-!
# The Amitsur cohomology of the multiplicative group of a local ring

For a faithfully flat algebra `B` over a local ring `R` every unit of `B ⊗[R] B` that is a
cocycle of the Amitsur complex is the coboundary of a unit of `B`: the line bundle that it
descends is trivial.

## Main results

* `Algebra.TensorProduct.exists_unit_eq_of_cocycle`: cocycles are coboundaries.
-/

open TensorProduct

namespace Algebra.TensorProduct

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]

/-- An element of a faithfully flat algebra whose two images in `B ⊗ B` agree is a scalar. -/
theorem mem_range_algebraMap_of_tmul_one_eq {b : B} (h : b ⊗ₜ[R] (1 : B) = 1 ⊗ₜ b) :
    b ∈ (algebraMap R B).range := by
  let N : Submodule R B := LinearMap.range (Algebra.linearMap R B)
  have h0 : (1 : B) ⊗ₜ[R] N.mkQ b = 0 := by
    have := congrArg (LinearMap.lTensor B N.mkQ) h
    simp only [LinearMap.lTensor_tmul] at this
    have e : N.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨1, by simp⟩
    rw [← this, e, tmul_zero]
  have hb : N.mkQ b = 0 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B)
    (B ⧸ N) (h0.trans (tmul_zero _ _).symm)
  obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero N).mp hb
  exact ⟨r, hr⟩

/-- The sections of the descended module of a cocycle `u`: the elements `b` with
`1 ⊗ b = u (b ⊗ 1)`. -/
private def descended (u : B ⊗[R] B) : Submodule R B :=
  LinearMap.ker ((includeRight : B →ₐ[R] B ⊗[R] B).toLinearMap -
    (LinearMap.mulLeft R u).comp (includeLeft : B →ₐ[R] B ⊗[R] B).toLinearMap)

omit [Module.FaithfullyFlat R B] in
private theorem mem_descended {u : B ⊗[R] B} {b : B} :
    b ∈ descended u ↔ (1 : B) ⊗ₜ[R] b = u * (b ⊗ₜ 1) := by
  simp [descended, sub_eq_zero]

/-- A cocycle is a combination `∑ b ⊗ l` with `l` in the module that it descends. -/
private theorem mem_range_lTensor_descended {u : B ⊗[R] B}
    (hu : map (AlgHom.id R B) includeRight u =
      map (AlgHom.id R B) includeLeft u * includeRight u) :
    u ∈ LinearMap.range ((descended u).subtype.lTensor B) := by
  let d : B →ₗ[R] B ⊗[R] B := (includeRight : B →ₐ[R] B ⊗[R] B).toLinearMap -
    (LinearMap.mulLeft R u).comp (includeLeft : B →ₐ[R] B ⊗[R] B).toLinearMap
  have hex : Function.Exact ((descended u).subtype.lTensor B) (d.lTensor B) :=
    Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map d)
  refine (hex u).mp ?_
  have h1 : ∀ z, d.lTensor B z = map (AlgHom.id R B) includeRight z -
      includeRight u * map (AlgHom.id R B) includeLeft z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [d]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  rw [h1, hu, mul_comm, sub_self]

/-- **Hilbert 90 for a local ring**: a unit cocycle of the Amitsur complex of a faithfully flat
algebra is the coboundary of a unit. -/
theorem exists_unit_eq_of_cocycle [IsLocalRing R] {u : B ⊗[R] B} (hunit : IsUnit u)
    (hu : map (AlgHom.id R B) includeRight u =
      map (AlgHom.id R B) includeLeft u * includeRight u) :
    ∃ b : Bˣ, u = ((↑b⁻¹ : B) ⊗ₜ[R] (1 : B)) * ((1 : B) ⊗ₜ[R] (b : B)) := by
  obtain ⟨v, rfl⟩ := hunit
  have hv : map (AlgHom.id R B) includeRight (↑v⁻¹ : B ⊗[R] B) =
      map (AlgHom.id R B) includeLeft (↑v⁻¹ : B ⊗[R] B) * includeRight (↑v⁻¹ : B ⊗[R] B) := by
    refine left_inv_eq_right_inv (a := map (AlgHom.id R B) includeRight (v : B ⊗[R] B)) ?_ ?_
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [hu, mul_mul_mul_comm, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, one_mul]
  have hμ1 : lmul' R (v : B ⊗[R] B) = 1 := by
    let μ₃ : B ⊗[R] (B ⊗[R] B) →ₐ[R] B := (lmul' R).comp (map (AlgHom.id R B) (lmul' R))
    have h1 : μ₃.comp (map (AlgHom.id R B) includeRight) = lmul' R := by ext <;> simp [μ₃]
    have h2 : μ₃.comp (map (AlgHom.id R B) includeLeft) = lmul' R := by ext <;> simp [μ₃]
    have h3 : μ₃.comp (includeRight : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)) = lmul' R := by
      ext <;> simp [μ₃]
    have h := congrArg μ₃ hu
    rw [map_mul, ← AlgHom.comp_apply, h1, ← AlgHom.comp_apply, h2, ← AlgHom.comp_apply, h3] at h
    exact (v.isUnit.map (lmul' R)).mul_left_cancel (h.symm.trans (mul_one _).symm)
  -- the products of a section for `u` and a section for `u⁻¹` are scalars
  have hscalar : ∀ l ∈ descended (v : B ⊗[R] B), ∀ m ∈ descended (↑v⁻¹ : B ⊗[R] B),
      l * m ∈ (algebraMap R B).range := fun l hl m hm ↦ mem_range_algebraMap_of_tmul_one_eq <| by
    calc (l * m) ⊗ₜ[R] (1 : B) = (l ⊗ₜ 1) * (m ⊗ₜ 1) := by simp
      _ = ((v : B ⊗[R] B) * (l ⊗ₜ[R] (1 : B))) *
          ((↑v⁻¹ : B ⊗[R] B) * (m ⊗ₜ[R] (1 : B))) := by
        rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
      _ = 1 ⊗ₜ (l * m) := by rw [← mem_descended.mp hl, ← mem_descended.mp hm]; simp
  have hμv : lmul' R (↑v⁻¹ : B ⊗[R] B) = 1 := by
    have h := congrArg (lmul' R) v.inv_mul
    rwa [map_mul, hμ1, mul_one, map_one] at h
  have hex : ∃ l ∈ descended (v : B ⊗[R] B), IsUnit l := by
    by_contra hne
    push Not at hne
    let I : Ideal B := (IsLocalRing.maximalIdeal R).map (algebraMap R B)
    have hlm : ∀ l ∈ descended (v : B ⊗[R] B), ∀ m ∈ descended (↑v⁻¹ : B ⊗[R] B), l * m ∈ I := by
      intro l hl m hm
      obtain ⟨r, hr⟩ := hscalar l hl m hm
      rw [← hr]
      refine Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal r).mpr fun hru ↦ hne l hl ?_)
      exact isUnit_of_mul_isUnit_left (hr ▸ hru.map (algebraMap R B))
    have hl : ∀ l ∈ descended (v : B ⊗[R] B), l * lmul' R (↑v⁻¹ : B ⊗[R] B) ∈ I := by
      intro l hl
      obtain ⟨w, hw⟩ := mem_range_lTensor_descended hv
      rw [← hw]
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b m =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, lmul'_apply_tmul]
        rw [mul_left_comm]
        exact I.mul_mem_left b (hlm l hl m m.2)
      | add x y hx hy => simp only [map_add, mul_add]; exact add_mem hx hy
    have h1 : (1 : B) ∈ I := by
      obtain ⟨w, hw⟩ := mem_range_lTensor_descended hu
      rw [← hμ1, ← hw]
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b l =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, lmul'_apply_tmul]
        exact I.mul_mem_left b (by simpa [hμv] using hl l l.2)
      | add x y hx hy => simp only [map_add]; exact add_mem hx hy
    exact Module.FaithfullyFlat.submodule_ne_top (M := B)
      (IsLocalRing.maximalIdeal.isMaximal R) (by
        rw [Ideal.smul_top_eq_map, show Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R) = ⊤
          from (Ideal.eq_top_iff_one _).mpr h1, Submodule.restrictScalars_top])
  obtain ⟨_, hl, b, rfl⟩ := hex
  refine ⟨b, ?_⟩
  rw [mem_descended.mp hl, mul_left_comm, tmul_mul_tmul, Units.inv_mul, mul_one,
    ← Algebra.TensorProduct.one_def, mul_one]

end Algebra.TensorProduct
