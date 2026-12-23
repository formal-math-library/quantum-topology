/-
Rosso's map is injective for the quantum group of the weight lattice.
-/
import Canon.Lemmas.StatementNotions.JosephLetzter.Localisation
import Canon.Lemmas.StatementNotions.JosephLetzter.MonodromyAntipode

/-!
# Rosso's map is injective

On a module of type one a linear form on the endomorphisms that kills `K_{-2x} T` for all deep
dominant weights `x` kills all `K_μ T` (`StatementNotions.apply_K_mul_eq_zero`): distinct weights give
distinct characters. With the localisation of the image of Rosso's map it follows that Rosso's map
is injective (`StatementNotions.apply_eq_zero_of_entry_eq_zero`).
-/

universe u

open Hopf Hopf.RibbonCompletion QuantumGroup
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace StatementNotions

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
  {χ : (I → ℤ) → (I → ℤ) → kˣ}

/-- The antipode is injective. -/
theorem antipode_injective : Function.Injective
    (HopfAlgebra.antipode k : Uq k t (weightLattice C) →ₗ[k] Uq k t (weightLattice C)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  have h := antipode_antipode_eq a
  rw [ha, map_zero] at h
  have h1 := congrArg (fun b => Uq.K k t (weightLattice C) (-fun _ => 2) * b *
    Uq.K k t _ (fun _ => 2)) h
  simp only [mul_zero, zero_mul, ← mul_assoc, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, one_mul] at h1
  rw [mul_assoc, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, mul_one] at h1
  exact h1.symm

variable (hχ : Uq.IsTorusForm t (weightLattice C) χ)
include hχ

/-- A linear form that kills `K_{-2(x₀ + x)} T` for all dominant `x` kills all `K_μ T`. -/
theorem apply_K_mul_eq_zero {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {π : Uq k t (weightLattice C) →ₐ[k] Module.End k V} (hπ : Uq.IsTypeOne χ π)
    (ω : Module.Dual k (Module.End k V)) (T : Module.End k V) (x₀ : I → ℕ)
    (h : ∀ x : I → ℕ, ω (π (Uq.K k t _ (-fun i => 2 * ((x₀ + x) i : ℤ))) * T) = 0) (μ : I → ℤ) :
    ω (π (Uq.K k t _ μ) * T) = 0 := by
  classical
  obtain ⟨s, hs⟩ := Uq.exists_finset_torusWeightSpace (π := π) hχ
  have h1 (μ : I → ℤ) : π (Uq.K k t _ μ) = ∑ y ∈ s, (χ μ y : k) • Uq.torusProj hχ hπ y :=
    (hπ.isInternal hχ).linearMap_ext fun y v hv => by
      rw [Uq.K_apply_of_mem hv]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Uq.torusProj_apply_of_mem hχ hπ _ hv,
        smul_ite, smul_zero, Finset.sum_ite_eq]
      split_ifs with hy
      · rfl
      · rw [hs y hy] at hv
        rw [(Submodule.mem_bot k).mp hv, smul_zero]
  have h2 (μ : I → ℤ) : ω (π (Uq.K k t _ μ) * T) =
      ∑ y ∈ s, (χ μ y : k) * ω (Uq.torusProj hχ hπ y * T) := by
    rw [h1, Finset.sum_mul, map_sum]
    simp
  let n (x : I → ℕ) : I → ℤ := -fun i => 2 * (x i : ℤ)
  have hn (x y : I → ℕ) : n (x + y) = n x + n y := funext fun i => by simp [n]; ring
  let X (y : I → ℤ) : Multiplicative (I → ℕ) →* k :=
    { toFun := fun x => (χ (n x.toAdd) y : k)
      map_one' := by
        rw [toAdd_one, show n 0 = 0 from funext fun i => by simp [n], hχ.symm, hχ.zero_right,
          Units.val_one]
      map_mul' := fun a b => by rw [toAdd_mul, hn, hχ.add_left, Units.val_mul] }
  have hX : Function.Injective X := fun y z hyz => by
    have h3 (x : I → ℕ) : χ (n x) y = χ (n x) z := Units.ext (DFunLike.congr_fun hyz (.ofAdd x))
    have h4 : y + y = z + z := hχ.separating _ _ fun μ => by
      have h5 (z : I → ℤ) : χ μ (z + z) = χ (n fun i => (-μ i).toNat) z *
          (χ (n fun i => (μ i).toNat) z)⁻¹ := by
        rw [← hχ.neg_left, ← hχ.add_left, hχ.add_right, ← hχ.add_left]
        congr 1
        funext i
        simp only [n, Pi.add_apply, Pi.neg_apply]
        omega
      rw [h5, h5, h3, h3]
    funext i
    have := congrFun h4 i
    simp only [Pi.add_apply] at this
    omega
  have h3 := linearIndependent_iff'.mp
    ((linearIndependent_monoidHom (Multiplicative (I → ℕ)) k).comp X hX) s
    (fun y => (χ (n x₀) y : k) * ω (Uq.torusProj hχ hπ y * T)) (by
      funext x
      rw [Finset.sum_apply, Pi.zero_apply, ← h x.toAdd]
      refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (h2 (n (x₀ + x.toAdd))).symm
      rw [hn, hχ.add_left, Units.val_mul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      change _ * (χ (n x.toAdd) y : k) = _
      ring)
  rw [h2]
  exact Finset.sum_eq_zero fun y hy => by
    rw [(mul_eq_zero.mp (h3 y hy)).resolve_left (Units.ne_zero _), mul_zero]

/-- **Rosso's map is injective**: a linear form at which the entry of `(ρ_V ⊗ id)(R₂₁ R)` vanishes
kills the image of `U` in the endomorphisms of `V`. -/
theorem apply_eq_zero_of_entry_eq_zero {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))}
    [𝓡.LOperators] (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) {V : Hopf.FDRep k (Uq k t (weightLattice C))}
    (hV : 𝓡.category V) {ω : Module.Dual k (Module.End k V.V)}
    (h : entry _ ω (𝓡.monodromy V hV) = 0) (u : Uq k t (weightLattice C)) : ω (V.ρ u) = 0 := by
  have hK (z u : Uq k t (weightLattice C))
      (hz : HopfAlgebra.antipode k z = parityProj C k t 0 u) (μ : I → ℤ) :
      ω (V.ρ (Uq.K k t _ μ * z)) = 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_parityProj_mul_dominantK_mem h𝓡 hχ hC hq u
    rw [map_mul]
    refine apply_K_mul_eq_zero hχ ((h𝓡.category_iff V).mp hV) ω (V.ρ z) x₀ (fun x => ?_) μ
    rw [← map_mul]
    refine apply_eq_zero_of_antipode_mem V hV antipode_injective h ?_
    rw [HopfAlgebra.antipode_mul_antidistrib, hz, Uq.hopfAntipode_K, neg_neg]
    exact mul_dominantK_add_mem h𝓡 hχ hC hq hx₀ x
  let e := LinearEquiv.ofBijective (HopfAlgebra.antipode k : Uq k t (weightLattice C) →ₗ[k] _)
    ⟨antipode_injective, antipode_surjective⟩
  have he (v : Uq k t (weightLattice C)) : HopfAlgebra.antipode k (e.symm v) = v :=
    e.apply_symm_apply v
  suffices ∀ v, ω (V.ρ (e.symm v)) = 0 from e.symm_apply_apply u ▸ this (e u)
  intro v
  rw [← sum_coeff_parityHom C k t v, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  change ω (V.ρ (e.symm (parityProj C k t w v))) = 0
  obtain ⟨μ, rfl⟩ := exists_parity_eq w
  have h1 := hK (Uq.K k t _ μ * e.symm (parityProj C k t (parity I μ) v)) (v * Uq.K k t _ (-μ)) (by
    rw [HopfAlgebra.antipode_mul_antidistrib, he, Uq.hopfAntipode_K,
      parityProj_mul_right (parityHom_K C k t (-μ)), map_neg, zero_sub, neg_neg]) (-μ)
  rwa [← mul_assoc, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, one_mul] at h1

/-- Rosso's map for the quantum group of the weight lattice, as an injective linear map on the space
of matrix coefficients. -/
theorem exists_injective_rossoMap {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))}
    [𝓡.LOperators] (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1) : ∃ T : 𝓡.coefficientSpace →ₗ[k] Uq k t (weightLattice C),
      Function.Injective T ∧ ∀ V hV ω, T (𝓡.coefficient V hV ω) = entry _ ω (𝓡.monodromy V hV) :=
  exists_rossoMap fun _ hV _ h => apply_eq_zero_of_entry_eq_zero hχ h𝓡 hC hq hV h

end StatementNotions
