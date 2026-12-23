/-
A strand homotopic into the capped surface: separating discs only.
-/
import Canon.Lemmas.GroupTheory.SurfaceDegree
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A separating compressing disc leaves too many classes

When a group is a free product of two factors and a map to the surface group has non-zero degree
on one of them, that factor carries all `2 g` classes of the surface group, so with `k` more on
the other factor the classes of the product need `2 g + k` values to tell them apart.

## Main results

* `Manifold3.CyclicSurgery.false_of_values`

This file contains lemmas and auxiliary definitions only.
-/

open Monoid Port.SurfaceWord Module

namespace Manifold3.CyclicSurgery

variable {g : ℕ} {C : Type*} [Group C] {π : FreeGroup (Fin g × Fin 2) →* C}

/-- The classes of the surface group: any values on the generators extend. -/
theorem exists_hom_of_values (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) (v : Fin g × Fin 2 → ℚ) :
    ∃ χ : C →* Multiplicative ℚ, ∀ x, χ (π (FreeGroup.of x)) = Multiplicative.ofAdd (v x) := by
  let f : FreeGroup (Fin g × Fin 2) →* Multiplicative ℚ :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (v x)
  have hf : π.ker ≤ f.ker := hker.le.trans (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
      rw [orientableWord, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        mul_comm]))))
  refine ⟨π.liftOfSurjective hπ ⟨f, hf⟩, fun x => ?_⟩
  rw [show π.liftOfSurjective hπ ⟨f, hf⟩ (π (.of x)) = f (.of x) from
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hf⟩ _]
  simp [f]

/-- A homomorphism of non-zero degree sees every class. -/
theorem eq_one_of_comp_eq_one (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {B : Type*} [Group B] (f : B →* C)
    {n : ℤ} (hn : n ≠ 0) {w : FreeGroup (Fin g × Fin 2)}
    (hw : w ∈ ⁅(FreeGroup.lift fun b => Function.surjInv hπ (f b)).range,
      (FreeGroup.lift fun b => Function.surjInv hπ (f b)).range⁆)
    (hd : (orientableWord g ^ n)⁻¹ * w ∈
      ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆)
    (χ : C →* Multiplicative ℚ) (hχ : χ.comp f = 1) : χ = 1 := by
  have hrange : (FreeGroup.lift fun b => Function.surjInv hπ (f b)).range ≤
      f.range.comap π := by
    rintro _ ⟨u, rfl⟩
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of b => exact ⟨b, by simp [Function.surjInv_eq hπ]⟩
    | inv_of b hb => rw [map_inv]; exact inv_mem hb
    | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
  have hdvd := SurfaceDegree.index_dvd π hπ hker _ (Subgroup.commutator_mono hrange hrange hw) hd
  have hidx : f.range.index ≠ 0 := fun h0 => hn (by simpa [h0] using hdvd)
  ext γ
  obtain ⟨k, hk, -, b, hb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx γ
  have h1 : k • (χ γ).toAdd = 0 := by
    rw [← toAdd_pow, ← map_pow, ← hb, ← MonoidHom.comp_apply, hχ]
    rfl
  simpa [hk.ne'] using h1

/-- Values on a lift of each generator and on one element determine a class of a group of which
that element normally generates the kernel of the map to the surface group. -/
theorem eq_one_of_values (hπ : Function.Surjective π) {G : Type*} [Group G] {h : G →* C} {c : G}
    (hc : h.ker = Subgroup.normalClosure {c}) {lift : Fin g × Fin 2 → G}
    (hlift : ∀ x, h (lift x) = π (FreeGroup.of x)) (φ : G →* Multiplicative ℚ)
    (hzero : ∀ x, φ (lift x) = 1) (hc0 : φ c = 1) : φ = 1 := by
  have hkerle : h.ker ≤ φ.ker := hc.le.trans
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hc0))
  ext u
  obtain ⟨w, hw⟩ := hπ (h u)
  have hw' : h (FreeGroup.lift lift w) = h u := by
    rw [← hw]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (h.comp (FreeGroup.lift lift)) π
      fun x => by simp [hlift]) w
  have h1 : φ.comp (FreeGroup.lift lift) = 1 :=
    FreeGroup.ext_hom _ _ fun x => by simp [hzero]
  have h2 : (FreeGroup.lift lift w)⁻¹ * u ∈ φ.ker := hkerle (by simp [hw'])
  rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, h1] at h2
  simpa using h2

/-- A factor that sees every class and a factor onto `ℤᵏ` need `2 g + k` values. -/
theorem false_of_values (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {G B B' σ : Type*} [Group G]
    [Group B] [Group B'] [Fintype σ] (i : B →* G) (i' : B' →* G) (q : B →* C) {k : ℕ}
    {α : B' →* Multiplicative (Fin k → ℤ)} (hα : Function.Surjective α)
    (hsee : ∀ χ : C →* Multiplicative ℚ, χ.comp q = 1 → χ = 1)
    (hext : ∀ (f : B →* Multiplicative ℚ) (f' : B' →* Multiplicative ℚ),
      ∃ φ : G →* Multiplicative ℚ, φ.comp i = f ∧ φ.comp i' = f')
    (huniq : ∀ φ φ' : G →* Multiplicative ℚ,
      φ.comp i = φ'.comp i → φ.comp i' = φ'.comp i' → φ = φ') (u : σ → G)
    (hu : ∀ φ : G →* Multiplicative ℚ, (∀ s, φ (u s) = 1) → φ = 1)
    (hcard : Fintype.card σ < 2 * g + k) : False := by
  let coord (b : B') : Fin k → ℚ := fun j => ((α b).toAdd j : ℚ)
  have hcoord : ∀ a b, coord (a * b) = coord a + coord b := fun a b =>
    funext fun j => by simp [coord]
  choose χ hχ using exists_hom_of_values hπ hker
  choose φ hφi hφi' using fun p : (Fin g × Fin 2 → ℚ) × (Fin k → ℚ) =>
    hext ((χ p.1).comp q)
      (MonoidHom.mk' (fun b => Multiplicative.ofAdd (∑ j, p.2 j * coord b j)) fun a b => by
        simp only [hcoord, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofAdd_add])
  have hχadd : ∀ u v γ, χ (u + v) γ = χ u γ * χ v γ := fun u v γ => by
    obtain ⟨w, rfl⟩ := hπ γ
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x => rw [hχ, hχ, hχ, Pi.add_apply, ofAdd_add]
    | inv_of x hx => rw [map_inv, map_inv, map_inv, map_inv, hx, mul_inv]
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb, mul_mul_mul_comm]
  have hadd : ∀ p p', φ (p + p') = φ p * φ p' := fun p p' => by
    refine huniq _ _ (MonoidHom.ext fun b => ?_) (MonoidHom.ext fun b => ?_)
    · show φ (p + p') (i b) = φ p (i b) * φ p' (i b)
      have h₁ := fun r => DFunLike.congr_fun (hφi r) b
      simp only [MonoidHom.comp_apply] at h₁
      rw [h₁, h₁, h₁]
      exact hχadd p.1 p'.1 _
    · show φ (p + p') (i' b) = φ p (i' b) * φ p' (i' b)
      have h₁ := fun r => DFunLike.congr_fun (hφi' r) b
      simp only [MonoidHom.comp_apply, MonoidHom.mk'_apply] at h₁
      rw [h₁, h₁, h₁, ← ofAdd_add, ← Finset.sum_add_distrib]
      exact congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun j _ => by simp [add_mul])
  let L : (Fin g × Fin 2 → ℚ) × (Fin k → ℚ) →+ (σ → ℚ) :=
    AddMonoidHom.mk' (fun p s => (φ p (u s)).toAdd) fun p p' => by
      ext
      simp [hadd]
  have hinj : Function.Injective L.toRatLinearMap := by
    refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
    have hall : φ p = 1 := hu _ fun s => congrArg Multiplicative.ofAdd (congrFun hp s)
    have h₁ := hφi p
    rw [hall, MonoidHom.one_comp] at h₁
    have h₂ := hφi' p
    rw [hall, MonoidHom.one_comp] at h₂
    refine Prod.ext (funext fun x => ?_) (funext fun j => ?_)
    · simpa [hχ] using DFunLike.congr_fun (hsee _ h₁.symm) (π (FreeGroup.of x))
    · obtain ⟨b, hb⟩ := hα (Multiplicative.ofAdd (Pi.single j 1))
      have h3 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h₂ b)
      simpa [coord, hb, Pi.single_apply] using h3.symm
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [finrank_prod, finrank_fintype_fun_eq_card] at this
  omega

end Manifold3.CyclicSurgery
