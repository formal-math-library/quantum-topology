import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Systems dual to derivations at a rational point

Derivations of an algebra over a field that see every function of the maximal ideal of a rational
point outside its square have a dual system of functions there, modulo the square. For a
hypersurface in three coordinates the derivations given by the cross product with the gradient do
so wherever the gradient is non-zero.

## Main results

* `Canon.exists_dual_system_of_derivations`: the dual system;
* `Canon.mem_sq_of_cross`: the three cross product derivations see everything.
-/

namespace Canon

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] (φ : B →ₐ[k] k)

/-- Derivations that see every function of the maximal ideal of a rational point outside its
square have a dual system there modulo the square. -/
theorem exists_dual_system_of_derivations {J : Type*} [Fintype J]
    (δ : J → Derivation k B B)
    (hker : ∀ f, φ f = 0 → (∀ j, φ (δ j f) = 0) → f ∈ RingHom.ker φ ^ 2) :
    ∃ x : J → B, (∀ j, x j ∈ RingHom.ker φ) ∧
      ∀ f ∈ RingHom.ker φ, ∑ j, x j * δ j f - f ∈ RingHom.ker φ ^ 2 := by
  classical
  let m : Submodule k B := (RingHom.ker φ).restrictScalars k
  let Φ : m →ₗ[k] J → k :=
    LinearMap.pi fun j => φ.toLinearMap.comp ((δ j).toLinearMap.comp m.subtype)
  obtain ⟨s, hs⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := LinearMap.range Φ) (V' := m) (K := k) s
  refine ⟨fun j => (L (Pi.single j 1)).1, fun j => (L (Pi.single j 1)).2, fun f hf => ?_⟩
  have hLΦ : Φ (L (Φ ⟨f, hf⟩)) = Φ ⟨f, hf⟩ := by
    have e : L (Φ ⟨f, hf⟩) = s (Φ.rangeRestrict ⟨f, hf⟩) :=
      LinearMap.congr_fun hL (Φ.rangeRestrict ⟨f, hf⟩)
    rw [e]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (Φ.rangeRestrict ⟨f, hf⟩))
  have hdecomp : (L (Φ ⟨f, hf⟩)).1 = ∑ j, φ (δ j f) • (L (Pi.single j 1)).1 := by
    conv_lhs => rw [pi_eq_sum_univ' (Φ ⟨f, hf⟩)]
    simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    rfl
  have h1 : (L (Φ ⟨f, hf⟩)).1 - f ∈ RingHom.ker φ ^ 2 := by
    refine hker _ ?_ fun j => ?_
    · rw [map_sub, show φ (L (Φ ⟨f, hf⟩)).1 = 0 from (L (Φ ⟨f, hf⟩)).2,
        show φ f = 0 from hf, sub_zero]
    · rw [map_sub, map_sub, sub_eq_zero]
      exact congrFun hLΦ j
  have h2 : ∀ j, (L (Pi.single j 1)).1 * δ j f - φ (δ j f) • (L (Pi.single j 1)).1 ∈
      RingHom.ker φ ^ 2 := fun j => by
    have e : (L (Pi.single j 1)).1 * δ j f - φ (δ j f) • (L (Pi.single j 1)).1 =
        (L (Pi.single j 1)).1 * (δ j f - φ (δ j f) • 1) := by
      rw [mul_sub, mul_smul_comm, mul_one]
    rw [e, pow_two]
    exact Ideal.mul_mem_mul (L (Pi.single j 1)).2 (by simp [RingHom.mem_ker])
  have := add_mem (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => h2 j) h1
  rwa [Finset.sum_sub_distrib, ← hdecomp, sub_add_sub_cancel] at this

/-- Modulo the square of the maximal ideal of a rational point a function is affine in generators
of the algebra. -/
theorem exists_affine_sub_mem_sq {a b c : B}
    (hgen : Algebra.adjoin k ({a, b, c} : Set B) = ⊤) (f : B) :
    ∃ α β γ : k, f - algebraMap k B (φ f) -
      (algebraMap k B α * (a - algebraMap k B (φ a)) +
        algebraMap k B β * (b - algebraMap k B (φ b)) +
        algebraMap k B γ * (c - algebraMap k B (φ c))) ∈ RingHom.ker φ ^ 2 := by
  have hm : ∀ u : B, u - algebraMap k B (φ u) ∈ RingHom.ker φ := fun u => by
    simp [RingHom.mem_ker]
  induction (hgen ▸ Algebra.mem_top : f ∈ Algebra.adjoin k ({a, b, c} : Set B))
    using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  | algebraMap r => exact ⟨0, 0, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨α, β, γ, hu⟩ := hu
    obtain ⟨α', β', γ', hv⟩ := hv
    refine ⟨α + α', β + β', γ + γ', ?_⟩
    convert add_mem hu hv using 1
    simp only [map_add]
    ring
  | mul u v _ _ hu hv =>
    obtain ⟨α, β, γ, hu⟩ := hu
    obtain ⟨α', β', γ', hv⟩ := hv
    refine ⟨φ v * α + φ u * α', φ v * β + φ u * β', φ v * γ + φ u * γ', ?_⟩
    have huv : (u - algebraMap k B (φ u)) * (v - algebraMap k B (φ v)) ∈ RingHom.ker φ ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hm u) (hm v)
    convert add_mem (add_mem huv (Ideal.mul_mem_left _ (algebraMap k B (φ u)) hv))
      (Ideal.mul_mem_left _ (algebraMap k B (φ v)) hu) using 1
    simp only [map_add, map_mul]
    ring

/-- If three generators have a relation with gradient `g ≠ 0` at a rational point and derivations
take there the values of a non-zero multiple of the cross products with `g`, then a function of the
maximal ideal that they kill lies in its square. -/
theorem mem_sq_of_cross {a b c : B} (hgen : Algebra.adjoin k ({a, b, c} : Set B) = ⊤)
    {g : Fin 3 → k} (hg : g ≠ 0)
    (hrel : algebraMap k B (g 0) * (a - algebraMap k B (φ a)) +
      algebraMap k B (g 1) * (b - algebraMap k B (φ b)) +
      algebraMap k B (g 2) * (c - algebraMap k B (φ c)) ∈ RingHom.ker φ ^ 2)
    (δ : Fin 3 → Derivation k B B) {u : k} (hu : u ≠ 0)
    (hδ₀ : φ (δ 0 a) = 0 ∧ φ (δ 0 b) = u * g 2 ∧ φ (δ 0 c) = -(u * g 1))
    (hδ₁ : φ (δ 1 a) = -(u * g 2) ∧ φ (δ 1 b) = 0 ∧ φ (δ 1 c) = u * g 0)
    (hδ₂ : φ (δ 2 a) = u * g 1 ∧ φ (δ 2 b) = -(u * g 0) ∧ φ (δ 2 c) = 0)
    {f : B} (hf : φ f = 0) (hk : ∀ j, φ (δ j f) = 0) : f ∈ RingHom.ker φ ^ 2 := by
  obtain ⟨α, β, γ, h⟩ := exists_affine_sub_mem_sq φ hgen f
  have hzero : ∀ (D : Derivation k B B), ∀ z ∈ RingHom.ker φ ^ 2, φ (D z) = 0 := fun D z hz => by
    rw [pow_two] at hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      simp [show φ x = 0 from hx, show φ y = 0 from hy]
    | add x _ y _ hx hy => simp [hx, hy]
  have hlin : ∀ j, α * φ (δ j a) + β * φ (δ j b) + γ * φ (δ j c) = 0 := fun j => by
    have h0 := hzero (δ j) _ h
    simp [hf, hk j] at h0
    linear_combination -h0
  have e0 := hlin 0
  have e1 := hlin 1
  have e2 := hlin 2
  rw [hδ₀.1, hδ₀.2.1, hδ₀.2.2] at e0
  rw [hδ₁.1, hδ₁.2.1, hδ₁.2.2] at e1
  rw [hδ₂.1, hδ₂.2.1, hδ₂.2.2] at e2
  obtain ⟨t, hα, hβ, hγ⟩ : ∃ t, α = t * g 0 ∧ β = t * g 1 ∧ γ = t * g 2 := by
    have f0 : β * g 2 - γ * g 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination e0 : u * (β * g 2 - γ * g 1) = 0)).resolve_left hu
    have f1 : γ * g 0 - α * g 2 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 : u * (γ * g 0 - α * g 2) = 0)).resolve_left hu
    have f2 : α * g 1 - β * g 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e2 : u * (α * g 1 - β * g 0) = 0)).resolve_left hu
    by_cases h0 : g 0 = 0
    · by_cases h1 : g 1 = 0
      · have h2 : g 2 ≠ 0 := fun h2 => hg (by ext i; fin_cases i <;> assumption)
        refine ⟨γ / g 2, ?_, ?_, by field_simp⟩ <;> field_simp
        · linear_combination -f1
        · linear_combination f0
      · refine ⟨β / g 1, ?_, by field_simp, ?_⟩ <;> field_simp
        · linear_combination f2
        · linear_combination -f0
    · refine ⟨α / g 0, by field_simp, ?_, ?_⟩ <;> field_simp
      · linear_combination -f2
      · linear_combination f1
  have key := add_mem h (Ideal.mul_mem_left _ (algebraMap k B t) hrel)
  convert key using 1
  rw [hf, hα, hβ, hγ]
  simp only [map_zero, map_mul]
  ring

end Canon
