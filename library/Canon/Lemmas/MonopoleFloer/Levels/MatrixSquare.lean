/-
The matrix of the generators with an action squares to zero.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Levels.Counterpart

/-!
# The matrix of the generators squares to zero

A matrix on generators with an action describes parts of complexes. The generators go to their
counterparts, with signs, and this map takes the matrix to the differential. So the matrix squares
to zero.

## Main definitions and results

* `MonopoleFloer.LevelComplex.counterpartMap w ε`: the map that takes the generators to their
  counterparts.
* `MonopoleFloer.LevelComplex.IsCounterpart.matrixEndomorphism_comp_self`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {G : Type*} {A : G → ℝ} {n : G → G → R} {d : G → ZMod N}
  {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w : G → K.Generator} {ε : G → Rˣ}

/-- The generators go to their counterparts, with signs. -/
def counterpartMap (w : G → K.Generator) (ε : G → Rˣ) : (G →₀ R) →ₗ[R] (K.Generator →₀ R) :=
  linearCombination R fun m => single (w m) (ε m : R)

theorem counterpartMap_single (m : G) (r : R) :
    counterpartMap w ε (single m r) = single (w m) (r * ε m) := by
  rw [counterpartMap, linearCombination_single, smul_single, smul_eq_mul]

theorem finite_support (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p)
    (p : G) : (Function.support (n p)).Finite := (hA (A p)).subset fun m hm => (hn p m hm).le

/-- The matrix lowers the action. -/
theorem matrixEndomorphism_mem (hA : ∀ b, {m | A m ≤ b}.Finite)
    (hn : ∀ p m, n p m ≠ 0 → A m < A p) {x} (hx : x ∈ supported R R {m | A m ≤ a}) :
    matrixEndomorphism n x ∈ supported R R {m | A m ≤ a} := by
  have h : supported R R {m | A m ≤ a} ≤
      (supported R R {m | A m ≤ a}).comap (matrixEndomorphism n) := by
    conv_lhs => rw [supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩ m hm
    rw [Finset.mem_coe, mem_support_iff, matrixEndomorphism_single_apply (finite_support hA hn p)]
      at hm
    exact (hn p m hm).le.trans hp
  exact h hx

theorem counterpartMap_mem {s : Set G} {x} (hx : x ∈ supported R R s) :
    counterpartMap w ε x ∈ supported R R (w '' s) := by
  have h : supported R R s ≤ (supported R R (w '' s)).comap (counterpartMap w ε) := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, counterpartMap_single]
    exact single_mem_supported R _ ⟨p, hp, rfl⟩
  exact h hx

namespace IsCounterpart

variable (h : IsCounterpart A n d S a η K w ε)
include h

/-- The matrix lowers the degree by one. -/
theorem degree_eq_sub_one {p m : G} (hp : A p ≤ a) (hm : A m ≤ a) (hpm : n p m ≠ 0) :
    d m = d p - 1 := by
  rw [← h.degree_eq hp, ← h.degree_eq hm]
  refine K.differential_mem _ (mem_support_iff.2 ?_)
  rw [h.differential_apply hp hm]
  rwa [← Units.val_mul, Ne, Units.mul_right_eq_zero]

theorem counterpartMap_apply {x} (hx : x ∈ supported R R {m | A m ≤ a}) {m : G} (hm : A m ≤ a) :
    counterpartMap w ε x (w m) = ε m * x m := by
  rw [supported_eq_span_single] at hx
  refine LinearMap.eqOn_span (f := lapply (w m) ∘ₗ counterpartMap w ε)
    (g := (ε m : R) • lapply m) ?_ hx
  rintro _ ⟨p, hp, rfl⟩
  change counterpartMap w ε (single p 1) (w m) = ε m * single p 1 m
  rw [counterpartMap_single, one_mul]
  obtain rfl | hpm := eq_or_ne p m
  · simp
  · rw [single_eq_of_ne' fun e => hpm (h.injOn hp hm e), single_eq_of_ne' hpm, mul_zero]

/-- The counterpart of a chain determines it. -/
theorem injOn_counterpartMap : Set.InjOn (counterpartMap w ε) (supported R R {m | A m ≤ a}) := by
  intro x hx y hy hxy
  ext m
  by_cases hm : A m ≤ a
  · have h1 := DFunLike.congr_fun hxy (w m)
    rw [h.counterpartMap_apply hx hm, h.counterpartMap_apply hy hm] at h1
    exact (ε m).isUnit.mul_left_cancel h1
  · rw [notMem_support_iff.1 fun h => hm (hx h), notMem_support_iff.1 fun h => hm (hy h)]

/-- The differential of a counterpart is the counterpart of the image under the matrix. -/
theorem counterpartMap_matrixEndomorphism [Fact (∀ u : Rˣ, u * u = 1)]
    (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p) {x}
    (hx : x ∈ supported R R {m | A m ≤ a}) :
    counterpartMap w ε (matrixEndomorphism n x) = K.differential (counterpartMap w ε x) := by
  rw [supported_eq_span_single] at hx
  refine LinearMap.eqOn_span (f := counterpartMap w ε ∘ₗ matrixEndomorphism n)
    (g := K.differential ∘ₗ counterpartMap w ε) ?_ hx
  rintro _ ⟨p, hp, rfl⟩
  have hs : matrixEndomorphism n (single p 1) ∈ supported R R {m | A m ≤ a} :=
    matrixEndomorphism_mem hA hn (single_mem_supported R 1 hp)
  have h1 : counterpartMap w ε (single p 1) = (ε p : R) • single (w p) 1 := by
    rw [counterpartMap_single, smul_single, smul_eq_mul, mul_one, one_mul]
  dsimp only [LinearMap.comp_apply]
  rw [h1, map_smul]
  ext y
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hy : ∃ m, A m ≤ a ∧ w m = y
  · obtain ⟨m, hm, rfl⟩ := hy
    rw [h.counterpartMap_apply hs hm, h.differential_apply hp hm,
      matrixEndomorphism_single_apply (finite_support hA hn p), mul_assoc, ← mul_assoc,
      sign_mul_self, one_mul]
  · push Not at hy
    rw [h.differential_eq_zero hp hy, mul_zero]
    refine notMem_support_iff.1 fun h' => ?_
    obtain ⟨m, hm, rfl⟩ := counterpartMap_mem hs h'
    exact hy m hm rfl

omit h in
/-- **The matrix squares to zero** if every part of it belongs to a complex. -/
theorem matrixEndomorphism_comp_self [Fact (∀ u : Rˣ, u * u = 1)]
    (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p)
    (h : ∀ b : ℝ, ∃ a ≥ b, ∃ d S η, ∃ K : LevelComplex N R, ∃ w ε,
      IsCounterpart A n d S a η K w ε) :
    matrixEndomorphism n ∘ₗ matrixEndomorphism n = 0 := by
  refine lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨a, ha, d, S, η, K, w, ε, h⟩ := h (A p)
  have hp : single p 1 ∈ supported R R {m | A m ≤ a} := single_mem_supported R 1 ha
  have h1 := matrixEndomorphism_mem hA hn hp
  refine h.injOn_counterpartMap (matrixEndomorphism_mem hA hn h1) (zero_mem _) ?_
  rw [h.counterpartMap_matrixEndomorphism hA hn h1, h.counterpartMap_matrixEndomorphism hA hn hp,
    K.differential_differential]
  exact (map_zero _).symm

end IsCounterpart

end MonopoleFloer.LevelComplex
