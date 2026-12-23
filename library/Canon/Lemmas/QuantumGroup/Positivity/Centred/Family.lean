/-
Centred families of idempotents in graded algebras.
-/
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Centred families of idempotents

In a graded algebra a family of idempotents of degree `0`, each with a centre, is centred when
nothing of degree below the difference of two centres lies between two of its members and every
non-zero element of exactly that degree between them is invertible.  Such families pass to images
and to conjugates.

## Main definitions and results

* `QuantumGroup.PositivityRoute.IsCentredFamily`
* `QuantumGroup.PositivityRoute.IsCentredFamily.map`
* `QuantumGroup.PositivityRoute.IsCentredFamily.conj`
* `QuantumGroup.PositivityRoute.exists_unit_conj_of_map_eq`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K R R' ι : Type*} [Field K] [Ring R] [Algebra K R] [Ring R'] [Algebra K R']

/-- A family of idempotents of degree `0` with centres `z`, such that there is nothing between
`e i` and `e j` below the degree `z i - z j`, and in that degree every non-zero element is
invertible between them. -/
structure IsCentredFamily (𝒜 : ℤ → Submodule K R) (e : ι → R) (z : ι → ℤ) : Prop where
  mem_zero : ∀ i, e i ∈ 𝒜 0
  idem : ∀ i, IsIdempotentElem (e i)
  eq_zero : ∀ i j δ, δ < z i - z j → ∀ x ∈ 𝒜 δ, e i * x * e j = 0
  exists_inverse : ∀ i j, ∀ x ∈ 𝒜 (z i - z j), e i * x * e j = x → x ≠ 0 →
    ∃ y ∈ 𝒜 (z j - z i), e j * y * e i = y ∧ x * y = e i ∧ y * x = e j

/-- A non-zero element of degree `z i - z j` lies between `e i` and `e j`. -/
def Linked (𝒜 : ℤ → Submodule K R) (e : ι → R) (z : ι → ℤ) (i j : ι) : Prop :=
  ∃ x ∈ 𝒜 (z i - z j), e i * x * e j = x ∧ x ≠ 0

variable {𝒜 : ℤ → Submodule K R} {e : ι → R} {z : ι → ℤ}

theorem mem_sandwich [SetLike.GradedMonoid 𝒜] {a b x : R} {δ : ℤ} (ha : a ∈ 𝒜 0) (hb : b ∈ 𝒜 0)
    (hx : x ∈ 𝒜 δ) : a * x * b ∈ 𝒜 δ := by
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded ha hx) hb

theorem IsCentredFamily.comp (h : IsCentredFamily 𝒜 e z) {κ : Type*} (g : κ → ι) :
    IsCentredFamily 𝒜 (e ∘ g) (z ∘ g) :=
  ⟨fun _ => h.mem_zero _, fun _ => h.idem _, fun _ _ => h.eq_zero _ _,
    fun _ _ => h.exists_inverse _ _⟩

/-- The only non-zero idempotent of degree `0` beneath a member is the member itself. -/
theorem IsCentredFamily.eq_of_isIdempotentElem (h : IsCentredFamily 𝒜 e z) {a : ι} {x : R}
    (hx : x ∈ 𝒜 0) (hax : e a * x * e a = x) (hidem : IsIdempotentElem x) (hx0 : x ≠ 0) :
    x = e a := by
  obtain ⟨y, -, -, hxy, -⟩ := h.exists_inverse a a x (by simpa using hx) hax hx0
  have hxe : x * e a = x := by rw [← hax, mul_assoc _ (e a) (e a), (h.idem a).eq]
  calc x = x * e a := hxe.symm
    _ = x * (x * y) := by rw [hxy]
    _ = e a := by rw [← mul_assoc, hidem.eq, hxy]

/-- A centred family maps to a centred family under a map that is onto in each degree. -/
theorem IsCentredFamily.map [SetLike.GradedMonoid 𝒜] (h : IsCentredFamily 𝒜 e z)
    {ℬ : ℤ → Submodule K R'} (f : R →ₐ[K] R') (hmaps : ∀ δ, ∀ x ∈ 𝒜 δ, f x ∈ ℬ δ)
    (hsurj : ∀ δ, ∀ y ∈ ℬ δ, ∃ x ∈ 𝒜 δ, f x = y) : IsCentredFamily ℬ (fun i => f (e i)) z where
  mem_zero i := hmaps 0 _ (h.mem_zero i)
  idem i := by rw [IsIdempotentElem, ← map_mul, (h.idem i).eq]
  eq_zero i j δ hδ y hy := by
    obtain ⟨x, hx, rfl⟩ := hsurj δ y hy
    rw [← map_mul, ← map_mul, h.eq_zero i j δ hδ x hx, map_zero]
  exists_inverse i j y hy hiyj hy0 := by
    obtain ⟨x, hx, rfl⟩ := hsurj _ y hy
    have hfx : f (e i * x * e j) = f x := by rw [map_mul, map_mul, hiyj]
    obtain ⟨w, hw, hjwi, hxw, hwx⟩ := h.exists_inverse i j (e i * x * e j)
      (mem_sandwich (h.mem_zero i) (h.mem_zero j) hx)
      (by rw [← mul_assoc, ← mul_assoc, (h.idem i).eq, mul_assoc _ (e j) (e j), (h.idem j).eq])
      (fun h0 => hy0 (by rw [← hfx, h0, map_zero]))
    exact ⟨f w, hmaps _ w hw, by rw [← map_mul, ← map_mul, hjwi],
      by rw [← hfx, ← map_mul, hxw], by rw [← hfx, ← map_mul, hwx]⟩

/-- A conjugate of a centred family by a unit of degree `0` is centred. -/
theorem IsCentredFamily.conj [SetLike.GradedMonoid 𝒜] (h : IsCentredFamily 𝒜 e z) (u : Rˣ)
    (hu : (u : R) ∈ 𝒜 0) (hu' : (↑u⁻¹ : R) ∈ 𝒜 0) :
    IsCentredFamily 𝒜 (fun i => ↑u * e i * ↑u⁻¹) z where
  mem_zero i := mem_sandwich hu hu' (h.mem_zero i)
  idem i := by
    simp only [IsIdempotentElem, mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (e i) (e i), (h.idem i).eq]
  eq_zero i j δ hδ x hx := by
    have h' := h.eq_zero i j δ hδ _ (mem_sandwich hu' hu hx)
    calc ↑u * e i * ↑u⁻¹ * x * (↑u * e j * ↑u⁻¹) = ↑u * (e i * (↑u⁻¹ * x * ↑u) * e j) * ↑u⁻¹ := by
          simp only [mul_assoc]
      _ = 0 := by rw [h', mul_zero, zero_mul]
  exists_inverse i j x hx hixj hx0 := by
    have hfix : e i * (↑u⁻¹ * x * ↑u) * e j = ↑u⁻¹ * x * ↑u := by
      conv_rhs => rw [← hixj]
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    obtain ⟨y, hy, hjyi, hxy, hyx⟩ := h.exists_inverse i j _ (mem_sandwich hu' hu hx) hfix
      (fun h0 => hx0 (by
        have := congrArg (fun t : R => ↑u * t * ↑u⁻¹) h0
        simpa [mul_assoc] using this))
    refine ⟨↑u * y * ↑u⁻¹, mem_sandwich hu hu' hy, ?_, ?_, ?_⟩
    · calc ↑u * e j * ↑u⁻¹ * (↑u * y * ↑u⁻¹) * (↑u * e i * ↑u⁻¹)
          = ↑u * (e j * y * e i) * ↑u⁻¹ := by
            simp only [mul_assoc, Units.inv_mul_cancel_left]
        _ = _ := by rw [hjyi]
    · calc x * (↑u * y * ↑u⁻¹) = ↑u * ((↑u⁻¹ * x * ↑u) * y) * ↑u⁻¹ := by
            simp only [mul_assoc, Units.mul_inv_cancel_left]
        _ = _ := by rw [hxy]
    · calc ↑u * y * ↑u⁻¹ * x = ↑u * (y * (↑u⁻¹ * x * ↑u)) * ↑u⁻¹ := by
            simp only [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [hyx]

/-- Linked members of a family stay linked in a conjugate by a unit of degree `0`. -/
theorem Linked.conj [SetLike.GradedMonoid 𝒜] {i j : ι} (h : Linked 𝒜 e z i j) (u : Rˣ)
    (hu : (u : R) ∈ 𝒜 0) (hu' : (↑u⁻¹ : R) ∈ 𝒜 0) :
    Linked 𝒜 (fun i => ↑u * e i * ↑u⁻¹) z i j := by
  obtain ⟨x, hx, hixj, hx0⟩ := h
  refine ⟨↑u * x * ↑u⁻¹, mem_sandwich hu hu' hx, ?_, fun h0 => hx0 ?_⟩
  · calc ↑u * e i * ↑u⁻¹ * (↑u * x * ↑u⁻¹) * (↑u * e j * ↑u⁻¹)
        = ↑u * (e i * x * e j) * ↑u⁻¹ := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [hixj]
  · have := congrArg (fun t : R => ↑u⁻¹ * t * ↑u) h0
    simpa [mul_assoc] using this

/-- Two complete families of orthogonal idempotents with the same image under a map with nil
kernel are conjugate by a unit that maps to `1`. -/
theorem exists_unit_conj_of_map_eq {A B : Type*} [Ring A] [Ring B] [Fintype ι] {e e' : ι → A}
    (he : CompleteOrthogonalIdempotents e) (he' : CompleteOrthogonalIdempotents e') (f : A →+* B)
    (hf : ∀ x ∈ RingHom.ker f, IsNilpotent x) (h : ∀ i, f (e i) = f (e' i)) :
    ∃ u : Aˣ, f u = 1 ∧ ∀ i, e' i = ↑u * e i * ↑u⁻¹ := by
  classical
  set a := ∑ i, e' i * e i with ha
  have hfa : f a = 1 := by
    rw [ha, map_sum, ← map_one f, ← he'.complete, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul, h, ← map_mul, (he'.idem i).eq]
  have hker : 1 - a ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, map_one, hfa, sub_self]
  obtain ⟨u, hu⟩ : IsUnit a := by simpa using (hf _ hker).isUnit_one_sub
  refine ⟨u, by rw [hu, hfa], fun i => ?_⟩
  rw [Units.eq_mul_inv_iff_mul_eq, hu, ha, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_assoc _ (e j) (e i), he'.mul_eq, he.mul_eq]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
  · simp [hij, Ne.symm hij]

end QuantumGroup.PositivityRoute
