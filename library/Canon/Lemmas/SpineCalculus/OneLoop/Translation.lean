/-
Translations of cusp loops at positively oriented shapes.
-/
import Canon.Lemmas.SpineCalculus.CuspDuality
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.SpineCalculus.OneLoop.SymplecticRows
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Translations of cusp loops

Side vectors `ℓ` of the truncation triangles that are opposite at glued sides are a complex cycle
on the cusps, and its pairing with a loop is the translation of the loop.  At shapes of positive
imaginary part the pairing of `ℓ` with its conjugate is `i` times a positive area on every cusp
torus, so the real and the imaginary part of `ℓ` span its homology, and a loop with non-zero class
has non-zero translation.

## Main results

* `SpineCalculus.OneLoop.exists_sum_intCycles`: a complex cycle is a combination of integral ones.
* `SpineCalculus.OneLoop.translation_ne_zero`: the translation of a loop with non-zero class.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra ComplexConjugate

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A complex cycle of the cusp triangulations is a complex combination of integral cycles. -/
theorem exists_sum_intCycles (hI : ∀ t a, T.ideal t a) (ℓ : T.Tet → Fin 4 → Fin 4 → ℂ) (hself : ∀ t a, ℓ t a a = 0)
    (hsum : ∀ t a, ∑ b, ℓ t a b = 0)
    (hglue : ∀ f a, a ≠ (T.side (f, false)).2 →
      ℓ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -ℓ (T.side (f, false)).1 a (T.side (f, false)).2) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (φ : Fin n → T.Tet → Fin 4 → Fin 4 → ℤ),
      (∀ k, φ k ∈ T.peripheralCycles) ∧ ∀ t a b, ℓ t a b = ∑ k, c k * φ k t a b := by
  classical
  let S : Submodule ℚ ℂ :=
    Submodule.span ℚ (Set.range fun x : T.Tet × Fin 4 × Fin 4 => ℓ x.1 x.2.1 x.2.2)
  have : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let v : T.Tet → Fin 4 → Fin 4 → S := fun t a b =>
    ⟨ℓ t a b, Submodule.subset_span ⟨(t, a, b), rfl⟩⟩
  let B := Module.finBasis ℚ S
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun x : Fin (Module.finrank ℚ S) × T.Tet × Fin 4 × Fin 4 =>
      B.repr (v x.2.1 x.2.2.1 x.2.2.2) x.1
  choose q hq using hd
  have hq' : ∀ x, (q x : ℚ) = ((d : ℤ) : ℚ) * B.repr (v x.2.1 x.2.2.1 x.2.2.2) x.1 := fun x => by
    have := hq x
    rwa [Algebra.smul_def] at this
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
  refine ⟨_, fun k => (B k : ℂ) / ((d : ℤ) : ℂ), fun k t a b => q (k, t, a, b),
    fun k => ⟨fun t a => ?_, fun t a => ?_, fun f a ha => ?_,
      fun t a _ hn => absurd (hI t a) hn⟩, fun t a b => ?_⟩
  · refine Int.cast_injective (α := ℚ) ?_
    rw [hq', show v t a a = 0 from Subtype.ext (hself t a)]
    simp
  · refine Int.cast_injective (α := ℚ) ?_
    simp only [Int.cast_sum, hq', ← mul_sum, ← Finsupp.finsetSum_apply, ← map_sum]
    rw [show ∑ b, v t a b = 0 from Subtype.ext (by simp [v, hsum])]
    simp
  · refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_neg, hq', hq', show v (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
      -v (T.side (f, false)).1 a (T.side (f, false)).2 from Subtype.ext (hglue f a ha)]
    simp
  · have h := congrArg (fun x : S => (x : ℂ)) (B.sum_repr (v t a b))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
    rw [show ℓ t a b = (v t a b : ℂ) from rfl, ← h]
    refine sum_congr rfl fun k _ => ?_
    have hd' : ((d : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
    rw [← Rat.cast_intCast (q _), hq', Rat.cast_mul, Rat.cast_intCast]
    field_simp

/-- The Hermitian sum over the sides of one triangle: twice the area, times `-i`. -/
theorem sum_conj_side_mul_corner {z μ : ℂ} (U : Fin 3 → ℂ)
    (hU : ∀ j, U (j + 1) - U (j + 2) = μ * sideVector z j) :
    conj (μ * sideVector z 0) * U 0 + conj (μ * sideVector z 1) * U 1 +
        conj (μ * sideVector z 2) * U 2 =
      ((-(2 * (Complex.normSq μ * z.im)) : ℝ) : ℂ) * Complex.I := by
  have h0 : U 1 = U 2 + μ * (1 - z) := by
    have h := hU 0
    simp [sideVector] at h
    linear_combination h
  have h1 : U 0 = U 2 - μ * z := by
    have h := hU 1
    simp [sideVector] at h
    linear_combination -h
  rw [h0, h1]
  simp only [sideVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

/-- The pairing of a combination of fluxes with corner weights, by linearity. -/
theorem sum_mul_of_eq_sum {n : ℕ} {ℓ : T.Tet → Fin 4 → Fin 4 → ℂ} {c : Fin n → ℂ}
    {φ : Fin n → T.Tet → Fin 4 → Fin 4 → ℤ} (h : ∀ t a b, ℓ t a b = ∑ k, c k * φ k t a b)
    (w : T.Tet → Fin 4 → Fin 4 → ℤ) :
    ∑ t, ∑ a, ∑ b, ℓ t a b * w t a b =
      ∑ k, c k * ((∑ t, ∑ a, ∑ b, φ k t a b * w t a b : ℤ) : ℂ) := by
  simp only [h, sum_mul, Int.cast_sum, Int.cast_mul, mul_sum, mul_assoc]
  rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_comm,
    sum_congr rfl fun t _ => sum_comm, sum_comm]

/-- The pairing of two families of integers on the ordered pairs of corners. -/
def cornerPairing (f g : T.Tet → Fin 4 → Fin 4 → ℤ) : ℤ :=
  ∑ t, ∑ a, ∑ b, f t a b * g t a b

/-- Two cycles that span a cusp give the pairing with weights on that cusp. -/
theorem exists_cornerPairing_coords (hO : T.IsOrientedIdeal) {h : T.Cusp}
    {ψ₁ ψ₂ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hdec : ∀ f ∈ T.cuspCycles h, ∃ a b : ℤ,
      f - (a • ψ₁ + b • ψ₂) ∈ LinearMap.range (T.boundaryMap h))
    {f : T.Tet → Fin 4 → Fin 4 → ℤ} (hf : f ∈ T.peripheralCycles) :
    ∃ a b : ℤ, ∀ u, T.sideFlux u ∈ T.peripheralCycles →
      (∀ t x, T.cuspAt t x ≠ h → ∀ y, u t x y = 0) →
        cornerPairing f u = a * cornerPairing ψ₁ u + b * cornerPairing ψ₂ u := by
  obtain ⟨a, b, hab⟩ := hdec _ (onCusp_mem_cuspCycles hO.1 hf h)
  refine ⟨a, b, fun u hu hu' => ?_⟩
  have hb : onCusp h f - (a • ψ₁ + b • ψ₂) ∈ T.peripheralBoundaries := by
    obtain ⟨g, hg⟩ := hab
    exact ⟨_, hg⟩
  have h1 := sum_mul_eq_zero_of_mem_peripheralBoundaries hO hb hu
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul, add_mul,
    sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum] at h1
  have h2 : cornerPairing (onCusp h f) u = cornerPairing f u := by
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : T.cuspAt t x = h
    · rw [onCusp, if_pos hx]
    · rw [hu' t x hx, mul_zero, mul_zero]
  simp only [cornerPairing] at h2 ⊢
  linarith

/-- The coherent turning on a cusp has the cycle there as side flux. -/
theorem sideFlux_onCusp_coherentTurning (h : T.Cusp) {f : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hf : f ∈ T.peripheralCycles) :
    T.sideFlux (onCusp h (coherentTurning f)) = onCusp h f := by
  rw [sideFlux_onCusp]
  refine congrArg _ (funext fun t => funext fun a => funext fun b => ?_)
  by_cases hab : a = b
  · subst hab
    rw [sideFlux_self, hf.1]
  · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    rw [sideFlux_eq _ t π hπ]
    exact (coherentTurning_side hf t π hπ).1

/-- The pairing with the turning of a cycle on a cusp is antisymmetric. -/
theorem cornerPairing_turning_comm (hO : T.IsOrientedIdeal) (h : T.Cusp)
    {f g : T.Tet → Fin 4 → Fin 4 → ℤ} (hf : f ∈ T.peripheralCycles)
    (hg : g ∈ T.peripheralCycles) :
    cornerPairing f (onCusp h (coherentTurning g)) =
      -cornerPairing g (onCusp h (coherentTurning f)) := by
  have h1 :=
    sum_mul_sideFlux_comm hO (onCusp h (coherentTurning g)) (onCusp h (coherentTurning f))
  rw [sideFlux_onCusp_coherentTurning h hf, sideFlux_onCusp_coherentTurning h hg] at h1
  have h2 : ∀ f g : T.Tet → Fin 4 → Fin 4 → ℤ, cornerPairing f (onCusp h (coherentTurning g)) =
      ∑ t, ∑ x, ∑ y, onCusp h (coherentTurning g) t x y * onCusp h f t x y := fun f g => by
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : T.cuspAt t x = h
    · rw [onCusp, onCusp, if_pos hx, if_pos hx, mul_comm]
    · simp [onCusp, hx]
  rw [h2, h2]
  exact h1

/-- **A cycle on one cusp pairs non-trivially with the side vectors** at shapes of positive
imaginary part, unless it is a boundary. -/
theorem sum_sideVector_mul_ne_zero (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hz : ∀ t, 0 < (z t).im) {μ : T.Tet → Fin 4 → ℂ} (hμ : ∀ t a, μ t a ≠ 0)
    {ℓ : T.Tet → Fin 4 → Fin 4 → ℂ} (hself : ∀ t a, ℓ t a a = 0)
    (hℓ : ∀ t a j, ℓ t a (typePartner j a) = μ t a * sideVector (z t) j)
    (hglue : ∀ f a, a ≠ (T.side (f, false)).2 →
      ℓ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -ℓ (T.side (f, false)).1 a (T.side (f, false)).2)
    {h : T.Cusp} {w : T.Tet → Fin 4 → Fin 4 → ℤ} (hw : T.sideFlux w ∈ T.peripheralCycles)
    (hoff : ∀ t a, T.cuspAt t a ≠ h → ∀ b, w t a b = 0)
    (hnb : T.sideFlux w ∉ T.peripheralBoundaries) :
    ∑ t, ∑ a, ∑ b, ℓ t a b * w t a b ≠ 0 := by
  classical
  intro h0
  have hO := hT.1
  have hsum : ∀ t a, ∑ b, ℓ t a b = 0 := fun t a => by
    rw [sum_eq_add_typePartner _ a, hself, hℓ, hℓ, hℓ]
    simp [sideVector]
    ring
  obtain ⟨n, c, φ, hφ, hsplit⟩ := exists_sum_intCycles hO.1 ℓ hself hsum hglue
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdec, -⟩ := hT.exists_cusp_basis h
  let P := cornerPairing (T := T)
  have hP : ∀ f ∈ T.peripheralCycles, ∃ a b : ℤ, ∀ u, T.sideFlux u ∈ T.peripheralCycles →
      (∀ t x, T.cuspAt t x ≠ h → ∀ y, u t x y = 0) → P f u = a * P ψ₁ u + b * P ψ₂ u :=
    fun f hf => exists_cornerPairing_coords hO hdec hf
  choose! A B hAB using hP
  let u : (T.Tet → Fin 4 → Fin 4 → ℤ) → T.Tet → Fin 4 → Fin 4 → ℤ := fun f =>
    onCusp h (coherentTurning f)
  have hu : ∀ f ∈ T.peripheralCycles, T.sideFlux (u f) = onCusp h f := fun f hf =>
    sideFlux_onCusp_coherentTurning h hf
  have hu1 : ∀ f ∈ T.peripheralCycles, T.sideFlux (u f) ∈ T.peripheralCycles := fun f hf => by
    rw [hu f hf]
    exact ((mem_cuspCycles_iff hO.1).1 (onCusp_mem_cuspCycles hO.1 hf h)).1
  have hu0 : ∀ f t x, T.cuspAt t x ≠ h → ∀ y, u f t x y = 0 := fun f t x hx y => if_neg hx
  have hcomm : ∀ f ∈ T.peripheralCycles, ∀ g ∈ T.peripheralCycles, P f (u g) = -P g (u f) :=
    fun f hf g hg => cornerPairing_turning_comm hO h hf hg
  have hψ₁' := ((mem_cuspCycles_iff hO.1).1 hψ₁).1
  have hψ₂' := ((mem_cuspCycles_iff hO.1).1 hψ₂).1
  set α : ℂ := ∑ k, c k * (A (φ k) : ℂ) with hα
  set β : ℂ := ∑ k, c k * (B (φ k) : ℂ) with hβ
  have hτ : ∀ v, T.sideFlux v ∈ T.peripheralCycles →
      (∀ t x, T.cuspAt t x ≠ h → ∀ y, v t x y = 0) →
      ∑ t, ∑ a, ∑ b, ℓ t a b * v t a b = α * P ψ₁ v + β * P ψ₂ v := fun v hv hv' => by
    rw [sum_mul_of_eq_sum hsplit, hα, hβ, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show (∑ t, ∑ a, ∑ b, φ k t a b * v t a b) = A (φ k) * P ψ₁ v + B (φ k) * P ψ₂ v from
      hAB _ (hφ k) v hv hv']
    push_cast
    ring
  -- the area of the cusp
  let U : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b => ∑ k, c k * (u (φ k) t a b : ℂ)
  have hflux : ∀ t a, T.cuspAt t a = h → ∀ j,
      U t a (typePartner (j + 1) a) - U t a (typePartner (j + 2) a) =
        μ t a * sideVector (z t) j := fun t a ha j => by
    rw [← hℓ, hsplit, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← Int.cast_sub, ← sideFlux_typePartner, hu _ (hφ k), onCusp, if_pos ha]
  have harea : ∑ t, ∑ a, ∑ b, conj (ℓ t a b) * U t a b =
      ((-(2 * ∑ x : T.Tet × Fin 4 with T.cuspAt x.1 x.2 = h,
        Complex.normSq (μ x.1 x.2) * (z x.1).im) : ℝ) : ℂ) * Complex.I := by
    rw [← Fintype.sum_prod_type' (fun t a => ∑ b, conj (ℓ t a b) * U t a b), mul_sum,
      ← sum_neg_distrib, Complex.ofReal_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : T.cuspAt x.1 x.2 = h
    · rw [if_pos hx, sum_eq_add_typePartner _ x.2, hself, map_zero, zero_mul, zero_add, hℓ, hℓ,
        hℓ]
      exact sum_conj_side_mul_corner (fun j => U x.1 x.2 (typePartner j x.2)) (hflux _ _ hx)
    · rw [if_neg hx]
      exact sum_eq_zero fun b _ => by simp [U, hu0 _ _ _ hx]
  have hpos : 0 < ∑ x : T.Tet × Fin 4 with T.cuspAt x.1 x.2 = h,
      Complex.normSq (μ x.1 x.2) * (z x.1).im := by
    obtain ⟨x, hx⟩ := Quot.mk_surjective h
    exact sum_pos (fun y _ => mul_pos (Complex.normSq_pos.2 (hμ _ _)) (hz _))
      ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have hdet : ∑ t, ∑ a, ∑ b, conj (ℓ t a b) * U t a b =
      (conj α * β - conj β * α) * (P ψ₁ (u ψ₂) : ℂ) := by
    have h1 : ∀ j, ∑ t, ∑ a, ∑ b, ℓ t a b * (u (φ j) t a b : ℂ) =
        (α * (B (φ j) : ℂ) - β * (A (φ j) : ℂ)) * (P ψ₁ (u ψ₂) : ℂ) := fun j => by
      have e1 : P ψ₁ (u (φ j)) = B (φ j) * P ψ₁ (u ψ₂) := by
        rw [hcomm _ hψ₁' _ (hφ j), hAB _ (hφ j) _ (hu1 _ hψ₁') (hu0 _),
          hcomm _ hψ₂' _ hψ₁']
        have := hcomm _ hψ₁' _ hψ₁'
        rw [show P ψ₁ (u ψ₁) = 0 by linarith]
        ring
      have e2 : P ψ₂ (u (φ j)) = -(A (φ j) * P ψ₁ (u ψ₂)) := by
        rw [hcomm _ hψ₂' _ (hφ j), hAB _ (hφ j) _ (hu1 _ hψ₂') (hu0 _)]
        have := hcomm _ hψ₂' _ hψ₂'
        rw [show P ψ₂ (u ψ₂) = 0 by linarith]
        ring
      rw [hτ _ (hu1 _ (hφ j)) (hu0 _), e1, e2]
      push_cast
      ring
    have h2 : ∀ j, ∑ t, ∑ a, ∑ b, conj (ℓ t a b) * (u (φ j) t a b : ℂ) =
        (conj α * (B (φ j) : ℂ) - conj β * (A (φ j) : ℂ)) * (P ψ₁ (u ψ₂) : ℂ) := fun j => by
      have := congrArg conj (h1 j)
      simpa only [map_sum, map_mul, map_sub, map_intCast] using this
    calc ∑ t, ∑ a, ∑ b, conj (ℓ t a b) * U t a b
        = ∑ k, c k * ∑ t, ∑ a, ∑ b, conj (ℓ t a b) * (u (φ k) t a b : ℂ) := by
          simp only [U, mul_sum, mul_left_comm (conj _)]
          rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_comm,
            sum_congr rfl fun t _ => sum_comm, sum_comm]
      _ = (conj α * β - conj β * α) * (P ψ₁ (u ψ₂) : ℂ) := by
          rw [show (conj α * β - conj β * α) = ∑ k, c k * (conj α * (B (φ k) : ℂ) -
              conj β * (A (φ k) : ℂ)) by
            simp only [mul_sub, sum_sub_distrib, mul_left_comm (c _), ← mul_sum, hα, hβ],
            sum_mul]
          exact sum_congr rfl fun k _ => by rw [h2, mul_assoc]
  have hne : conj α * β - conj β * α ≠ 0 := by
    intro e
    rw [hdet, e, zero_mul] at harea
    have := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 harea.symm).resolve_right Complex.I_ne_zero)
    linarith
  -- so both coordinates of the weights vanish
  have h3 := hτ w hw hoff
  rw [h0] at h3
  have h4 := congrArg conj h3
  simp only [map_zero, map_add, map_mul, map_intCast] at h4
  have p2 : (P ψ₂ w : ℂ) = 0 := by
    refine (mul_eq_zero.1 (?_ : (conj α * β - conj β * α) * (P ψ₂ w : ℂ) = 0)).resolve_left hne
    linear_combination α * h4 - conj α * h3
  have p1 : (P ψ₁ w : ℂ) = 0 := by
    refine (mul_eq_zero.1 (?_ : (conj α * β - conj β * α) * (P ψ₁ w : ℂ) = 0)).resolve_left hne
    linear_combination conj β * h3 - β * h4
  refine hnb (mem_peripheralBoundaries_of_sum_mul_eq_zero hO hw fun v hv => ?_)
  have h5 : P (T.sideFlux v) w = 0 := by
    rw [hAB _ hv w hw hoff, Int.cast_eq_zero.1 p1, Int.cast_eq_zero.1 p2, mul_zero, mul_zero,
      add_zero]
  have h6 := sum_mul_sideFlux_comm hO v w
  simp only [P, cornerPairing] at h5
  simp only [mul_comm] at h5 h6 ⊢
  linarith

/-- **A loop with non-zero class has non-zero translation** at shapes of positive imaginary
part. -/
theorem translation_ne_zero (hT : T.IsTorusCusped) {z : T.Tet → ℂ} (hz : ∀ t, 0 < (z t).im)
    {μ : T.Tet → Fin 4 → ℂ} (hμ : ∀ t a, μ t a ≠ 0) {ℓ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hself : ∀ t a, ℓ t a a = 0)
    (hℓ : ∀ t a j, ℓ t a (typePartner j a) = μ t a * sideVector (z t) j)
    (hglue : ∀ f a, a ≠ (T.side (f, false)).2 →
      ℓ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -ℓ (T.side (f, false)).1 a (T.side (f, false)).2)
    (L : T.CuspLoop) (hL : loopClass L ≠ 0) :
    ∑ i, ((Perm.sign (L.step i).2 : ℤ) : ℂ) *
      ℓ (L.step i).1 ((L.step i).2 0) ((L.step i).2 1) ≠ 0 := by
  classical
  obtain ⟨h, hh⟩ := exists_cuspAt_step_eq L
  have hne := sum_sideVector_mul_ne_zero hT hz hμ hself hℓ hglue
    (NeumannZagier.sideFlux_loopWeight_mem L) (fun t a ha => loopWeight_eq_zero hh ha) fun hb => by
      refine hL ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_))
      rw [← neg_mem_iff, ← NeumannZagier.sideFlux_loopWeight_eq_neg]
      exact hb
  refine fun h0 => hne ?_
  rw [← neg_eq_zero, ← h0]
  simp only [loopWeight, Int.cast_sum, Int.cast_ite, Int.cast_neg, Int.cast_zero, mul_sum, mul_ite,
    mul_zero, ← sum_neg_distrib]
  rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_comm,
    sum_congr rfl fun t _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_and, mul_comm]

end SpineCalculus.OneLoop

end
