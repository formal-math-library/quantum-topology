/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Strebel
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Semicontinuity of the cohomology of based complexes over a group algebra

Let `K` be a division ring of left fractions of `k[G]`, for a group `G` satisfying Strebel's
lemma. A square matrix with augmentation `1` is invertible over `K`. Hence, for a finite based
complex over `k[G]` with an endomorphism `E`, functionals that detect the image of `E` in the
cohomology of the augmented complex detect over `K` the classes fixed by `E`, so their number
bounds the dimension; and if that image vanishes one degree below, classes that are independent
after augmentation stay independent over `K` (Cochran–Orr–Teichner, Proposition 2.10).

Cochains are columns with values in `K` on which the matrices multiply from the left, a right
vector space over `K`.

## Main results

* `TopologicalFour.mulVec_injective_of_map_eq_one`.
* `TopologicalFour.exists_coboundary_of_detecting`, `TopologicalFour.exists_dependence_of_card_lt`.
* `TopologicalFour.eq_zero_of_augmentation_independent`.
-/

namespace TopologicalFour

open Matrix MulOpposite Function
open MonoidAlgebra (lift)

/-- If `1 - M` is injective on a finite-dimensional space, `M` preserves `Z` and moves its
elements only by elements of `W`, then `Z ≤ W`. -/
theorem le_of_forall_sub_mem {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Z W : Submodule F V} (M : V →ₗ[F] V)
    (hM : Injective (LinearMap.id - M : V →ₗ[F] V))
    (hZ : ∀ z ∈ Z, M z ∈ Z) (hW : ∀ z ∈ Z, z - M z ∈ W) : Z ≤ W := by
  intro z hz
  have hsurj : Surjective
      ((LinearMap.id - M : V →ₗ[F] V).restrict fun y hy => sub_mem hy (hZ y hy) : Z →ₗ[F] Z) :=
    LinearMap.injective_iff_surjective.1 fun y y' h => Subtype.ext (hM (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := hsurj ⟨z, hz⟩
  rw [← show y.1 - M y.1 = z from congrArg Subtype.val hy]
  exact hW _ y.2

section Field

variable {k : Type*} [Field k] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- A matrix that maps the kernel of `L` into the image of `D` is `D * a + b * L`. -/
theorem exists_eq_mul_add_mul [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (E : Matrix κ κ k)
    (D : Matrix κ ι k) (L : Matrix μ κ k) (h : ∀ x, L *ᵥ x = 0 → ∃ w, E *ᵥ x = D *ᵥ w) :
    ∃ (a : Matrix ι κ k) (b : Matrix κ μ k), E = D * a + b * L := by
  let e := toLin' E
  let d := toLin' D
  let l := toLin' L
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker l).subtype
    (Submodule.ker_subtype _)
  obtain ⟨sd, hsd⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict d)
  let eK := (e.comp (LinearMap.ker l).subtype).codRestrict (LinearMap.range d) fun x => by
    obtain ⟨w, hw⟩ := h x x.2
    exact ⟨w, by simpa [d, e] using hw.symm⟩
  let a := (sd.comp eK).comp q
  let r := e - d.comp a
  have hr : ∀ x, l x = 0 → r x = 0 := fun x hx => by
    have h1 : q x = ⟨x, hx⟩ := LinearMap.congr_fun hq ⟨x, hx⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hsd (eK ⟨x, hx⟩))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.codRestrict_apply] at h2
    simp only [r, a, LinearMap.sub_apply, LinearMap.comp_apply, h1]
    rw [sub_eq_zero]
    exact h2.symm
  obtain ⟨sl, hsl⟩ := l.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict l)
  obtain ⟨b, hb⟩ := LinearMap.exists_extend (r.comp sl)
  refine ⟨LinearMap.toMatrix' a, LinearMap.toMatrix' b, toLin'.injective ?_⟩
  rw [map_add, toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
  refine LinearMap.ext fun x => ?_
  have h1 : b (l x) = r (sl (l.rangeRestrict x)) := LinearMap.congr_fun hb (l.rangeRestrict x)
  have h2 : r (x - sl (l.rangeRestrict x)) = 0 := by
    refine hr _ ?_
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hsl (l.rangeRestrict x))).symm
  rw [map_sub, sub_eq_zero, ← h1] at h2
  change e x = d (a x) + b (l x)
  rw [← h2]
  simp [r]

end Field

/-- A division ring is one-dimensional over its opposite. -/
theorem finite_opposite (K : Type*) [DivisionRing K] : Module.Finite Kᵐᵒᵖ K :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv Kᵐᵒᵖ (M := K)).symm

attribute [local instance] finite_opposite

variable {k : Type*} [Field k] {G : Type*} [Group G] [NoZeroDivisors (MonoidAlgebra k G)]
  {K : Type*} [DivisionRing K] {φ : MonoidAlgebra k G →+* K}

/-- Finitely many fractions have a common denominator. -/
theorem exists_common_denominator (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {ι : Type*}
    (s : Finset ι) (x : ι → K) : ∃ d ≠ 0, ∀ i ∈ s, ∃ r, φ d * x i = φ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j s _ ih =>
    obtain ⟨d, hd, hs⟩ := ih
    obtain ⟨e, he, r, hr⟩ := hden (φ d * x j)
    refine ⟨e * d, mul_ne_zero he hd, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨r, by rw [map_mul, mul_assoc, hr]⟩
    · obtain ⟨r', hr'⟩ := hs i hi
      exact ⟨e * r', by rw [map_mul, mul_assoc, hr', map_mul]⟩

/-- Over a division ring of fractions, a matrix with augmentation `1` acts injectively. -/
theorem mulVec_injective_of_map_eq_one (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (MonoidAlgebra k G)) (hA : A.map (lift k k G 1) = 1) :
    Injective (A.map φ).mulVec := by
  have hrow : ∀ y : n → K, y ᵥ* A.map φ = 0 → y = 0 := by
    intro y hy
    obtain ⟨d, hd, hdy⟩ := exists_common_denominator hden Finset.univ y
    choose r hr using fun i => hdy i (Finset.mem_univ i)
    have h0 : r ᵥ* A = 0 := funext fun j => hφ <| by
      have h1 := congrArg (φ d * ·) (congrFun hy j)
      simpa [vecMul, dotProduct, Finset.mul_sum, ← mul_assoc, hr, map_sum] using h1
    have hr0 := hS.eq_zero_of_vecMul A (fun v hv => by simpa [hA] using hv) h0
    funext i
    have := hr i
    rw [hr0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero_iff φ hφ).2 hd)
  let T : (n → K) →ₗ[K] (n → K) := Matrix.vecMulLinear (A.map φ)
  have hT : Surjective T := LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero T).2 hrow)
  choose B hB using fun i : n => hT (Pi.single i 1)
  have hBA : Matrix.of B * A.map φ = 1 := Matrix.ext fun i j =>
    (congrFun (hB i) j).trans (by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  intro x y hxy
  have := congrArg (Matrix.of B *ᵥ ·) hxy
  simpa [mulVec_mulVec, hBA] using this

/-- The linear map of left multiplication by a matrix over `k[G]`, on columns over `K`. -/
private noncomputable abbrev act {ι κ : Type*} [Fintype κ] (φ : MonoidAlgebra k G →+* K)
    (A : Matrix ι κ (MonoidAlgebra k G)) : (κ → K) →ₗ[Kᵐᵒᵖ] (ι → K) :=
  Matrix.mulVecBilin K Kᵐᵒᵖ (A.map φ)

omit [NoZeroDivisors (MonoidAlgebra k G)] in
private theorem act_mul {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix κ μ (MonoidAlgebra k G)) (x : μ → K) :
    act φ (A * B) x = act φ A (act φ B x) := by
  simp [act, Matrix.map_mul, mulVec_mulVec]

private theorem act_injective_one_sub (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MonoidAlgebra k G)) (hM : M.map (lift k k G 1) = 0) :
    Injective (LinearMap.id - act φ M : (n → K) →ₗ[Kᵐᵒᵖ] (n → K)) := by
  have h := mulVec_injective_of_map_eq_one hS hφ hden (1 - M) <| by
    rw [Matrix.map_sub _ fun x y => map_sub _ x y, hM, sub_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  intro x y hxy
  refine h ?_
  simpa [Matrix.map_sub _ (fun x y => map_sub φ x y), sub_mulVec] using hxy

variable {ι κ μ ν π : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype π]

/-- If, after augmentation, the functionals `Λ` detect the image of `E` in the cohomology at the
middle of `D₀` and `D₁`, then over `K` they detect the classes fixed by `E`. -/
theorem exists_coboundary_of_detecting (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {D₀ : Matrix κ ι (MonoidAlgebra k G)}
    {D₁ : Matrix μ κ (MonoidAlgebra k G)} {Λ : Matrix ν κ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₀ : Matrix ι ι (MonoidAlgebra k G)}
    (hD : D₁ * D₀ = 0) (hΛ : Λ * D₀ = 0) (hE : E * D₀ = D₀ * E₀)
    (haug : ∀ x, D₁.map (lift k k G 1) *ᵥ x = 0 → Λ.map (lift k k G 1) *ᵥ x = 0 →
      ∃ w, E.map (lift k k G 1) *ᵥ x = D₀.map (lift k k G 1) *ᵥ w)
    {x : κ → K} (hx : D₁.map φ *ᵥ x = 0) (hΛx : Λ.map φ *ᵥ x = 0)
    (hfix : ∃ h, E.map φ *ᵥ x = x + D₀.map φ *ᵥ h) : ∃ w, x = D₀.map φ *ᵥ w := by
  classical
  let ε := lift k k G 1
  obtain ⟨a, b, hab⟩ := exists_eq_mul_add_mul (E.map ε) (D₀.map ε) (fromRows D₁ Λ |>.map ε)
    fun y hy => haug y
      (funext fun i => congrFun hy (Sum.inl i)) (funext fun i => congrFun hy (Sum.inr i))
  let c := algebraMap k (MonoidAlgebra k G)
  let M := E - D₀ * a.map c - b.map c * fromRows D₁ Λ
  have hca : (a.map c).map ε = a := Matrix.ext fun i j => ε.commutes _
  have hcb : (b.map c).map ε = b := Matrix.ext fun i j => ε.commutes _
  have hM : M.map ε = 0 := by
    simp only [M, Matrix.map_sub _ (fun x y => map_sub ε x y), Matrix.map_mul, hca, hcb]
    rw [hab]
    abel
  let W := LinearMap.range (act φ D₀)
  let Z := LinearMap.ker (act φ D₁) ⊓ LinearMap.ker (act φ Λ) ⊓ W.comap (act φ E - 1)
  have hD' : ∀ w, act φ D₁ (act φ D₀ w) = 0 := fun w => by
    rw [← act_mul, hD]; simp [act]
  have hΛ' : ∀ w, act φ Λ (act φ D₀ w) = 0 := fun w => by
    rw [← act_mul, hΛ]; simp [act]
  have hMz : ∀ z ∈ Z, z - act φ M z ∈ W := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hz1 hz2
    have hL : act φ (fromRows D₁ Λ) z = 0 := funext fun i => by
      rcases i with i | i
      · exact congrFun hz1 i
      · exact congrFun hz2 i
    have hMz : act φ M z = act φ E z - act φ D₀ (act φ (a.map c) z) := by
      simp only [M, act, Matrix.map_sub _ (fun x y => map_sub φ x y), map_sub,
        LinearMap.sub_apply]
      simp only [act] at hL
      rw [Matrix.map_mul, Matrix.map_mul]
      simp only [mulVecBilin_apply, ← mulVec_mulVec] at hL ⊢
      rw [hL, mulVec_zero, sub_zero]
    rw [hMz, sub_sub_eq_add_sub, add_sub_right_comm]
    refine add_mem ?_ ⟨_, rfl⟩
    rw [← neg_sub]
    exact neg_mem hz3
  suffices hZ : Z ≤ W by
    obtain ⟨h, hh⟩ := hfix
    obtain ⟨w, hw⟩ := hZ (x := x) ⟨⟨hx, hΛx⟩, ⟨h, by simp [act, hh]⟩⟩
    exact ⟨w, hw.symm⟩
  refine le_of_forall_sub_mem (act φ M) (act_injective_one_sub hS hφ hden M hM)
    (fun z hz => ?_) hMz
  obtain ⟨w, hw⟩ := hMz z hz
  have hMeq : act φ M z = z - act φ D₀ w := by rw [hw]; abel
  rw [hMeq]
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [SetLike.mem_coe, LinearMap.mem_ker] at hz1 hz2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hz1, hD', sub_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hz2, hΛ', sub_zero]
  · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
    refine sub_mem hz3 ?_
    rw [LinearMap.sub_apply, ← act_mul, hE, act_mul]
    exact sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩

/-- More classes fixed by `E` than detecting functionals are dependent over `K`. -/
theorem exists_dependence_of_card_lt (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {D₀ : Matrix κ ι (MonoidAlgebra k G)}
    {D₁ : Matrix μ κ (MonoidAlgebra k G)} {Λ : Matrix ν κ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₀ : Matrix ι ι (MonoidAlgebra k G)}
    (hD : D₁ * D₀ = 0) (hΛ : Λ * D₀ = 0) (hE : E * D₀ = D₀ * E₀)
    (haug : ∀ x, D₁.map (lift k k G 1) *ᵥ x = 0 → Λ.map (lift k k G 1) *ᵥ x = 0 →
      ∃ w, E.map (lift k k G 1) *ᵥ x = D₀.map (lift k k G 1) *ᵥ w)
    {z : Matrix κ π K} (hz : D₁.map φ * z = 0) {h : Matrix ι π K}
    (hfix : E.map φ * z = z + D₀.map φ * h) (hcard : Fintype.card ν < Fintype.card π) :
    ∃ c, c ≠ 0 ∧ ∃ w, z *ᵥ c = D₀.map φ *ᵥ w := by
  obtain ⟨c, hc, hc0⟩ : ∃ c, (Λ.map φ * z) *ᵥ c = 0 ∧ c ≠ 0 := by
    by_contra! hne
    let T : (π → K) →ₗ[Kᵐᵒᵖ] (ν → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (Λ.map φ * z)
    have := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero T).2 hne)
    have h1 : Module.finrank Kᵐᵒᵖ K = 1 :=
      (MulOpposite.opLinearEquiv Kᵐᵒᵖ (M := K)).finrank_eq.trans (Module.finrank_self _)
    simp only [Module.finrank_pi_fintype, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at this
    omega
  refine ⟨c, hc0, exists_coboundary_of_detecting hS hφ hden hD hΛ hE haug ?_ ?_
    ⟨h *ᵥ c, ?_⟩⟩
  · rw [mulVec_mulVec, hz, zero_mulVec]
  · rw [mulVec_mulVec, hc]
  · rw [mulVec_mulVec, hfix, add_mulVec, mulVec_mulVec]

/-- If, after augmentation, the image of `E₀` in the cohomology one degree below vanishes and the
classes of the columns of `z`, fixed by `E`, are independent, then they are independent over
`K`. -/
theorem eq_zero_of_augmentation_independent (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {D : Matrix ι μ (MonoidAlgebra k G)}
    {D₀ : Matrix κ ι (MonoidAlgebra k G)} {E : Matrix κ κ (MonoidAlgebra k G)}
    {E₀ : Matrix ι ι (MonoidAlgebra k G)} {z : Matrix κ π (MonoidAlgebra k G)}
    {h : Matrix ι π (MonoidAlgebra k G)} (hD : D₀ * D = 0) (hE : E * D₀ = D₀ * E₀)
    (hfix : E * z = z + D₀ * h)
    (haug : ∀ w c, D₀.map (lift k k G 1) *ᵥ w = z.map (lift k k G 1) *ᵥ c →
      c = 0 ∧ ∃ u, E₀.map (lift k k G 1) *ᵥ w = D.map (lift k k G 1) *ᵥ u)
    {w : ι → K} {c : π → K} (hwc : D₀.map φ *ᵥ w = z.map φ *ᵥ c) : c = 0 := by
  classical
  -- the mapping cone of `z`
  let ε := lift k k G 1
  let T : Matrix κ (ι ⊕ π) (MonoidAlgebra k G) := fromCols D₀ (-z)
  let E' : Matrix (ι ⊕ π) (ι ⊕ π) (MonoidAlgebra k G) := fromBlocks E₀ (-h) 0 1
  let D' : Matrix (ι ⊕ π) μ (MonoidAlgebra k G) := fromRows D 0
  have hTE : T * E' = E * T := by
    simp only [T, E', fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_neg, hE, Matrix.mul_zero,
      add_zero, Matrix.mul_one, hfix, neg_add_rev]
  have hTD : T * D' = 0 := by
    simp [T, D', fromCols_mul_fromRows, hD]
  obtain ⟨a, b, hab⟩ := exists_eq_mul_add_mul (E'.map ε) (D'.map ε) (T.map ε) fun y hy => by
    have h1 : D₀.map ε *ᵥ (y ∘ Sum.inl) = z.map ε *ᵥ (y ∘ Sum.inr) := by
      rw [← sub_eq_zero, ← hy, fromCols_map, fromCols_mulVec, Matrix.map_neg _ (map_neg ε),
        neg_mulVec, sub_eq_add_neg]
    obtain ⟨hc, u, hu⟩ := haug _ _ h1
    refine ⟨u, ?_⟩
    simp only [E', D', fromBlocks_map, fromRows_map, fromBlocks_mulVec, fromRows_mulVec]
    rw [hc, hu]
    simp [ε]
  let ca := algebraMap k (MonoidAlgebra k G)
  let M := E' - D' * a.map ca - b.map ca * T
  have hca : (a.map ca).map ε = a := Matrix.ext fun i j => ε.commutes _
  have hcb : (b.map ca).map ε = b := Matrix.ext fun i j => ε.commutes _
  have hM : M.map ε = 0 := by
    simp only [M, Matrix.map_sub _ (fun x y => map_sub ε x y), Matrix.map_mul, hca, hcb]
    rw [hab]
    abel
  let W : Submodule Kᵐᵒᵖ (ι ⊕ π → K) := LinearMap.ker (LinearMap.funLeft Kᵐᵒᵖ K Sum.inr)
  have hMu : ∀ u ∈ LinearMap.ker (act φ T),
      act φ M u = act φ E' u - act φ D' (act φ (a.map ca) u) := fun u hu => by
    simp only [LinearMap.mem_ker, act] at hu
    simp only [M, act, Matrix.map_sub _ (fun x y => map_sub φ x y), map_sub, LinearMap.sub_apply]
    rw [Matrix.map_mul, Matrix.map_mul]
    simp only [mulVecBilin_apply, ← mulVec_mulVec] at hu ⊢
    rw [hu, mulVec_zero, sub_zero]
  have hle := le_of_forall_sub_mem (Z := LinearMap.ker (act φ T)) (W := W) (act φ M)
    (act_injective_one_sub hS hφ hden M hM) (fun u hu => by
      rw [hMu u hu, LinearMap.mem_ker, map_sub, ← act_mul, hTE, act_mul, LinearMap.mem_ker.1 hu,
        ← act_mul, hTD]
      simp [act]) fun u hu => by
    rw [hMu u hu, LinearMap.mem_ker]
    funext p
    simp [LinearMap.funLeft_apply, act, E', D', fromBlocks_map, fromBlocks_mulVec, fromRows_map,
      fromRows_mulVec]
  have hmem : Sum.elim w c ∈ LinearMap.ker (act φ T) := by
    rw [LinearMap.mem_ker]
    simp [act, T, fromCols_map, fromCols_mulVec, Matrix.map_neg _ (map_neg φ), neg_mulVec, hwc]
  exact funext fun p => congrFun (hle hmem) p

end TopologicalFour
