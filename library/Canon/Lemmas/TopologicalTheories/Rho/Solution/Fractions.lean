/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Fractions
import Canon.Lemmas.TopologicalFour.LTwoSignature.Semicontinuity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Semicontinuity for the cohomology of a bounding manifold

Three further consequences over the fractions `K` of `k[G]` of the invertibility of square
matrices with augmentation `1`. For a based complex with an endomorphism `E`:

* if, after augmentation, a family of functionals detects the image of `E` in cohomology, then
  more classes fixed by `E` than functionals are dependent, even if the functionals do not vanish
  on coboundaries;
* functionals on cochains that are independent on cocycles after augmentation stay independent on
  cocycles, if after augmentation the image of `E` vanishes one degree higher;
* if one functional detects after augmentation and restricts on coboundaries to the multiple of
  another one by a nonzero element with augmentation zero, as the value on a loop does, then
  every class fixed by `E` vanishes over `K`.

Denominators are cleared on either side, so that the results hold over `k[G]`.

## Main results

* `FarTopology.Rho.exists_groupAlgebra_dependence`.
* `FarTopology.Rho.eq_zero_of_vanish_on_cocycles`.
* `FarTopology.Rho.exists_mul_eq_coboundary_of_loop`.
-/

namespace FarTopology.Rho

open Matrix MulOpposite Function TopologicalFour
open MonoidAlgebra (lift)

attribute [local instance] finite_opposite

section LinearAlgebra

variable {K : Type*} [DivisionRing K] {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- A row that annihilates the kernel of a matrix is a combination of its rows. -/
theorem exists_vecMul_eq_of_forall (A : Matrix μ κ K) (v : κ → K)
    (h : ∀ x, A *ᵥ x = 0 → v ⬝ᵥ x = 0) : ∃ w, w ᵥ* A = v := by
  classical
  let T : (κ → K) →ₗ[Kᵐᵒᵖ] (μ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ A
  let f : (κ → K) →ₗ[Kᵐᵒᵖ] K :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun s x => by
        simp [dotProduct, Finset.sum_mul, mul_assoc] }
  obtain ⟨sT, hsT⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (f.comp sT)
  refine ⟨fun i => g (Pi.single i 1), funext fun j => ?_⟩
  have h1 : g (T (Pi.single j 1)) = f (sT (T.rangeRestrict (Pi.single j 1))) :=
    LinearMap.congr_fun hg (T.rangeRestrict (Pi.single j 1))
  have h2 : f (Pi.single j 1 - sT (T.rangeRestrict (Pi.single j 1))) = 0 := by
    refine h _ ?_
    change T _ = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hsT (T.rangeRestrict (Pi.single j 1)))).symm
  rw [map_sub, sub_eq_zero, ← h1] at h2
  have h3 : f (Pi.single j 1) = v j := dotProduct_single_one v j
  have h4 : T (Pi.single j 1) = ∑ i, op (A i j) • (Pi.single i 1 : μ → K) := by
    funext i
    simp [T, Finset.sum_apply, Pi.single_apply]
  rw [← h3, h2, h4, map_sum]
  simp [vecMul, dotProduct]

end LinearAlgebra

section Fractions

variable {k : Type*} [Field k] {G : Type*} [Group G] [NoZeroDivisors (MonoidAlgebra k G)]
  {K : Type*} [DivisionRing K] {φ : MonoidAlgebra k G →+* K}

omit [NoZeroDivisors (MonoidAlgebra k G)] in
private theorem mapDomain_inv_inv (a : MonoidAlgebra k G) :
    MonoidAlgebra.mapDomain (fun g : G => g⁻¹)
      (MonoidAlgebra.mapDomain (fun g : G => g⁻¹) a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hx, hy]
  | single g c => simp

/-- Every fraction has a denominator on the right as well. -/
theorem exists_right_denominator (hG : HasFolnerSets G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) (x : K) :
    ∃ s ≠ 0, ∃ t, x * φ s = φ t := by
  obtain ⟨d, hd, r, hr⟩ := hden x
  set σ : MonoidAlgebra k G → MonoidAlgebra k G := MonoidAlgebra.mapDomain fun g : G => g⁻¹
  have hσ : ∀ a, σ (σ a) = a := mapDomain_inv_inv
  have hσd : σ d ≠ 0 := fun h => hd <| by
    rw [← hσ d, h]
    exact MonoidAlgebra.mapDomain_zero _
  obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_mul hG (σ r) hσd
  have h1 : r * σ b = d * σ a := by
    have := congrArg σ hab
    simp only [σ, mapDomain_inv_mul, mapDomain_inv_inv] at this
    exact this
  refine ⟨σ b, fun h => hb ?_, σ a, ?_⟩
  · rw [← hσ b, h]
    exact MonoidAlgebra.mapDomain_zero _
  · refine mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 hd) ?_
    rw [← mul_assoc, hr, ← map_mul, h1, map_mul]

/-- Finitely many fractions have a common denominator on the right. -/
theorem exists_common_right_denominator (hG : HasFolnerSets G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {ι : Type*} (s : Finset ι) (x : ι → K) :
    ∃ d ≠ 0, ∀ i ∈ s, ∃ r, x i * φ d = φ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j s _ ih =>
    obtain ⟨d, hd, hs⟩ := ih
    obtain ⟨e, he, r, hr⟩ := exists_right_denominator hG hφ hden (x j * φ d)
    refine ⟨d * e, mul_ne_zero hd he, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨r, by rw [map_mul, ← mul_assoc, hr]⟩
    · obtain ⟨r', hr'⟩ := hs i hi
      exact ⟨r' * e, by rw [map_mul, ← mul_assoc, hr', map_mul]⟩

variable {ι κ μ ν π : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype π]

omit [Fintype κ] in
/-- A combination over `K` of columns over `k[G]` that lies in the image of a matrix is, up to a
nonzero factor on the right, a combination over `k[G]` in the image over `k[G]`. -/
theorem exists_groupAlgebra_of_mulVec_eq (hG : HasFolnerSets G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {z : Matrix κ π (MonoidAlgebra k G)}
    {D : Matrix κ ι (MonoidAlgebra k G)} {c : π → K} {w : ι → K}
    (h : z.map φ *ᵥ c = D.map φ *ᵥ w) :
    ∃ s ≠ 0, ∃ c' w', (∀ p, c p * φ s = φ (c' p)) ∧ z *ᵥ c' = D *ᵥ w' := by
  obtain ⟨s, hs, hsx⟩ := exists_common_right_denominator hG hφ hden Finset.univ (Sum.elim c w)
  choose r hr using fun i => hsx i (Finset.mem_univ i)
  refine ⟨s, hs, r ∘ Sum.inl, r ∘ Sum.inr, fun p => hr (Sum.inl p), funext fun j => hφ ?_⟩
  have h1 := congrArg (fun v => v j * φ s) h
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, mul_assoc] at h1
  simp only [mulVec, dotProduct, map_sum, map_mul, Function.comp_apply]
  simpa [← hr] using h1

/-- Over a division ring of fractions, a matrix with augmentation `1` acts injectively on rows. -/
theorem vecMul_injective_of_map_eq_one (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (MonoidAlgebra k G)) (hA : A.map (lift k k G 1) = 1) (y : n → K)
    (hy : y ᵥ* A.map φ = 0) : y = 0 := by
  obtain ⟨d, hd, hdy⟩ := exists_common_denominator hden Finset.univ y
  choose r hr using fun i => hdy i (Finset.mem_univ i)
  have h0 : r ᵥ* A = 0 := funext fun j => hφ <| by
    simp only [vecMul, dotProduct, map_sum, map_mul, ← hr, Pi.zero_apply, map_zero]
    have h1 : ∑ i, y i * A.map φ i j = 0 := congrFun hy j
    simp only [mul_assoc, ← Finset.mul_sum, Matrix.map_apply] at h1 ⊢
    rw [h1, mul_zero]
  have hr0 := hS.eq_zero_of_vecMul A (fun v hv => by simpa [hA] using hv) h0
  funext i
  have := hr i
  rw [hr0, Pi.zero_apply, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero_iff φ hφ).2 hd)

omit [NoZeroDivisors (MonoidAlgebra k G)] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype π] in
/-- The constant lift of a matrix over `k` has that matrix as augmentation. -/
theorem map_algebraMap_map_lift (a : Matrix ι κ k) :
    (a.map (algebraMap k (MonoidAlgebra k G))).map (lift k k G 1) = a :=
  Matrix.ext fun _ _ => (lift k k G 1).commutes _

/-- If, after augmentation, the functionals `Λ` detect the image of `E` in the cohomology at the
middle of `D₀` and `D₁`, then over `K` more cocycles fixed by `E` than functionals are dependent
modulo coboundaries. -/
theorem exists_fractions_dependence (hS : AugmentationInjective k G) (hφ : Injective φ)
    (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r) {D₀ : Matrix κ ι (MonoidAlgebra k G)}
    {D₁ : Matrix μ κ (MonoidAlgebra k G)} {Λ : Matrix ν κ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₀ : Matrix ι ι (MonoidAlgebra k G)}
    (hD : D₁ * D₀ = 0) (hE : E * D₀ = D₀ * E₀)
    (haug : ∀ x, D₁.map (lift k k G 1) *ᵥ x = 0 → Λ.map (lift k k G 1) *ᵥ x = 0 →
      ∃ w, E.map (lift k k G 1) *ᵥ x = D₀.map (lift k k G 1) *ᵥ w)
    {z : Matrix κ π K} (hz : D₁.map φ * z = 0) {h : Matrix ι π K}
    (hfix : E.map φ * z = z + D₀.map φ * h) (hcard : Fintype.card ν < Fintype.card π) :
    ∃ c, c ≠ 0 ∧ ∃ w, z *ᵥ c = D₀.map φ *ᵥ w := by
  classical
  obtain ⟨a, b, hab⟩ := exists_eq_mul_add_mul (E.map (lift k k G 1)) (D₀.map (lift k k G 1))
    ((fromRows D₁ Λ).map (lift k k G 1)) fun y hy => haug y
      (funext fun i => congrFun hy (Sum.inl i)) (funext fun i => congrFun hy (Sum.inr i))
  let M := E - D₀ * a.map (algebraMap k (MonoidAlgebra k G))
    - b.map (algebraMap k (MonoidAlgebra k G)) * fromRows D₁ Λ
  have hM : M.map (lift k k G 1) = 0 := by
    simp only [M, Matrix.map_sub _ (fun x y => map_sub (lift k k G 1) x y), Matrix.map_mul,
      map_algebraMap_map_lift]
    rw [hab]
    abel
  have hN : Injective ((1 - M).map φ).mulVec := by
    refine mulVec_injective_of_map_eq_one hS hφ hden (1 - M) ?_
    rw [Matrix.map_sub _ fun x y => map_sub _ x y, hM, sub_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  let T₀ : (ι → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (D₀.map φ)
  let T₁ : (κ → K) →ₗ[Kᵐᵒᵖ] (μ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (D₁.map φ)
  let TE : (κ → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (E.map φ)
  let TΛ : (κ → K) →ₗ[Kᵐᵒᵖ] (ν → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (Λ.map φ)
  let W := LinearMap.range T₀
  let Z := LinearMap.ker T₁ ⊓ W.comap (TE - LinearMap.id)
  let TΛZ := TΛ.domRestrict Z
  -- the cocycles killed by `Λ` are no more than the coboundaries
  have hker : Module.finrank Kᵐᵒᵖ (LinearMap.ker TΛZ) ≤ Module.finrank Kᵐᵒᵖ W := by
    have hmem : ∀ x : LinearMap.ker TΛZ, ((1 - M).map φ) *ᵥ (x.1.1) ∈ W := by
      rintro ⟨⟨x, hx1, hx2⟩, hx3⟩
      have hx1' : D₁.map φ *ᵥ x = 0 := hx1
      have hx3' : Λ.map φ *ᵥ x = 0 := hx3
      obtain ⟨w, hw⟩ := hx2
      have hw' : D₀.map φ *ᵥ w = E.map φ *ᵥ x - x := hw
      refine ⟨(a.map (algebraMap k (MonoidAlgebra k G))).map φ *ᵥ x - w, ?_⟩
      change D₀.map φ *ᵥ _ = _
      simp only [M, Matrix.map_sub _ (fun x y => map_sub φ x y), Matrix.map_mul, sub_mulVec,
        ← mulVec_mulVec, Matrix.map_one _ (map_zero φ) (map_one φ), one_mulVec, fromRows_map,
        fromRows_mulVec, hx1', hx3', mulVec_sub, hw']
      simp [Sum.elim_zero_zero]
      abel
    let N : LinearMap.ker TΛZ →ₗ[Kᵐᵒᵖ] W :=
      ((Matrix.mulVecBilin K Kᵐᵒᵖ ((1 - M).map φ)).comp
        (Z.subtype.comp (LinearMap.ker TΛZ).subtype)).codRestrict W hmem
    refine LinearMap.finrank_le_finrank_of_injective (f := N) fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (hN (congrArg Subtype.val hxy)))
  by_contra hne
  have hcol : ∀ c, z *ᵥ c ∈ Z := fun c => by
    refine ⟨?_, ⟨h *ᵥ c, ?_⟩⟩
    · change D₁.map φ *ᵥ (z *ᵥ c) = 0
      rw [mulVec_mulVec, hz, zero_mulVec]
    · change D₀.map φ *ᵥ (h *ᵥ c) = E.map φ *ᵥ (z *ᵥ c) - z *ᵥ c
      rw [mulVec_mulVec, mulVec_mulVec, hfix, add_mulVec, add_sub_cancel_left]
  have hWZ : ∀ x ∈ W, x ∈ Z := by
    rintro _ ⟨w, rfl⟩
    refine ⟨?_, ⟨(E₀.map φ) *ᵥ w - w, ?_⟩⟩
    · change D₁.map φ *ᵥ (D₀.map φ *ᵥ w) = 0
      rw [mulVec_mulVec, ← Matrix.map_mul, hD]
      simp
    · change D₀.map φ *ᵥ _ = E.map φ *ᵥ (D₀.map φ *ᵥ w) - D₀.map φ *ᵥ w
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hE]
  let Tz : (π → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ z
  let Ψ : (π → K) × W →ₗ[Kᵐᵒᵖ] Z :=
    (Tz.comp (LinearMap.fst _ _ _) + W.subtype.comp (LinearMap.snd _ _ _)).codRestrict Z
      fun x => by exact add_mem (hcol x.1) (hWZ x.2.1 x.2.2)
  have hΨ : Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun x hcw => by
    obtain ⟨c, w⟩ := x
    have h0 : z *ᵥ c + w.1 = 0 := congrArg Subtype.val hcw
    have hc : c = 0 := by
      by_contra hc
      obtain ⟨u, hu⟩ := W.neg_mem w.2
      exact hne ⟨c, hc, u, (eq_neg_of_add_eq_zero_left h0).trans hu.symm⟩
    subst hc
    simpa using h0
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := TΛZ.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range TΛZ)
  have hK : Module.finrank Kᵐᵒᵖ K = 1 :=
    (MulOpposite.opLinearEquiv Kᵐᵒᵖ (M := K)).finrank_eq.trans (Module.finrank_self _)
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, hK, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h1 h3
  omega

/-- If, after augmentation, the functionals `Λ` detect the image of `E` in the cohomology at the
middle of `D₀` and `D₁`, then more cocycles fixed by `E` than functionals satisfy a relation with
coefficients on the right in `k[G]` modulo coboundaries. -/
theorem exists_groupAlgebra_dependence (hS : AugmentationInjective k G) (hG : HasFolnerSets G)
    (hφ : Injective φ) (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r)
    {D₀ : Matrix κ ι (MonoidAlgebra k G)} {D₁ : Matrix μ κ (MonoidAlgebra k G)}
    {Λ : Matrix ν κ (MonoidAlgebra k G)} {E : Matrix κ κ (MonoidAlgebra k G)}
    {E₀ : Matrix ι ι (MonoidAlgebra k G)} (hD : D₁ * D₀ = 0) (hE : E * D₀ = D₀ * E₀)
    (haug : ∀ x, D₁.map (lift k k G 1) *ᵥ x = 0 → Λ.map (lift k k G 1) *ᵥ x = 0 →
      ∃ w, E.map (lift k k G 1) *ᵥ x = D₀.map (lift k k G 1) *ᵥ w)
    {z : Matrix κ π (MonoidAlgebra k G)} (hz : D₁ * z = 0) {h : Matrix ι π (MonoidAlgebra k G)}
    (hfix : E * z = z + D₀ * h) (hcard : Fintype.card ν < Fintype.card π) :
    ∃ c, c ≠ 0 ∧ ∃ w, z *ᵥ c = D₀ *ᵥ w := by
  obtain ⟨c, hc, w, hcw⟩ := exists_fractions_dependence hS hφ hden hD hE haug (z := z.map φ)
    (h := h.map φ) (by rw [← Matrix.map_mul, hz]; simp)
    (by rw [← Matrix.map_mul, hfix, Matrix.map_add _ (fun x y => map_add φ x y), Matrix.map_mul])
    hcard
  obtain ⟨s, hs, c', w', hc', hcw'⟩ := exists_groupAlgebra_of_mulVec_eq hG hφ hden hcw
  refine ⟨c', fun h0 => hc (funext fun p => ?_), w', hcw'⟩
  have := hc' p
  rw [h0, Pi.zero_apply, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right ((map_ne_zero_iff φ hφ).2 hs)

/-- If, after augmentation, the functionals `Λ` are independent modulo the coboundaries of
functionals one degree up and the image of `E₁` vanishes there, then no combination over `K` of
their rows is a combination of the rows of `D₁`. -/
theorem eq_zero_of_rows_augmentation_independent (hS : AugmentationInjective k G)
    (hφ : Injective φ) (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r)
    {D₁ : Matrix μ κ (MonoidAlgebra k G)} {D₂ : Matrix ι μ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₁ : Matrix μ μ (MonoidAlgebra k G)}
    {Λ : Matrix ν κ (MonoidAlgebra k G)} {b : Matrix ν μ (MonoidAlgebra k G)}
    (hD : D₂ * D₁ = 0) (hE : E₁ * D₁ = D₁ * E) (hΛ : Λ * E = Λ + b * D₁)
    (haug : ∀ w c, w ᵥ* D₁.map (lift k k G 1) = c ᵥ* Λ.map (lift k k G 1) →
      c = 0 ∧ ∃ u, w ᵥ* E₁.map (lift k k G 1) = u ᵥ* D₂.map (lift k k G 1))
    {w : μ → K} {c : ν → K} (hwc : w ᵥ* D₁.map φ = c ᵥ* Λ.map φ) : c = 0 := by
  classical
  let T : Matrix (μ ⊕ ν) κ (MonoidAlgebra k G) := fromRows D₁ (-Λ)
  let E' : Matrix (μ ⊕ ν) (μ ⊕ ν) (MonoidAlgebra k G) := fromBlocks E₁ 0 (-b) 1
  let D' : Matrix ι (μ ⊕ ν) (MonoidAlgebra k G) := fromCols D₂ 0
  have hTE : E' * T = T * E := by
    simp only [T, E', fromBlocks_mul_fromRows, fromRows_mul, hE, Matrix.neg_mul, hΛ,
      Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.mul_neg, neg_zero, neg_add_rev]
  have hDT : D' * T = 0 := by
    simp [T, D', fromCols_mul_fromRows, hD]
  obtain ⟨a, b', hab⟩ := exists_eq_mul_add_mul (E'.map (lift k k G 1))ᵀ
    (D'.map (lift k k G 1))ᵀ (T.map (lift k k G 1))ᵀ fun y hy => by
    rw [mulVec_transpose] at hy
    have h1 : (y ∘ Sum.inl) ᵥ* D₁.map (lift k k G 1)
        = (y ∘ Sum.inr) ᵥ* Λ.map (lift k k G 1) := by
      rw [← sub_eq_zero, ← hy, fromRows_map, vecMul_fromRows,
        Matrix.map_neg _ (map_neg (lift k k G 1)), vecMul_neg, sub_eq_add_neg]
    obtain ⟨hc, u, hu⟩ := haug _ _ h1
    refine ⟨u, ?_⟩
    rw [mulVec_transpose, mulVec_transpose]
    simp only [E', D', fromBlocks_map, fromCols_map, vecMul_fromBlocks, vecMul_fromCols]
    rw [hc, hu]
    simp
  replace hab := congrArg transpose hab
  simp only [transpose_transpose, transpose_add, transpose_mul] at hab
  let M := E' - (aᵀ).map (algebraMap k (MonoidAlgebra k G)) * D'
    - T * (b'ᵀ).map (algebraMap k (MonoidAlgebra k G))
  have hM : M.map (lift k k G 1) = 0 := by
    simp only [M, Matrix.map_sub _ (fun x y => map_sub (lift k k G 1) x y), Matrix.map_mul,
      map_algebraMap_map_lift]
    rw [hab]
    abel
  have hN : ∀ y, y ᵥ* (1 - M).map φ = 0 → y = 0 := by
    refine vecMul_injective_of_map_eq_one hS hφ hden (1 - M) ?_
    rw [Matrix.map_sub _ fun x y => map_sub _ x y, hM, sub_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hMu : ∀ u, u ᵥ* T.map φ = 0 → u ᵥ* M.map φ = u ᵥ* E'.map φ
      - (u ᵥ* ((aᵀ).map (algebraMap k (MonoidAlgebra k G))).map φ) ᵥ* D'.map φ := fun u hu => by
    simp only [M, Matrix.map_sub _ (fun x y => map_sub φ x y), vecMul_sub, Matrix.map_mul,
      ← vecMul_vecMul, hu, zero_vecMul, sub_zero]
  let TM : (μ ⊕ ν → K) →ₗ[K] (μ ⊕ ν → K) := Matrix.vecMulLinear (M.map φ)
  let TT : (μ ⊕ ν → K) →ₗ[K] (κ → K) := Matrix.vecMulLinear (T.map φ)
  have hle := le_of_forall_sub_mem (Z := LinearMap.ker TT)
    (W := LinearMap.ker (LinearMap.funLeft K K (Sum.inr : ν → μ ⊕ ν))) TM
    ((injective_iff_map_eq_zero _).2 fun y hy => hN y <| by
      simpa [TM, Matrix.map_sub _ (fun x y => map_sub φ x y), vecMul_sub] using hy)
    (fun u hu => by
      have hu' : u ᵥ* T.map φ = 0 := hu
      change (u ᵥ* M.map φ) ᵥ* T.map φ = 0
      rw [hMu u hu', sub_vecMul, vecMul_vecMul, ← Matrix.map_mul, hTE, Matrix.map_mul,
        ← vecMul_vecMul, hu', zero_vecMul, vecMul_vecMul, ← Matrix.map_mul, hDT]
      simp)
    fun u hu => by
      rw [LinearMap.mem_ker]
      funext p
      change u (Sum.inr p) - (u ᵥ* M.map φ) (Sum.inr p) = 0
      rw [hMu u hu]
      simp [E', D', fromBlocks_map, vecMul_fromBlocks, fromCols_map, vecMul_fromCols]
  have hmem : Sum.elim w c ∈ LinearMap.ker TT := by
    change Sum.elim w c ᵥ* T.map φ = 0
    simp [T, fromRows_map, Matrix.map_neg _ (map_neg φ), vecMul_neg, hwc]
  exact funext fun p => congrFun (hle hmem) p

/-- If, after augmentation, the functionals `Λ` are independent modulo the coboundaries of
functionals one degree up and the image of `E₁` vanishes there, then their rows stay independent
on the cocycles over `k[G]`. -/
theorem eq_zero_of_vanish_on_cocycles (hS : AugmentationInjective k G) (hG : HasFolnerSets G)
    (hφ : Injective φ) (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r)
    {D₁ : Matrix μ κ (MonoidAlgebra k G)} {D₂ : Matrix ι μ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₁ : Matrix μ μ (MonoidAlgebra k G)}
    {Λ : Matrix ν κ (MonoidAlgebra k G)} {b : Matrix ν μ (MonoidAlgebra k G)}
    (hD : D₂ * D₁ = 0) (hE : E₁ * D₁ = D₁ * E) (hΛ : Λ * E = Λ + b * D₁)
    (haug : ∀ w c, w ᵥ* D₁.map (lift k k G 1) = c ᵥ* Λ.map (lift k k G 1) →
      c = 0 ∧ ∃ u, w ᵥ* E₁.map (lift k k G 1) = u ᵥ* D₂.map (lift k k G 1))
    {c : ν → MonoidAlgebra k G} (hc : ∀ x, D₁ *ᵥ x = 0 → (c ᵥ* Λ) ⬝ᵥ x = 0) : c = 0 := by
  obtain ⟨w, hw⟩ := exists_vecMul_eq_of_forall (D₁.map φ) (φ ∘ (c ᵥ* Λ)) fun x hx => by
    obtain ⟨s, hs, hsx⟩ := exists_common_right_denominator hG hφ hden Finset.univ x
    choose t ht using fun i => hsx i (Finset.mem_univ i)
    have hDt : D₁ *ᵥ t = 0 := funext fun i => hφ <| by
      have h1 : ∑ j, φ (D₁ i j) * x j = 0 := congrFun hx i
      simp only [mulVec, dotProduct, map_sum, map_mul, ← ht, ← mul_assoc, ← Finset.sum_mul,
        Pi.zero_apply, map_zero]
      rw [h1, zero_mul]
    have h2 := congrArg φ (hc t hDt)
    simp only [dotProduct, map_sum, map_mul, ← ht, ← mul_assoc, ← Finset.sum_mul, map_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right ((map_ne_zero_iff φ hφ).2 hs)
  have hc0 := eq_zero_of_rows_augmentation_independent hS hφ hden hD hE hΛ haug (c := φ ∘ c)
    (hw.trans (funext fun j => by simp [vecMul, dotProduct]))
  exact funext fun i => hφ ((congrFun hc0 i).trans (map_zero φ).symm)

/-- If, after augmentation, the functional `Λ` detects the image of `E`, and on coboundaries it is
the multiple of the functional `e` by a nonzero `r`, where `e` takes the value `1` on a cochain `u`
with augmented coboundary zero, then a cocycle fixed by `E` is a coboundary over `k[G]` up to a
nonzero factor on the right. -/
theorem exists_mul_eq_coboundary_of_loop (hS : AugmentationInjective k G) (hG : HasFolnerSets G)
    (hφ : Injective φ) (hden : ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r)
    {D₀ : Matrix κ ι (MonoidAlgebra k G)} {D₁ : Matrix μ κ (MonoidAlgebra k G)}
    {E : Matrix κ κ (MonoidAlgebra k G)} {E₀ : Matrix ι ι (MonoidAlgebra k G)}
    {Λ q : κ → MonoidAlgebra k G} {b : μ → MonoidAlgebra k G} {e u : ι → MonoidAlgebra k G}
    {r : MonoidAlgebra k G} (hr : r ≠ 0) (hD : D₁ * D₀ = 0) (hE : E * D₀ = D₀ * E₀)
    (hΛD : ∀ i, (Λ ᵥ* D₀) i = r * e i) (heu : e ⬝ᵥ u = 1)
    (hu : D₀.map (lift k k G 1) *ᵥ (fun i => lift k k G 1 (u i)) = 0)
    (hΛE : ∀ j, (Λ ᵥ* E) j = Λ j + r * q j + (b ᵥ* D₁) j)
    (haug : ∀ x, D₁.map (lift k k G 1) *ᵥ x = 0 → (fun i => lift k k G 1 (Λ i)) ⬝ᵥ x = 0 →
      ∃ w, E.map (lift k k G 1) *ᵥ x = D₀.map (lift k k G 1) *ᵥ w)
    {z : κ → MonoidAlgebra k G} (hz : D₁ *ᵥ z = 0) {h : ι → MonoidAlgebra k G}
    (hfix : E *ᵥ z = z + D₀ *ᵥ h) :
    ∃ s ≠ 0, ∃ w, (fun i => z i * s) = D₀ *ᵥ w := by
  classical
  let L : Matrix Unit κ (MonoidAlgebra k G) := replicateRow Unit Λ
  obtain ⟨a, b', hab⟩ := exists_eq_mul_add_mul (E.map (lift k k G 1)) (D₀.map (lift k k G 1))
    ((fromRows D₁ L).map (lift k k G 1)) fun y hy => haug y
      (funext fun i => congrFun hy (Sum.inl i)) (congrFun hy (Sum.inr ()))
  let a' := a.map (algebraMap k (MonoidAlgebra k G))
  let A : Matrix ι κ (MonoidAlgebra k G) := a' - vecMulVec u (e ᵥ* a')
  have heA : e ᵥ* A = 0 := by
    simp only [A, vecMul_sub, vecMul_vecMulVec, heu]
    simp
  let M := E - D₀ * (A + vecMulVec u q)
    - b'.map (algebraMap k (MonoidAlgebra k G)) * fromRows D₁ L
  have hM : M.map (lift k k G 1) = 0 := by
    have h1 : ∀ v : κ → MonoidAlgebra k G, (D₀ * vecMulVec u v).map (lift k k G 1) = 0 := by
      intro v
      rw [mul_vecMulVec]
      refine Matrix.ext fun i j => ?_
      have h0 := congrFun hu i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h0
      simp [vecMulVec_apply, mulVec, dotProduct, map_sum, h0]
    simp only [M, A, Matrix.mul_add, Matrix.mul_sub,
      Matrix.map_sub _ (fun x y => map_sub (lift k k G 1) x y),
      Matrix.map_add _ (fun x y => map_add (lift k k G 1) x y), h1, Matrix.map_mul, a',
      map_algebraMap_map_lift]
    rw [hab]
    abel
  let T₀ : (ι → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (D₀.map φ)
  let T₁ : (κ → K) →ₗ[Kᵐᵒᵖ] (μ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (D₁.map φ)
  let TE : (κ → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (E.map φ)
  let TL : (κ → K) →ₗ[Kᵐᵒᵖ] (Unit → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (L.map φ)
  let TM : (κ → K) →ₗ[Kᵐᵒᵖ] (κ → K) := Matrix.mulVecBilin K Kᵐᵒᵖ (M.map φ)
  let W := LinearMap.range T₀
  let Z := LinearMap.ker T₁ ⊓ LinearMap.ker TL ⊓ W.comap (TE - LinearMap.id)
  have hΛD' : ∀ w : ι → K, (φ ∘ Λ) ⬝ᵥ (D₀.map φ *ᵥ w) = φ r * ((φ ∘ e) ⬝ᵥ w) := fun w => by
    rw [dotProduct_mulVec, show (φ ∘ Λ) ᵥ* D₀.map φ = fun i => φ r * φ (e i) from funext fun i => by
      rw [← map_mul, ← hΛD i]
      simp [vecMul, dotProduct]]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  -- the correction `M` moves the kernel of `Λ` inside itself
  have hMz : ∀ x ∈ Z, x - TM x ∈ W ∧ x - TM x ∈ LinearMap.ker TL := by
    rintro x ⟨⟨hx1, hx2⟩, w, hw⟩
    have hx1' : D₁.map φ *ᵥ x = 0 := hx1
    have hx2' : L.map φ *ᵥ x = 0 := hx2
    have hx3 : (φ ∘ Λ) ⬝ᵥ x = 0 := congrFun hx2' ()
    have hw' : D₀.map φ *ᵥ w = E.map φ *ᵥ x - x := hw
    have hEx : (φ ∘ Λ) ⬝ᵥ (E.map φ *ᵥ x) = φ r * ((φ ∘ q) ⬝ᵥ x) := by
      rw [dotProduct_mulVec,
        show (φ ∘ Λ) ᵥ* E.map φ = fun j => φ (Λ j) + φ r * φ (q j) + φ ((b ᵥ* D₁) j) from
          funext fun j => by
            rw [← map_mul, ← map_add, ← map_add, ← hΛE j]
            simp [vecMul, dotProduct]]
      have hb : (fun j => φ ((b ᵥ* D₁) j)) ⬝ᵥ x = 0 := by
        rw [show (fun j => φ ((b ᵥ* D₁) j)) = (φ ∘ b) ᵥ* D₁.map φ from funext fun j => by
          simp [vecMul, dotProduct], ← dotProduct_mulVec, hx1', dotProduct_zero]
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Function.comp_apply] at hb hx3 ⊢
      rw [hb, hx3, zero_add, add_zero, Finset.mul_sum]
      simp [mul_assoc]
    have hval : x - TM x = x - E.map φ *ᵥ x
        + D₀.map φ *ᵥ ((A + vecMulVec u q).map φ *ᵥ x) := by
      change x - M.map φ *ᵥ x = _
      simp only [M, Matrix.map_sub _ (fun x y => map_sub φ x y), Matrix.map_mul, sub_mulVec,
        ← mulVec_mulVec, fromRows_map, fromRows_mulVec, hx1', hx2']
      simp [Sum.elim_zero_zero]
      abel
    refine ⟨⟨(A + vecMulVec u q).map φ *ᵥ x - w, ?_⟩, ?_⟩
    · change D₀.map φ *ᵥ _ = _
      rw [hval, mulVec_sub, hw']
      abel
    · refine funext fun _ => ?_
      change (φ ∘ Λ) ⬝ᵥ (x - TM x) = 0
      rw [hval, dotProduct_add, dotProduct_sub, hx3, hEx, hΛD', dotProduct_mulVec,
        show (φ ∘ e) ᵥ* (A + vecMulVec u q).map φ = φ ∘ q from funext fun j => by
          have h1 : (e ᵥ* (A + vecMulVec u q)) j = q j := by
            rw [vecMul_add, heA, vecMul_vecMulVec, heu]
            simp
          rw [Function.comp_apply, ← h1]
          simp [vecMul, dotProduct]]
      abel
  have hWZ : ∀ x ∈ W, x ∈ LinearMap.ker TL → x ∈ Z := by
    rintro _ ⟨w, rfl⟩ hx
    refine ⟨⟨?_, hx⟩, ⟨E₀.map φ *ᵥ w - w, ?_⟩⟩
    · change D₁.map φ *ᵥ (D₀.map φ *ᵥ w) = 0
      rw [mulVec_mulVec, ← Matrix.map_mul, hD]
      simp
    · change D₀.map φ *ᵥ _ = E.map φ *ᵥ (D₀.map φ *ᵥ w) - D₀.map φ *ᵥ w
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hE]
  have hinj : Injective (LinearMap.id - TM : (κ → K) →ₗ[Kᵐᵒᵖ] (κ → K)) := by
    have h1 := mulVec_injective_of_map_eq_one hS hφ hden (1 - M) <| by
      rw [Matrix.map_sub _ fun x y => map_sub _ x y, hM, sub_zero,
        Matrix.map_one _ (map_zero _) (map_one _)]
    refine fun x y hxy => h1 ?_
    simpa [TM, Matrix.map_sub _ (fun x y => map_sub φ x y), sub_mulVec] using hxy
  have hle : Z ≤ W := le_of_forall_sub_mem TM hinj (fun x hx => by
    obtain ⟨h1, h2⟩ := hMz x hx
    have := sub_mem hx (hWZ _ h1 h2)
    rwa [sub_sub_cancel] at this) fun x hx => (hMz x hx).1
  -- subtract a coboundary to put `z` in the kernel of `Λ`
  let s : K := (φ r)⁻¹ * ((φ ∘ Λ) ⬝ᵥ (φ ∘ z))
  let y : κ → K := (φ ∘ z) - D₀.map φ *ᵥ fun i => φ (u i) * s
  have hy : y ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change D₁.map φ *ᵥ y = 0
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, hD,
        show D₁.map φ *ᵥ (φ ∘ z) = φ ∘ (D₁ *ᵥ z) from (funext (φ.map_mulVec D₁ z)).symm, hz]
      ext i
      simp
    · refine funext fun _ => ?_
      change (φ ∘ Λ) ⬝ᵥ y = 0
      rw [dotProduct_sub, hΛD',
        show (φ ∘ e) ⬝ᵥ (fun i => φ (u i) * s) = s by
          simp only [dotProduct, Function.comp_apply, ← mul_assoc, ← map_mul, ← Finset.sum_mul,
            ← map_sum]
          rw [show ∑ i, e i * u i = 1 from heu, map_one, one_mul]]
      rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero_iff φ hφ).2 hr), one_mul, sub_self]
    · refine ⟨(φ ∘ h) - E₀.map φ *ᵥ (fun i => φ (u i) * s) + fun i => φ (u i) * s, ?_⟩
      change D₀.map φ *ᵥ _ = E.map φ *ᵥ y - y
      have hEz : E.map φ *ᵥ (φ ∘ z) = φ ∘ z + D₀.map φ *ᵥ (φ ∘ h) := by
        rw [show E.map φ *ᵥ (φ ∘ z) = φ ∘ (E *ᵥ z) from (funext (φ.map_mulVec E z)).symm, hfix,
          show D₀.map φ *ᵥ (φ ∘ h) = φ ∘ (D₀ *ᵥ h) from (funext (φ.map_mulVec D₀ h)).symm]
        ext i
        simp
      rw [mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, ← hE, Matrix.map_mul,
        ← mulVec_mulVec, mulVec_sub, hEz]
      simp only [y]
      abel
  obtain ⟨w, hw⟩ := hle hy
  have hw' : D₀.map φ *ᵥ w = y := hw
  have hzK : (replicateCol Unit z).map φ *ᵥ (fun _ => (1 : K))
      = D₀.map φ *ᵥ (w + fun i => φ (u i) * s) := by
    rw [mulVec_add, hw', sub_add_cancel]
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨t, ht, c', w', hc', hcw'⟩ := exists_groupAlgebra_of_mulVec_eq hG hφ hden hzK
  refine ⟨c' (), fun h0 => ht (hφ ?_), w', ?_⟩
  · rw [map_zero, ← one_mul (φ t), hc' (), h0, map_zero]
  · rw [← hcw']
    ext i
    simp [mulVec, dotProduct]

end Fractions

end FarTopology.Rho
