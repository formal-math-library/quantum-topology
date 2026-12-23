/-
Integrals over products of two and three moduli spaces.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingIntegrals
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.ProductPush
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integrals over pairs and triples

A functional on the cohomology of a product which on cross products is the product of two
functionals vanishing off their degrees vanishes off the sum of the degrees, and pairs perfectly
if the two do.  So the products of two and of three stable spaces of Deligne–Mumford data have
integrals with perfect pairings, and linear push-forwards into them exist.

## Main definitions

* `StableMappingClass.Recon.leftTripleIntegral`, `StableMappingClass.Recon.rightTripleIntegral`:
  integration over `(A × B) × C` and `A × (B × C)`.

## Main results

* `pairIntegral_of_ne`, `pairIntegral_of_odd_space`: degrees.
* `eq_zero_of_pairIntegral_mul`, `exists_linearPush_pair`: duality.
* `apply_mul_comm`, `IsPushforward.apply_mul_left`: graded commutation under a functional and
  the adjunction with the push-forward on the right.
* `leftTripleIntegral_pairClass`, `rightTripleIntegral_pairClass`: values on cross products.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

section Functional

variable {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
  {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
  {Q : ComplexCohomology (X × Y) →ₗ[ℂ] ℂ}

/-- A functional of two factors vanishes off the sum of their degrees. -/
theorem apply_eq_zero_of_isPureDegree
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ k))
    (hQ : ∀ u w, Q (pairClass u w) = I u * J w) {k₁ k₂ : ℕ}
    (hI : ∀ k, k ≠ k₁ → ∀ y, IsPureDegree k y → I y = 0)
    (hJ : ∀ k, k ≠ k₂ → ∀ y, IsPureDegree k y → J y = 0) {k : ℕ} (hk : k ≠ k₁ + k₂)
    {x : ComplexCohomology (X × Y)} (hx : IsPureDegree k x) : Q x = 0 := by
  suffices ∀ z, Q (degreePart _ k z) = 0 by
    have h := this x
    rwa [hx.degreePart_eq, if_pos rfl] at h
  intro z
  induction mem_span_pairClass hX z using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, p, q, ha, hb, rfl⟩ := hz
    have hp : IsPureDegree (p + q) (pairClass a b) := (ha.pullback _).mul (hb.pullback _)
    rw [hp.degreePart_eq]
    split_ifs with h
    · rw [hQ]
      by_cases hp₁ : p = k₁
      · rw [hJ q (by omega) b hb, mul_zero]
      · rw [hI p hp₁ a ha, zero_mul]
    · exact map_zero _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul t y _ hy => rw [map_smul, map_smul, hy, smul_zero]

/-- **Two perfect pairings give a perfect pairing of the product.** -/
theorem eq_zero_of_apply_mul
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ k))
    (hQ : ∀ u w, Q (pairClass u w) = I u * J w)
    (hJ : ∀ k, Odd k → ∀ y, IsPureDegree k y → J y = 0)
    (hI : ∀ a, (∀ c, I (a * c) = 0) → a = 0) (hJ' : ∀ a, (∀ c, J (a * c) = 0) → a = 0)
    {b : ComplexCohomology (X × Y)} (hb : ∀ c, Q (b * c) = 0) : b = 0 := by
  let B := Module.Free.chooseBasis ℂ (ComplexCohomology X)
  obtain ⟨f, rfl⟩ : ∃ f, b = Finsupp.sum f fun i y => pairClass (B i) y := by
    clear hb
    induction mem_span_pairClass hX b using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, y, -, -, -, -, rfl⟩ := hz
      refine ⟨(B.repr a).mapRange (fun t => t • y) (zero_smul ℂ y), ?_⟩
      rw [Finsupp.sum_mapRange_index (fun i => by simp [pairClass])]
      conv_lhs => rw [← B.linearCombination_repr a]
      simp only [pairClass, Finsupp.linearCombination_apply, map_finsuppSum, map_smul,
        Finsupp.sum_mul, smul_mul_assoc, mul_smul_comm]
    | zero => exact ⟨0, Finsupp.sum_zero_index.symm⟩
    | add x z _ _ hx hz =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨f', rfl⟩ := hz
      exact ⟨f + f', (Finsupp.sum_add_index' (fun i => by simp [pairClass])
        fun i => pairClass_add_right (B i)).symm⟩
    | smul t x _ hx =>
      obtain ⟨f, rfl⟩ := hx
      refine ⟨t • f, ?_⟩
      rw [Finsupp.sum_smul_index' (fun i => by simp [pairClass]), Finsupp.smul_sum]
      simp only [pairClass_smul_right]
  suffices ∀ i, f i = 0 by
    rw [show f = 0 from Finsupp.ext this, Finsupp.sum_zero_index]
  intro i
  refine hJ' _ fun d => ?_
  obtain ⟨s, hs⟩ := exists_sum_degreePart d
  rw [hs, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hz : (Finsupp.sum f fun i y => J (y * degreePart Y q d) • B i) = 0 := by
    refine hI _ fun c => ?_
    obtain ⟨t, ht⟩ := exists_sum_degreePart c
    rw [ht, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h := hb (pairClass (degreePart X p c) (degreePart Y q d))
    simp only [Finsupp.sum_mul, map_finsuppSum] at h
    simp only [Finsupp.sum_mul, map_finsuppSum, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [apply_pairClass_mul hQ hJ _ _ (isPureDegree_degreePart p c)
      (isPureDegree_degreePart q d), ← Finsupp.mul_sum] at h
    simpa only [mul_comm (J _)] using
      (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have h := congrArg (fun x => B.repr x i) hz
  simp only [map_finsuppSum, map_smul, Module.Basis.repr_self, map_zero, Finsupp.zero_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] at h
  rw [Finsupp.sum, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun hi => by
    simp [Finsupp.notMem_support_iff.1 hi])] at h
  simpa using h

/-- The product of two spaces with finite dimensional cohomology has such cohomology. -/
theorem finiteDimensional_complexCohomology_prod [FiniteDimensional ℂ (ComplexCohomology X)]
    [FiniteDimensional ℂ (ComplexCohomology Y)]
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ k)) :
    FiniteDimensional ℂ (ComplexCohomology (X × Y)) := by
  let F := TensorProduct.lift (LinearMap.mk₂ ℂ (fun (a : ComplexCohomology X)
    (b : ComplexCohomology Y) => pairClass a b) pairClass_add_left pairClass_smul_left
    pairClass_add_right pairClass_smul_right)
  refine Module.Finite.of_surjective F (LinearMap.range_eq_top.1 (eq_top_iff.2 fun x _ => ?_))
  refine Submodule.span_le.2 ?_ (mem_span_pairClass hX x)
  rintro _ ⟨a, b, -, -, -, -, rfl⟩
  exact ⟨a ⊗ₜ[ℂ] b, TensorProduct.lift.tmul a b⟩

/-- **Linear push-forwards exist** into a space with finite dimensional cohomology and a perfect
pairing. -/
theorem exists_linearPush_of_perfect [FiniteDimensional ℂ (ComplexCohomology Y)]
    (hJ : ∀ a, (∀ c, J (a * c) = 0) → a = 0) (f : C(X, Y)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ∃ P : ComplexCohomology X →ₗ[ℂ] ComplexCohomology Y,
      ∀ y, IsPushforward f I J y (P y) := by
  let D : ComplexCohomology Y →ₗ[ℂ] Module.Dual ℂ (ComplexCohomology Y) :=
    (LinearMap.mul ℂ (ComplexCohomology Y)).compr₂ J
  have hD : Function.Injective D := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun a ha =>
    hJ a fun c => LinearMap.congr_fun ha c)
  let E := LinearEquiv.ofBijective D
    ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hD⟩
  refine ⟨E.symm.toLinearMap.comp (((LinearMap.mul ℂ (ComplexCohomology X)).compr₂ I).compl₂
    (ComplexCohomology.pullback f).toLinearMap), fun y γ => ?_⟩
  exact LinearMap.congr_fun (E.apply_symm_apply _) γ

end Functional

/-- A functional which kills the odd degrees commutes pure classes up to the sign of the degree. -/
theorem apply_mul_comm {W : Type 1} [TopologicalSpace W] (K : ComplexCohomology W →ₗ[ℂ] ℂ)
    (hK : ∀ k, Odd k → ∀ x, IsPureDegree k x → K x = 0) {p : ℕ} {x : ComplexCohomology W}
    (hx : IsPureDegree p x) (y : ComplexCohomology W) :
    K (x * y) = (-1 : ℂ) ^ p * K (y * x) := by
  obtain ⟨t, ht⟩ := exists_sum_degreePart y
  rw [ht, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hy := isPureDegree_degreePart q y
  rcases Nat.even_or_odd (p + q) with he | ho
  · rw [mul_comm_of_isPureDegree hx hy, map_smul, smul_eq_mul]
    congr 1
    rcases Nat.even_or_odd p with hp | hp
    · rw [hp.neg_one_pow, (hp.mul_right q).neg_one_pow]
    · rw [hp.neg_one_pow, (hp.mul (Nat.even_add'.1 he |>.1 hp)).neg_one_pow]
  · rw [hK _ ho _ (hx.mul hy), hK _ (Nat.add_comm p q ▸ ho) _ (hy.mul hx), mul_zero]

/-- **Push-forwards from the left**, for functionals which kill the odd degrees. -/
theorem IsPushforward.apply_mul_left {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    (hI : ∀ k, Odd k → ∀ x, IsPureDegree k x → I x = 0)
    (hJ : ∀ k, Odd k → ∀ x, IsPureDegree k x → J x = 0) {a : ComplexCohomology X}
    {b : ComplexCohomology Y} (h : IsPushforward f I J a b) (γ : ComplexCohomology Y) :
    J (γ * b) = I (ComplexCohomology.pullback f γ * a) := by
  obtain ⟨s, hs⟩ := exists_sum_degreePart γ
  rw [hs, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := isPureDegree_degreePart p γ
  rw [apply_mul_comm J hJ hp, apply_mul_comm I hI (hp.pullback f), h]

section Moduli

variable {M : ModuliIntersectionData.{1}}

/-- The cohomology of a stable space is finite dimensional. -/
theorem finiteDimensional_complexCohomology_space (hM : M.IsDeligneMumford) {g n : ℕ}
    (hs : 2 < 2 * g + n) : FiniteDimensional ℂ (ComplexCohomology (M.space g n)) := by
  have hfin := finiteDimensional_cohomology_space hM hs
  let d := 3 * g + n - 3
  let F : (∀ p : Fin (2 * d + 1), singularCohomologyB ℂ (M.space g n) ℂ p) →ₗ[ℂ]
      ComplexCohomology (M.space g n) :=
    ∑ p : Fin (2 * d + 1), (ComplexCohomology.of (p : ℕ)).comp (LinearMap.proj p)
  refine Module.Finite.of_surjective F fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero F⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add F u v⟩
  | of k a =>
    by_cases hk : k < 2 * d + 1
    · refine ⟨Pi.single ⟨k, hk⟩ a, ?_⟩
      simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun p _ hp => by rw [Pi.single_eq_of_ne hp, map_zero])
        (by simp), Pi.single_eq_same, ← DirectSum.lof_eq_of ℂ]
    · obtain rfl : a = 0 := by
        by_cases hd : 3 * g + n - 3 = 0
        · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
          have := subsingleton_space_zero_three hM
          have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
            (X := M.space 0 3) (show k ≠ 0 by omega)
          exact Subsingleton.elim _ _
        · obtain ⟨hT, hC, weight, chart, h, -⟩ := exists_isOrbifoldAtlas_space hM hs hd
          exact h.eq_zero_of_degree_lt hd (by omega) a
      exact ⟨0, by simp⟩

/-- The integral of a stable space kills the other degrees. -/
theorem integral_eq_zero_of_ne (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n) :
    ∀ k, k ≠ 2 * (3 * g + n - 3) → ∀ y, IsPureDegree k y → M.integral g n y = 0 :=
  fun _ hk _ hy => (integralFacts_of_isDeligneMumford hM).eq_zero hs hy hk

variable (hM : M.IsDeligneMumford) {g₁ n₁ g₂ n₂ g₃ n₃ : ℕ}
include hM

/-- **The integral over a pair kills the other degrees.** -/
theorem pairIntegral_of_ne (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂) {k : ℕ}
    (hk : k ≠ 2 * (3 * g₁ + n₁ - 3) + 2 * (3 * g₂ + n₂ - 3))
    {x : ComplexCohomology (M.space g₁ n₁ × M.space g₂ n₂)} (hx : IsPureDegree k x) :
    pairIntegral M g₁ n₁ g₂ n₂ x = 0 :=
  apply_eq_zero_of_isPureDegree (finiteDimensional_cohomology_space hM h₁)
    (pairIntegral_cross hM g₁ n₁ g₂ n₂) (integral_eq_zero_of_ne hM h₁)
    (integral_eq_zero_of_ne hM h₂) hk hx

omit hM in
/-- **The integral over a pair kills odd degrees**, as a field of the gluing calculus. -/
theorem pairIntegral_of_odd_space (hM : M.IsDeligneMumford) :
    ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ →
    ∀ q, Odd q → ∀ x, IsPureDegree q x → pairIntegral M g₁ n₁ g₂ n₂ x = 0 :=
  fun _ _ _ _ h₁ h₂ _ hq _ hx => pairIntegral_of_ne hM h₁ h₂
    (fun h => Nat.not_odd_iff_even.2 (h ▸ (even_two_mul _).add (even_two_mul _)) hq) hx

/-- **The pairing of a pair is perfect.** -/
theorem eq_zero_of_pairIntegral_mul (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂)
    {b : ComplexCohomology (M.space g₁ n₁ × M.space g₂ n₂)}
    (hb : ∀ c, pairIntegral M g₁ n₁ g₂ n₂ (b * c) = 0) : b = 0 :=
  eq_zero_of_apply_mul (finiteDimensional_cohomology_space hM h₁)
    (pairIntegral_cross hM g₁ n₁ g₂ n₂)
    (fun _ hk y hy => integral_eq_zero_of_ne hM h₂ _
      (fun h => Nat.not_odd_iff_even.2 (h ▸ even_two_mul _) hk) y hy)
    (fun _ => eq_zero_of_integral_mul hM h₁) (fun _ => eq_zero_of_integral_mul hM h₂) hb

/-- The cohomology of a pair is finite dimensional. -/
theorem finiteDimensional_complexCohomology_pair (h₁ : 2 < 2 * g₁ + n₁)
    (h₂ : 2 < 2 * g₂ + n₂) :
    FiniteDimensional ℂ (ComplexCohomology (M.space g₁ n₁ × M.space g₂ n₂)) :=
  have := finiteDimensional_complexCohomology_space hM h₁
  have := finiteDimensional_complexCohomology_space hM h₂
  finiteDimensional_complexCohomology_prod (finiteDimensional_cohomology_space hM h₁)

/-- The degrees of a pair are finite dimensional. -/
theorem finiteDimensional_cohomology_pair (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂)
    (k : ℕ) :
    FiniteDimensional ℂ (singularCohomologyB ℂ (M.space g₁ n₁ × M.space g₂ n₂) ℂ k) :=
  have := finiteDimensional_complexCohomology_pair hM h₁ h₂
  Module.Finite.of_surjective (DirectSum.component ℂ ℕ _ k) fun a =>
    ⟨DirectSum.lof ℂ ℕ _ k a, DirectSum.component.lof_self ℂ k a⟩

/-- **Linear push-forwards exist into a pair.** -/
theorem exists_linearPush_pair (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂) {X : Type 1}
    [TopologicalSpace X] (f : C(X, M.space g₁ n₁ × M.space g₂ n₂))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ∃ P : ComplexCohomology X →ₗ[ℂ] ComplexCohomology (M.space g₁ n₁ × M.space g₂ n₂),
      ∀ y, IsPushforward f I (pairIntegral M g₁ n₁ g₂ n₂) y (P y) :=
  have := finiteDimensional_complexCohomology_pair hM h₁ h₂
  exists_linearPush_of_perfect (fun _ => eq_zero_of_pairIntegral_mul hM h₁ h₂) f I

variable (M) in
omit hM in
/-- Integration over `(A × B) × C`, read from that over the family of three. -/
def leftTripleIntegral (g₁ n₁ g₂ n₂ g₃ n₃ : ℕ) :
    ComplexCohomology ((M.space g₁ n₁ × M.space g₂ n₂) × M.space g₃ n₃) →ₗ[ℂ] ℂ :=
  (M.productIntegral ![g₁, g₂, g₃] ![n₁, n₂, n₃]).comp
    (ComplexCohomology.pullback
      (⟨fun x => ((x 0, x 1), x 2),
        ((continuous_apply _).prodMk (continuous_apply _)).prodMk (continuous_apply _)⟩ :
        C(∀ i : Fin 3, M.space (![g₁, g₂, g₃] i) (![n₁, n₂, n₃] i),
          (M.space g₁ n₁ × M.space g₂ n₂) × M.space g₃ n₃))).toLinearMap

variable (M) in
omit hM in
/-- Integration over `A × (B × C)`, read from that over the family of three. -/
def rightTripleIntegral (g₁ n₁ g₂ n₂ g₃ n₃ : ℕ) :
    ComplexCohomology (M.space g₁ n₁ × (M.space g₂ n₂ × M.space g₃ n₃)) →ₗ[ℂ] ℂ :=
  (M.productIntegral ![g₁, g₂, g₃] ![n₁, n₂, n₃]).comp
    (ComplexCohomology.pullback
      (⟨fun x => (x 0, (x 1, x 2)),
        (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))⟩ :
        C(∀ i : Fin 3, M.space (![g₁, g₂, g₃] i) (![n₁, n₂, n₃] i),
          M.space g₁ n₁ × (M.space g₂ n₂ × M.space g₃ n₃)))).toLinearMap

/-- **Integration over a triple on cross products**, the pair first. -/
theorem leftTripleIntegral_pairClass (h₁ : 2 < 2 * g₁ + n₁)
    (u : ComplexCohomology (M.space g₁ n₁ × M.space g₂ n₂))
    (c : ComplexCohomology (M.space g₃ n₃)) :
    leftTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃ (pairClass u c) =
      pairIntegral M g₁ n₁ g₂ n₂ u * M.integral g₃ n₃ c := by
  induction mem_span_pairClass (finiteDimensional_cohomology_space hM h₁) u
    using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, -, -, -, -, rfl⟩ := hu
    let f : ∀ i : Fin 3, ComplexCohomology (M.space (![g₁, g₂, g₃] i) (![n₁, n₂, n₃] i)) :=
      Fin.cons a (Fin.cons b (Fin.cons c fun i => i.elim0))
    have h := (integralFacts_of_isDeligneMumford hM).integrates 3 ![g₁, g₂, g₃] ![n₁, n₂, n₃] f
    rw [Fin.prod_univ_three] at h
    rw [show pairIntegral M g₁ n₁ g₂ n₂ (pairClass a b) = M.integral g₁ n₁ a * M.integral g₂ n₂ b
      from pairIntegral_cross hM g₁ n₁ g₂ n₂ a b]
    refine Eq.trans ?_ h
    simp only [leftTripleIntegral, LinearMap.comp_apply, AlgHom.toLinearMap_apply, pairClass,
      map_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
      singularCohomologyRingMap_map]
    rfl
  | zero => simp [pairClass]
  | add y z _ _ hy hz => simp only [pairClass_add_left, map_add, hy, hz, add_mul]
  | smul t y _ hy => simp only [pairClass_smul_left, map_smul, hy, smul_eq_mul, mul_assoc]

/-- **Integration over a triple on cross products**, the pair last. -/
theorem rightTripleIntegral_pairClass (h₂ : 2 < 2 * g₂ + n₂)
    (a : ComplexCohomology (M.space g₁ n₁))
    (u : ComplexCohomology (M.space g₂ n₂ × M.space g₃ n₃)) :
    rightTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃ (pairClass a u) =
      M.integral g₁ n₁ a * pairIntegral M g₂ n₂ g₃ n₃ u := by
  induction mem_span_pairClass (finiteDimensional_cohomology_space hM h₂) u
    using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b, c, -, -, -, -, rfl⟩ := hu
    let f : ∀ i : Fin 3, ComplexCohomology (M.space (![g₁, g₂, g₃] i) (![n₁, n₂, n₃] i)) :=
      Fin.cons a (Fin.cons b (Fin.cons c fun i => i.elim0))
    have h := (integralFacts_of_isDeligneMumford hM).integrates 3 ![g₁, g₂, g₃] ![n₁, n₂, n₃] f
    rw [Fin.prod_univ_three] at h
    rw [show pairIntegral M g₂ n₂ g₃ n₃ (pairClass b c) = M.integral g₂ n₂ b * M.integral g₃ n₃ c
      from pairIntegral_cross hM g₂ n₂ g₃ n₃ b c, ← mul_assoc]
    refine Eq.trans ?_ h
    simp only [rightTripleIntegral, LinearMap.comp_apply, AlgHom.toLinearMap_apply, pairClass,
      map_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      singularCohomologyRingMap_map]
    rfl
  | zero => simp [pairClass]
  | add y z _ _ hy hz => simp only [pairClass_add_right, map_add, hy, hz, mul_add]
  | smul t y _ hy => simp only [pairClass_smul_right, map_smul, hy, smul_eq_mul]; ring

end Moduli

end StableMappingClass.Recon
