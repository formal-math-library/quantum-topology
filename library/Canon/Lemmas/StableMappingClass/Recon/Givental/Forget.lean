/-
Push-forward of monomials by forgetting a third point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Givental.Coefficient
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# Forgetting a third point, on coefficients

For the map forgetting the third point of `M(G, 3)` the coefficient of `ψ₁^k` of the
push-forward of a monomial of degree `k + 1` is one for `ψ₁^(k+1)` and `ψ₁^kψ₂`, is the number
`κ₀` for `ψ₁^kψ₃` and `κ₁ψ₁^k`, and is zero for the others and for two or more classes `κ`.

## Main definitions

* `StableMappingClass.Recon.IsForgetMap M h P`: a linear map giving the push-forwards.

## Main results

* `exists_isForgetMap`: there is one.
* `IsStableCoefficient.apply_push_psiClass_pow`, `IsStableCoefficient.apply_push_kappa_one`,
  `IsStableCoefficient.apply_push_kappaSpan`: the coefficients.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- A linear map giving the push-forward along forgetting the last point. -/
def IsForgetMap (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n)
    (P : ComplexCohomology (M.space g (n + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n)) : Prop :=
  ∀ x, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) x (P x)

variable (H : IntersectionFacts M)
  (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)

include H in
/-- Push-forwards along forgetting one point are unique. -/
theorem IntersectionFacts.forget_unique {g n : ℕ} (h : 2 < 2 * g + n)
    {α : ComplexCohomology (M.space g (n + 1))} {β β' : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    (hβ' : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β') : β = β' :=
  IsPushforward.unique (H.eq_zero_of_integral_mul g n h) hβ hβ'

include H hpush in
/-- **Push-forward by forgetting is a linear map.** -/
theorem exists_isForgetMap {g n : ℕ} (h : 2 < 2 * g + n) :
    ∃ P, IsForgetMap M h P := by
  choose β hβ using hpush g n h
  exact ⟨{ toFun := β
           map_add' := fun x y => H.forget_unique h (hβ (x + y)) (IsPushforward.add (hβ x) (hβ y))
           map_smul' := fun c x => H.forget_unique h (hβ (c • x))
             (IsPushforward.smul c (hβ x)) }, hβ⟩

variable {g n : ℕ} {h : 2 < 2 * g + n}
  {P : ComplexCohomology (M.space g (n + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n)}

include H

/-- The projection formula. -/
theorem IsForgetMap.apply_mul_pullback (hP : IsForgetMap M h P)
    (x : ComplexCohomology (M.space g (n + 1))) (y : ComplexCohomology (M.space g n)) :
    P (x * ComplexCohomology.pullback (M.forget h) y) = P x * y :=
  H.forget_unique h (hP _) (IsPushforward.projection (hP x) y)

/-- The push-forward of one is zero. -/
theorem IsForgetMap.apply_one (hP : IsForgetMap M h P) : P 1 = 0 := by
  refine H.forget_unique h (hP 1) fun γ => ?_
  rw [zero_mul, map_zero, one_mul]
  induction γ using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ← ha, ← hb, add_zero]
  | of k a =>
    have ha : IsPureDegree k (DirectSum.of (singularCohomologyB ℂ (M.space g n) ℂ) k a) := ⟨a, rfl⟩
    by_cases hk : k = 2 * (3 * g + (n + 1) - 3)
    · have hz : (DirectSum.of (singularCohomologyB ℂ (M.space g n) ℂ) k a :
          ComplexCohomology (M.space g n)) = 0 := by
        refine H.eq_zero_of_integral_mul g n h _ fun y => ?_
        induction y using DirectSum.induction_on with
        | zero => simp
        | add u w hu hw => simp only [mul_add, map_add, hu, hw, add_zero]
        | of l b => exact H.eq_zero h (ha.mul ⟨b, rfl⟩) (by omega)
      rw [hz, map_zero, map_zero]
    · exact (H.eq_zero (by omega) (ha.pullback _) hk).symm

/-- A product with the class of a section pushes to the restriction to the section. -/
theorem IsForgetMap.apply_mul_sectionClass (hG : ForgetFacts M) {m : ℕ}
    {hm : 2 < 2 * g + (m + 1)}
    {P : ComplexCohomology (M.space g (m + 2)) →ₗ[ℂ] ComplexCohomology (M.space g (m + 1))}
    (hP : IsForgetMap M hm P) (i : Fin (m + 1)) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (x : ComplexCohomology (M.space g (m + 2))) :
    P (x * D) = ComplexCohomology.pullback (sectionMap M i pt) x := by
  have hDd : IsPureDegree 2 D := by
    refine ⟨M.psi i.castSucc - singularCohomologyB.map ℂ ℂ 2 (M.forget hm) (M.psi i), ?_⟩
    rw [map_sub,
      show ComplexCohomology.of 2 (singularCohomologyB.map ℂ ℂ 2 (M.forget hm) (M.psi i)) =
      ComplexCohomology.pullback (M.forget hm) (M.psiClass i) from
        (singularCohomologyRingMap_of ℂ _ _ _).symm]
    exact eq_sub_of_add_eq' (hG.psiClass_castSucc g m hm i pt D hD).symm
  rw [← ((isEvenClass_of_isPureDegree even_two hDd).commute x).eq]
  exact H.forget_unique hm (hP _)
    (isPushforward_mul_section (hG.forget_sectionMap g m hm i pt) hD x)

omit H

variable {G : ℕ} {hG2 : 2 < 2 * G + 2} {z : ℂ} {N : ℕ}
  {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ} (hφ : IsStableCoefficient M G z N φ)
  {Q : ComplexCohomology (M.space G (2 + 1)) →ₗ[ℂ] ComplexCohomology (M.space G 2)}
  (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (pt : M.space 0 3)

/-- The span of the `ψ₃^e p^*y` with `e ≥ i`. -/
def lastSpan (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n) (i : ℕ) :
    Submodule ℂ (ComplexCohomology (M.space g (n + 1))) :=
  Submodule.span ℂ {x | ∃ e y, i ≤ e ∧
    x = M.psiClass (Fin.last n) ^ e * ComplexCohomology.pullback (M.forget h) y}

/-- A power of the new class lies in its span. -/
theorem pow_mem_lastSpan (M : ModuliIntersectionData.{1}) {g n : ℕ} (h : 2 < 2 * g + n) {i e : ℕ}
    (hie : i ≤ e) : M.psiClass (Fin.last n) ^ e ∈ lastSpan M h i :=
  Submodule.subset_span ⟨e, 1, hie, by rw [map_one, mul_one]⟩

include hM hF hG H pt hpush

omit hpush in
/-- Against the new class the other cotangent classes come from below. -/
theorem mul_psiClass_mem_lastSpan {i : ℕ} (hi : 1 ≤ i) (a : Fin (n + 1))
    {x : ComplexCohomology (M.space g (n + 1))} (hx : x ∈ lastSpan M h i) :
    x * M.psiClass a ∈ lastSpan M h i := by
  have := H.subsingleton_zero_three
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  | mem w hw =>
    obtain ⟨e, y, he, rfl⟩ := hw
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    have hc := commute_psiClass M (g := g) (Fin.last n)
    refine Fin.lastCases ?_ (fun b => ?_) a
    · refine Submodule.subset_span ⟨e + 1 + 1, y, by omega, ?_⟩
      rw [mul_assoc, ← (hc _).eq, ← mul_assoc, ← pow_succ]
    · refine Submodule.subset_span ⟨e + 1, M.psiClass b * y, he, ?_⟩
      rw [mul_assoc, ← (commute_psiClass M b.castSucc _).eq, map_mul, ← mul_assoc, ← mul_assoc,
        pow_succ, mul_assoc _ (M.psiClass (Fin.last n)) (M.psiClass b.castSucc),
        mul_assoc _ (M.psiClass (Fin.last n)) (ComplexCohomology.pullback (M.forget h) _),
        (hc (M.psiClass b.castSucc)).eq,
        psiClass_castSucc_mul_last hM hF hG pt H.eq_zero_of_integral_mul h b, ← (hc _).eq]

/-- Against the new class the classes `κ` come from below. -/
theorem mul_kappaClass_mem_lastSpan {i : ℕ} (j : ℕ)
    {x : ComplexCohomology (M.space g (n + 1))} (hx : x ∈ lastSpan M h i) :
    x * kappaClass M j g (n + 1) ∈ lastSpan M h i := by
  have := H.subsingleton_zero_three
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  | mem w hw =>
    obtain ⟨e, y, he, rfl⟩ := hw
    rw [show kappaClass M j g (n + 1) =
      ComplexCohomology.pullback (M.forget h) (kappaClass M j g n) +
      M.psiClass (Fin.last n) ^ j by
      rw [pullback_forget_kappaClass hM hF hG pt h hpush H.eq_zero_of_integral_mul, sub_add_cancel],
      mul_add]
    refine add_mem (Submodule.subset_span ⟨e, y * kappaClass M j g n, he, ?_⟩)
      (Submodule.subset_span ⟨e + j, y, by omega, ?_⟩)
    · rw [map_mul, mul_assoc]
    · rw [mul_assoc, ← ((commute_psiClass M (Fin.last n) _).pow_left j).eq, ← mul_assoc, pow_add]

omit hM hF hG pt

include hφ

/-- Two powers of the new class push to classes without coefficient. -/
theorem IsStableCoefficient.apply_push_lastSpan (hQ : IsForgetMap M hG2 Q) {k : ℕ} (hk : k ≤ N)
    {x : ComplexCohomology (M.space G (2 + 1))} (hx : x ∈ lastSpan M hG2 2) : φ k 0 (Q x) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add u w _ _ hu hw => rw [map_add, map_add, hu, hw, add_zero]
  | smul c u _ hu => rw [map_smul, map_smul, hu, smul_zero]
  | mem w hw =>
    obtain ⟨e, y, he, rfl⟩ := hw
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    rw [hQ.apply_mul_pullback H, H.forget_unique hG2 (hQ _)
      (isPushforward_kappaClass M hG2 (hpush G 2 hG2 _))]
    exact hφ.kappa_mul k 0 (by omega) e (by omega) y

include hM hF hG pt

/-- **Monomials in the cotangent classes.** -/
theorem IsStableCoefficient.apply_push_psiClass_pow (hQ : IsForgetMap M hG2 Q) {k : ℕ}
    (hk : k ≤ N) (a b c : ℕ) (habc : a + b + c = k + 1) :
    φ k 0 (Q (M.psiClass (0 : Fin (2 + 1)) ^ a * M.psiClass (1 : Fin (2 + 1)) ^ b *
      M.psiClass (2 : Fin (2 + 1)) ^ c)) =
      if c = 0 ∧ b ≤ 1 then 1 else if c = 1 ∧ b = 0 then z else 0 := by
  have := H.subsingleton_zero_three
  have e2 : (2 : Fin (2 + 1)) = Fin.last 2 := rfl
  set p := ComplexCohomology.pullback (M.forget hG2)
  have hdesc : ∀ (i : Fin 2) (d : ℕ) (x : ComplexCohomology (M.space G (2 + 1))),
      M.psiClass i.castSucc ^ d * (x * M.psiClass (Fin.last 2)) =
        p (M.psiClass i ^ d) * (x * M.psiClass (Fin.last 2)) := fun i d x => by
    induction d generalizing x with
    | zero => simp [p]
    | succ d ih =>
      have h1 := psiClass_castSucc_mul_last hM hF hG pt H.eq_zero_of_integral_mul hG2 i
      rw [pow_succ, mul_assoc, ← mul_assoc (M.psiClass i.castSucc),
        (commute_psiClass M i.castSucc x).eq, mul_assoc x, h1, ← mul_assoc x, ih, pow_succ, map_mul]
      rw [mul_assoc (p (M.psiClass i ^ d)), ← mul_assoc (p (M.psiClass i)),
        ((isEvenClass_of_isPureDegree even_two (IsPureDegree.pullback (M.forget hG2)
          (⟨_, rfl⟩ : IsPureDegree 2 (M.psiClass i)))).commute x).eq]
  rcases c with _ | c
  · rw [pow_zero, mul_one]
    rcases b with _ | b
    · rw [pow_zero, mul_one, if_pos ⟨rfl, zero_le_one⟩]
      obtain rfl : a = k + 1 := by omega
      obtain ⟨D, hD, -⟩ := exists_sectionClass hM (g := G) (m := 1) hG2 (0 : Fin 2) pt
      have hz := (psiClass_mul_eq_zero hF hG2 (H.eq_zero_of_integral_mul G (1 + 2) (by omega))
        (0 : Fin 2) pt hD).1
      have hψ : M.psiClass (0 : Fin (2 + 1)) = p (M.psiClass (0 : Fin 2)) + D :=
        hG.psiClass_castSucc G 1 hG2 (0 : Fin 2) pt D hD
      have hpow : ∀ d, M.psiClass (0 : Fin (2 + 1)) ^ (d + 1) =
          p (M.psiClass (0 : Fin 2) ^ d) * M.psiClass (0 : Fin (2 + 1)) := fun d => by
        induction d with
        | zero => simp [p]
        | succ d ih =>
          rw [pow_succ, ih, mul_assoc]
          conv_lhs => rw [show M.psiClass (0 : Fin (2 + 1)) * M.psiClass (0 : Fin (2 + 1)) =
            (p (M.psiClass (0 : Fin 2)) + D) * M.psiClass (0 : Fin (2 + 1)) by rw [← hψ]]
          rw [add_mul, ← (commute_psiClass M (0 : Fin (2 + 1)) D).eq,
            show M.psiClass (0 : Fin (2 + 1)) * D = 0 from hz, add_zero, ← mul_assoc, ← map_mul,
            ← pow_succ]
      rw [hpow k, hψ, mul_add, ← map_mul, ← pow_succ, map_add Q, map_add (φ k 0),
        show Q (p (M.psiClass (0 : Fin 2) ^ (k + 1))) = 0 by
          rw [← one_mul (p _), hQ.apply_mul_pullback H, hQ.apply_one H, zero_mul],
        map_zero, zero_add, hQ.apply_mul_sectionClass H hG (0 : Fin 2) pt hD]
      simp only [p]
      rw [singularCohomologyRingMap_map, hG.forget_sectionMap G 1 hG2, singularCohomologyRingMap_id,
        AlgHom.id_apply, ← mul_one (M.psiClass (0 : Fin 2) ^ k),
        ← pow_zero (M.psiClass (1 : Fin 2)),
        hφ.apply_psiClass_pow k 0 k 0 (by omega), if_pos ⟨rfl, rfl⟩]
    · -- the second point
      obtain ⟨D, hD, -⟩ := exists_sectionClass hM (g := G) (m := 1) hG2 (1 : Fin 2) pt
      have hψ : M.psiClass (1 : Fin (2 + 1)) = p (M.psiClass (1 : Fin 2)) + D :=
        hG.psiClass_castSucc G 1 hG2 (1 : Fin 2) pt D hD
      have hs0 := pullback_sectionMap_psiClass_of_ne hF (g := G) (m := 1) hG2
        (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide) pt
      have hs1 := pullback_sectionMap_psiClass_self hF (g := G) (m := 1) hG2 (1 : Fin 2) pt
      set x := M.psiClass (0 : Fin (2 + 1)) ^ a * M.psiClass (1 : Fin (2 + 1)) ^ b with hx
      rw [show M.psiClass (0 : Fin (2 + 1)) ^ a * M.psiClass (1 : Fin (2 + 1)) ^ (b + 1) =
          x * p (M.psiClass (1 : Fin 2)) + x * D by
        rw [← mul_add, ← hψ, hx, pow_succ, mul_assoc], map_add Q, map_add (φ k 0),
        hQ.apply_mul_pullback H, ← (commute_psiClass M (1 : Fin 2) (Q x)).eq,
        hφ.psi_one_mul_eq_zero k hk, zero_add, hQ.apply_mul_sectionClass H hG (1 : Fin 2) pt hD,
        hx, map_mul, map_pow, map_pow,
        show ComplexCohomology.pullback (sectionMap M (g := G) (1 : Fin 2) pt)
          (M.psiClass (0 : Fin (2 + 1))) = M.psiClass (0 : Fin 2) from hs0,
        show ComplexCohomology.pullback (sectionMap M (g := G) (1 : Fin 2) pt)
          (M.psiClass (1 : Fin (2 + 1))) = 0 from hs1]
      rcases b with _ | b
      · rw [if_pos ⟨rfl, le_refl 1⟩, pow_zero, mul_one, ← mul_one (M.psiClass (0 : Fin 2) ^ a),
          ← pow_zero (M.psiClass (1 : Fin 2)), hφ.apply_psiClass_pow a 0 k 0 (by omega),
          if_pos ⟨by omega, rfl⟩]
      · rw [zero_pow (Nat.succ_ne_zero b), mul_zero, map_zero, if_neg (by omega), if_neg (by omega)]
  · have hx : M.psiClass (0 : Fin (2 + 1)) ^ a * M.psiClass (1 : Fin (2 + 1)) ^ b *
        M.psiClass (2 : Fin (2 + 1)) ^ (c + 1) = M.psiClass (Fin.last 2) ^ (c + 1) *
          p (M.psiClass (0 : Fin 2) ^ a * M.psiClass (1 : Fin 2) ^ b) := by
      rw [e2, mul_assoc, pow_succ,
        show M.psiClass (1 : Fin (2 + 1)) = M.psiClass (1 : Fin 2).castSucc from rfl,
        show M.psiClass (0 : Fin (2 + 1)) = M.psiClass (0 : Fin 2).castSucc from rfl,
        hdesc 1 b (M.psiClass (Fin.last 2) ^ c), ← mul_assoc (p (M.psiClass (1 : Fin 2) ^ b)),
        hdesc 0 a, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc _ (M.psiClass (Fin.last 2) ^ c),
        ← pow_succ]
      exact (((commute_psiClass M (Fin.last 2) _).pow_left (c + 1)).eq).symm
    rw [hx, hQ.apply_mul_pullback H, H.forget_unique hG2 (hQ _)
      (isPushforward_kappaClass M hG2 (hpush G 2 hG2 _))]
    rcases c with _ | c
    · rw [hφ.kappa_zero_mul k 0 (by omega), hφ.apply_psiClass_pow a b k 0 (by omega)]
      by_cases hb : b = 0
      · rw [if_pos ⟨by omega, hb.symm⟩, if_neg (by omega), if_pos ⟨rfl, hb⟩, mul_one]
      · rw [if_neg (by omega), mul_zero, if_neg (by omega), if_neg (by omega)]
    · rw [hφ.kappa_mul k 0 (by omega) (c + 1) (Nat.succ_pos c), if_neg (by omega),
        if_neg (by omega)]

/-- A class `κ` above is the one below and a power of the new cotangent class. -/
theorem IsStableCoefficient.apply_push_kappaClass_mul (hQ : IsForgetMap M hG2 Q) {k : ℕ}
    (hk : k ≤ N) {j : ℕ} (hj : 1 ≤ j) (x : ComplexCohomology (M.space G (2 + 1))) :
    φ k 0 (Q (kappaClass M j G (2 + 1) * x)) = φ k 0 (Q (M.psiClass (Fin.last 2) ^ j * x)) := by
  have := H.subsingleton_zero_three
  have hc : Commute (ComplexCohomology.pullback (M.forget hG2) (kappaClass M j G 2)) x := by
    have hd := (isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul j G 2).pullback
      (M.forget hG2)
    obtain ⟨b, hb⟩ := hd
    rw [hb, ComplexCohomology.of, DirectSum.lof_eq_of]
    exact commute_of_even ℂ (even_two_mul j) b x
  rw [show kappaClass M j G (2 + 1) =
      ComplexCohomology.pullback (M.forget hG2) (kappaClass M j G 2) +
        M.psiClass (Fin.last 2) ^ j by
      rw [pullback_forget_kappaClass hM hF hG pt hG2 hpush H.eq_zero_of_integral_mul,
        sub_add_cancel],
    add_mul, map_add, map_add, add_eq_right, hc.eq, hQ.apply_mul_pullback H,
    ← (commute_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul (j := j) (Q x)).eq]
  exact hφ.kappa_mul k 0 (by omega) j hj _

/-- **One class `κ₁`.** -/
theorem IsStableCoefficient.apply_push_kappa_one (hQ : IsForgetMap M hG2 Q) {k : ℕ}
    (hk : k ≤ N) (a b c : ℕ) (habc : a + b + c = k) :
    φ k 0 (Q (kappaClass M 1 G (2 + 1) * (M.psiClass (0 : Fin (2 + 1)) ^ a *
      M.psiClass (1 : Fin (2 + 1)) ^ b * M.psiClass (2 : Fin (2 + 1)) ^ c))) =
      if b = 0 ∧ c = 0 then z else 0 := by
  rw [hφ.apply_push_kappaClass_mul H hpush hM hF hG pt hQ hk le_rfl, pow_one,
    ← (((commute_psiClass M (Fin.last 2) _))).symm.eq, mul_assoc,
    show M.psiClass (2 : Fin (2 + 1)) ^ c * M.psiClass (Fin.last 2) =
      M.psiClass (2 : Fin (2 + 1)) ^ (c + 1) from
      (pow_succ _ _).symm,
    hφ.apply_push_psiClass_pow H hpush hM hF hG pt hQ hk a b (c + 1) (by omega), if_neg (by omega)]
  exact if_congr (by omega) rfl rfl

omit hφ in
/-- A span of powers of the new class absorbs classes `κ` and monomials. -/
theorem mul_mem_lastSpan {i : ℕ} (hi : 1 ≤ i) (l : List ℕ) (a b c : ℕ)
    {x : ComplexCohomology (M.space G (2 + 1))} (hx : x ∈ lastSpan M hG2 i) :
    x * ((l.map fun j => kappaClass M j G (2 + 1)).prod * (M.psiClass (0 : Fin (2 + 1)) ^ a *
      M.psiClass (1 : Fin (2 + 1)) ^ b * M.psiClass (2 : Fin (2 + 1)) ^ c)) ∈ lastSpan M hG2 i := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul, ← mul_assoc, ← mul_assoc]
    have hpow : ∀ (s : Fin (2 + 1)) (d : ℕ) {y}, y ∈ lastSpan M hG2 i →
        y * M.psiClass s ^ d ∈ lastSpan M hG2 i := fun s d => by
      induction d with
      | zero => intro y hy; rwa [pow_zero, mul_one]
      | succ d ih =>
        intro y hy
        rw [pow_succ, ← mul_assoc]
        exact mul_psiClass_mem_lastSpan H hM hF hG pt hi s (ih hy)
    exact hpow _ c (hpow _ b (hpow _ a hx))
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc x]
    exact ih (mul_kappaClass_mem_lastSpan H hpush hM hF hG pt j hx)

/-- **Classes `κ` of total index at least two.** -/
theorem IsStableCoefficient.apply_push_kappaSpan (hQ : IsForgetMap M hG2 Q) {k : ℕ}
    (hk : k ≤ N) {d : ℕ} (hd : 2 ≤ d) (a b c : ℕ) {x : ComplexCohomology (M.space G (2 + 1))}
    (hx : x ∈ kappaSpan M G (2 + 1) d) :
    φ k 0 (Q (x * (M.psiClass (0 : Fin (2 + 1)) ^ a * M.psiClass (1 : Fin (2 + 1)) ^ b *
      M.psiClass (2 : Fin (2 + 1)) ^ c))) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, map_zero]
  | add u w _ _ hu hw => rw [add_mul, map_add, map_add, hu, hw, add_zero]
  | smul s u _ hu => rw [smul_mul_assoc, map_smul, map_smul, hu, smul_zero]
  | mem w hw =>
    obtain ⟨l, hl, hs, rfl⟩ := hw
    rcases l with _ | ⟨j, l⟩
    · simp at hs; omega
    have hj : 1 ≤ j := hl j List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_assoc,
      hφ.apply_push_kappaClass_mul H hpush hM hF hG pt hQ hk hj]
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · obtain rfl : j = 1 := by omega
      rcases l with _ | ⟨j', l⟩
      · simp at hs; omega
      have hj' : 1 ≤ j' := hl j' (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [pow_one, List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (M.psiClass (Fin.last 2)),
        (commute_psiClass M (Fin.last 2) _).eq, mul_assoc,
        hφ.apply_push_kappaClass_mul H hpush hM hF hG pt hQ hk hj', ← mul_assoc, ← pow_succ]
      exact hφ.apply_push_lastSpan H hpush hQ hk (mul_mem_lastSpan H hpush hM hF hG pt
        (by omega) l a b c (pow_mem_lastSpan M hG2 (by omega)))
    · exact hφ.apply_push_lastSpan H hpush hQ hk (mul_mem_lastSpan H hpush hM hF hG pt
        (by omega) l a b c (pow_mem_lastSpan M hG2 hj2))

end StableMappingClass.Recon
