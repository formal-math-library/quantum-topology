/-
Push-forwards of polynomials in the cotangent classes of the forgotten points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin

/-!
# Push-forwards along forgetting several points

For polynomials `W_1, …, W_m` let `ψW` be the product of the `ψ_{n+i} W_i(ψ_{n+i})`.  Forgetting
the points one at a time writes its push-forward to `M(g, n)` in the classes `κ`: the last factor
gives `κ(W_m)` or multiplies one of the others.

## Main definitions

* `StableMappingClass.Recon.kappaPoly M g n w`: `∑ w_j κ_j`.
* `StableMappingClass.Recon.markProduct M g n W`: the product `ψW`.
* `StableMappingClass.Recon.kappaPush M g n W`: its push-forward, by that recursion.

## Main results

* `isPushforward_markProduct`: it is the push-forward.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Polynomial

noncomputable section

namespace StableMappingClass.Recon

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Polynomials take equal values against a factor equalising the two arguments. -/
theorem aeval_mul_congr {a b c : R} (h : a * c = b * c) (hc : ∀ x : R, Commute c x)
    (q : ℂ[X]) : aeval a q * c = aeval b q * c := by
  have hk : ∀ k : ℕ, a ^ k * c = b ^ k * c := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, h, ← (hc b).eq, ← mul_assoc, ih, mul_assoc, (hc b).eq, ← mul_assoc,
        ← pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | monomial k t => rw [aeval_monomial, aeval_monomial, mul_assoc, hk, mul_assoc]

omit [Algebra ℂ R] in
/-- Products are equal against a factor equalising the factors. -/
theorem prod_ofFn_mul_congr {m : ℕ} {A B : Fin m → R} {c : R} (hc : ∀ x : R, Commute c x)
    (h : ∀ i, A i * c = B i * c) : (List.ofFn A).prod * c = (List.ofFn B).prod * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, mul_assoc]
    rw [ih fun i => h i.succ, ← (hc _).eq, ← mul_assoc, h 0, mul_assoc, (hc _).eq]

/-- A product of values at a central element is central. -/
theorem commute_aeval {a : R} (ha : ∀ x : R, Commute a x) (q : ℂ[X]) (x : R) :
    Commute (aeval a q) x := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial k t =>
    rw [aeval_monomial]
    exact Commute.mul_left (Algebra.commutes t x) ((ha x).pow_left k)

omit [Algebra ℂ R] in
/-- A product of central factors is central. -/
theorem commute_prod_ofFn {m : ℕ} {A : Fin m → R} (h : ∀ i x, Commute (A i) x) (x : R) :
    Commute (List.ofFn A).prod x :=
  Commute.list_prod_left _ _ fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact h i x

end Algebra

variable (M : ModuliIntersectionData.{1})

/-- `∑ w_j κ_j`. -/
def kappaPoly (g n : ℕ) : ℂ[X] →ₗ[ℂ] ComplexCohomology (M.space g n) :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton ℂ _ (kappaClass M j g n)

/-- The sum on a monomial. -/
theorem kappaPoly_monomial (g n j : ℕ) (t : ℂ) :
    kappaPoly M g n (monomial j t) = t • kappaClass M j g n := by
  simp [kappaPoly, Polynomial.lsum_apply]

/-- The product of the `ψ_{n+i} W_i(ψ_{n+i})`. -/
def markProduct (g n : ℕ) {m : ℕ} (W : Fin m → ℂ[X]) : ComplexCohomology (M.space g (n + m)) :=
  (List.ofFn fun i => aeval (M.psiClass (g := g) (Fin.natAdd n i)) (X * W i)).prod

/-- The push-forward of `markProduct`, by forgetting the points one at a time. -/
def kappaPush (g n : ℕ) : ∀ m, (Fin m → ℂ[X]) → ComplexCohomology (M.space g n)
  | 0, _ => 1
  | m + 1, W => kappaPush g n m (Fin.init W) * kappaPoly M g n (W (Fin.last m)) +
      ∑ i, kappaPush g n m (Function.update (Fin.init W) i (Fin.init W i * W (Fin.last m)))

variable {M}

/-- A polynomial in a cotangent class commutes with every class. -/
theorem commute_aeval_psiClass {g k : ℕ} (i : Fin k) (q : ℂ[X])
    (x : ComplexCohomology (M.space g k)) : Commute (aeval (M.psiClass (g := g) i) q) x :=
  commute_aeval (commute_psiClass M i) q x

/-- `markProduct` commutes with every class. -/
theorem commute_markProduct {g n m : ℕ} (W : Fin m → ℂ[X])
    (x : ComplexCohomology (M.space g (n + m))) : Commute (markProduct M g n W) x :=
  commute_prod_ofFn (fun _ y => commute_aeval_psiClass _ _ y) x

variable (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  [Subsingleton (M.space 0 3)] (pt : M.space 0 3)
  (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
    (∀ c, M.integral g n (a * c) = 0) → a = 0)

include hM hF hG pt hpair in
/-- Against the class at the new point a class is its pullback by forgetting. -/
theorem psiClass_castSucc_mul_last {g k : ℕ} (h : 2 < 2 * g + k) (i : Fin k) :
    M.psiClass (g := g) i.castSucc * M.psiClass (Fin.last k) =
      ComplexCohomology.pullback (M.forget h) (M.psiClass i) * M.psiClass (Fin.last k) := by
  obtain _ | k := k
  · exact i.elim0
  obtain ⟨D, hD, -⟩ := exists_sectionClass hM h i pt
  rw [hG.psiClass_castSucc g k h i pt D hD, add_mul, ← (commute_psiClass M _ D).eq,
    (psiClass_mul_eq_zero hF h (hpair g (k + 2) (by omega)) i pt hD).2, add_zero]

include hM hF hG pt hpair in
/-- **Splitting off the last factor.** -/
theorem markProduct_succ {g n m : ℕ} (h : 2 < 2 * g + (n + m)) (W : Fin (m + 1) → ℂ[X]) :
    markProduct M g n W = ComplexCohomology.pullback (M.forget h) (markProduct M g n (Fin.init W)) *
      aeval (M.psiClass (Fin.last (n + m))) (X * W (Fin.last m)) := by
  have hc := commute_psiClass M (g := g) (Fin.last (n + m))
  rw [markProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    markProduct, map_list_prod, List.map_ofFn, Fin.natAdd_last, map_mul (aeval _), aeval_X,
    ← mul_assoc, ← mul_assoc]
  congr 1
  refine prod_ofFn_mul_congr hc fun i => ?_
  rw [Function.comp_apply, ← aeval_algHom_apply, Fin.natAdd_castSucc]
  exact aeval_mul_congr (psiClass_castSucc_mul_last hM hF hG pt hpair h _) hc _

include hM hF hG pt hpair hpush in
/-- Pulling back `∑ w_j κ_j` by forgetting. -/
theorem pullback_forget_kappaPoly {g n : ℕ} (h : 2 < 2 * g + n) (w : ℂ[X]) :
    ComplexCohomology.pullback (M.forget h) (kappaPoly M g n w) =
      kappaPoly M g (n + 1) w - aeval (M.psiClass (Fin.last n)) w := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; abel
  | monomial j t =>
    rw [kappaPoly_monomial, kappaPoly_monomial, map_smul,
      pullback_forget_kappaClass hM hF hG pt h hpush hpair, aeval_monomial, smul_sub,
      Algebra.smul_def t (M.psiClass (Fin.last n) ^ j)]

include hM hF hG pt hpair hpush in
/-- **Multiplying by `κ` upstairs**: it is the `κ` below or joins one of the factors. -/
theorem markProduct_mul_kappaPoly {g n m : ℕ} (h : 2 < 2 * g + n) (W : Fin m → ℂ[X]) (w : ℂ[X]) :
    markProduct M g n W * kappaPoly M g (n + m) w =
      markProduct M g n W * ComplexCohomology.pullback (M.forgetMany h m) (kappaPoly M g n w) +
        ∑ i, markProduct M g n (Function.update W i (W i * w)) := by
  induction m with
  | zero => simp [forgetMany, singularCohomologyRingMap_id]
  | succ m ih =>
    have hm : 2 < 2 * g + (n + m) := by omega
    have hq := commute_aeval_psiClass (M := M) (g := g) (Fin.last (n + m))
    have e := congrArg (fun x => ComplexCohomology.pullback (M.forget hm) x *
      aeval (M.psiClass (Fin.last (n + m))) (X * W (Fin.last m))) (ih (Fin.init W))
    simp only [map_mul (ComplexCohomology.pullback (M.forget hm)),
      map_add (ComplexCohomology.pullback (M.forget hm)), map_sum, add_mul, Finset.sum_mul] at e
    change markProduct M g n W * kappaPoly M g (n + m + 1) w = _
    rw [show kappaPoly M g (n + m + 1) w = ComplexCohomology.pullback (M.forget hm)
        (kappaPoly M g (n + m) w) + aeval (M.psiClass (Fin.last (n + m))) w by
      rw [pullback_forget_kappaPoly hM hF hG pt hpush hpair hm, sub_add_cancel],
      mul_add, markProduct_succ hM hF hG pt hpair hm W, Fin.sum_univ_castSucc]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_assoc _ _ _)
    · rw [mul_assoc, (hq _ _).eq, ← mul_assoc, e]
      congr 1
      · rw [forgetMany, ← singularCohomologyRingMap_map, mul_assoc, mul_assoc, (hq _ _).eq]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [markProduct_succ hM hF hG pt hpair hm (Function.update W i.castSucc _),
          Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_lt_last i).ne']
        rfl
    · rw [markProduct_succ hM hF hG pt hpair hm (Function.update W (Fin.last m) _),
        Fin.init_update_last, Function.update_self, mul_assoc, ← map_mul, mul_assoc X]

include hM hF hG pt hpair hpush in
/-- **The push-forward of a product of polynomials in the new classes.** -/
theorem isPushforward_markProduct {g n : ℕ} (h : 2 < 2 * g + n) :
    ∀ (m : ℕ) (W : Fin m → ℂ[X]), IsPushforward (M.forgetMany h m) (M.integral g (n + m))
      (M.integral g n) (markProduct M g n W) (kappaPush M g n m W)
  | 0, W => fun c => by
    simp [kappaPush, markProduct, forgetMany, singularCohomologyRingMap_id]
  | m + 1, W => by
    have hm : 2 < 2 * g + (n + m) := by omega
    have hlast : IsPushforward (M.forget hm) (M.integral g (n + m + 1)) (M.integral g (n + m))
        (aeval (M.psiClass (Fin.last (n + m))) (X * W (Fin.last m)))
        (kappaPoly M g (n + m) (W (Fin.last m))) := by
      induction W (Fin.last m) using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [mul_add, map_add, map_add]
        exact IsPushforward.add hp hq
      | monomial j t =>
        rw [kappaPoly_monomial, X_mul_monomial, aeval_monomial, ← Algebra.smul_def]
        exact IsPushforward.smul t (isPushforward_kappaClass M hm (hpush g (n + m) hm _))
    have hp := IsPushforward.projection hlast (markProduct M g n (Fin.init W))
    rw [(commute_aeval_psiClass _ _ _).eq, ← markProduct_succ hM hF hG pt hpair hm W,
      ← (commute_markProduct _ _).eq,
      markProduct_mul_kappaPoly hM hF hG pt hpush hpair h] at hp
    refine IsPushforward.comp hp (IsPushforward.add ?_ (IsPushforward.sum fun i _ =>
      isPushforward_markProduct h m _))
    exact IsPushforward.projection (isPushforward_markProduct h m _) _

end StableMappingClass.Recon
