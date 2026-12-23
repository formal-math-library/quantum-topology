import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight

/-!
# The Poincaré–Birkhoff–Witt theorem for structure constants

Structure constants of a Lie algebra with an ordered basis give operators on the polynomial ring
in the basis that satisfy the brackets and multiply a monomial by one variable up to lower degree.
So a linear map into the enveloping algebra with the leading terms of the monomials is injective.

## Main definitions

* `Canon.StructureConstantsPBW.leftMul`: the operators.

## Main results

* `Canon.StructureConstantsPBW.leftMul_commutator`
* `Canon.StructureConstantsPBW.injective_of_leading`
-/

noncomputable section

namespace Canon.StructureConstantsPBW

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {β : Type*}

/-- The polynomials all of whose monomials have degree less than `n`. -/
def degreeBelow (R : Type*) [CommRing R] (β : Type*) (n : ℕ) : Submodule R (MvPolynomial β R) :=
  restrictSupport R {M | M.degree < n}

/-- A monomial of degree less than `n` lies below degree `n`. -/
theorem monomial_mem_degreeBelow {M : β →₀ ℕ} {n : ℕ} (h : M.degree < n) (r : R) :
    monomial M r ∈ degreeBelow R β n :=
  (mem_restrictSupport_iff R).2 fun _ hx ↦
    (Finset.mem_singleton.1 (support_monomial_subset hx)).symm ▸ h

/-- Being below a degree is monotone in the degree. -/
theorem degreeBelow_mono {m n : ℕ} (h : m ≤ n) : degreeBelow R β m ≤ degreeBelow R β n :=
  restrictSupport_mono R fun _ hM ↦ lt_of_lt_of_le hM h

/-- A linear map from polynomials with prescribed values on monomials. -/
def onMonomials {A : Type*} [AddCommGroup A] [Module R A] (g : (β →₀ ℕ) → A) :
    MvPolynomial β R →ₗ[R] A :=
  (basisMonomials β R).constr R g

/-- A map prescribed on monomials takes the prescribed value there. -/
@[simp]
theorem onMonomials_monomial {A : Type*} [AddCommGroup A] [Module R A] (g : (β →₀ ℕ) → A)
    (M : β →₀ ℕ) : onMonomials g (monomial M (1 : R)) = g M := by
  rw [onMonomials]
  simpa using (basisMonomials β R).constr_basis R g M

/-- A property of polynomials closed under linear combinations holds below a degree if it holds on
the monomials there. -/
theorem induction_degreeBelow {A : Type*} [AddCommGroup A] [Module R A]
    {f g : MvPolynomial β R →ₗ[R] A} {n : ℕ}
    (h : ∀ M : β →₀ ℕ, M.degree < n → f (monomial M 1) = g (monomial M 1))
    {p : MvPolynomial β R} (hp : p ∈ degreeBelow R β n) : f p = g p := by
  rw [p.as_sum, map_sum, map_sum]
  refine sum_congr rfl fun M hM ↦ ?_
  have e : monomial M (coeff M p) = coeff M p • monomial M (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h M ((mem_restrictSupport_iff R).1 hp hM)]

/-- A linear map sends polynomials of low degree into a submodule if it does so with monomials. -/
theorem apply_mem_of_degreeBelow {A : Type*} [AddCommGroup A] [Module R A]
    (f : MvPolynomial β R →ₗ[R] A) (W : Submodule R A) {n : ℕ}
    (h : ∀ M : β →₀ ℕ, M.degree < n → f (monomial M 1) ∈ W)
    {p : MvPolynomial β R} (hp : p ∈ degreeBelow R β n) : f p ∈ W := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun M hM ↦ ?_
  have e : monomial M (coeff M p) = coeff M p • monomial M (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact W.smul_mem _ (h M ((mem_restrictSupport_iff R).1 hp hM))

/-- A linear map whose values on monomials have, seen through `ψ`, the monomials as leading
terms is injective. -/
theorem injective_of_leading {A : Type*} [AddCommGroup A] [Module R A]
    (g : MvPolynomial β R →ₗ[R] A) (ψ : A →ₗ[R] MvPolynomial β R)
    (h : ∀ M, ψ (g (monomial M 1)) - monomial M 1 ∈ degreeBelow R β M.degree) :
    Function.Injective g := by
  classical
  refine (injective_iff_map_eq_zero g).2 fun p hp ↦ ?_
  by_contra hne
  obtain ⟨M, hM, hmax⟩ := exists_max_image p.support Finsupp.degree (support_nonempty.2 hne)
  have hmem : (ψ ∘ₗ g - LinearMap.id : MvPolynomial β R →ₗ[R] MvPolynomial β R) p ∈
      degreeBelow R β M.degree := by
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun K hK ↦ ?_
    have e : monomial K (coeff K p) = coeff K p • monomial K (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact Submodule.smul_mem _ _ (degreeBelow_mono (hmax K hK) (h K))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hp, map_zero, LinearMap.id_apply,
    zero_sub, neg_mem_iff] at hmem
  exact lt_irrefl M.degree ((mem_restrictSupport_iff R).1 hmem hM : _)

variable [Fintype β] [LinearOrder β] (f : β → β → β → R)

/-- The values of the operators on monomials, by recursion on the degree: `x` times a monomial
whose smallest variable `y` is below `x` is rewritten as `y x` plus the bracket. -/
def leftMulAux : ℕ → β → (β →₀ ℕ) → MvPolynomial β R
  | 0, _, _ => 0
  | k + 1, a, M =>
    monomial (M + Finsupp.single a 1) 1 +
      if h : (M.support.filter (· < a)).Nonempty then
        let b := (M.support.filter (· < a)).min' h
        let N := M - Finsupp.single b 1
        onMonomials (leftMulAux k b)
            (leftMulAux k a N - monomial (N + Finsupp.single a 1) 1) +
          ∑ c, f a b c • leftMulAux k c N
      else 0

omit [Fintype β] [LinearOrder β] in
/-- Removing one copy of a variable from a monomial lowers its degree by one. -/
theorem degree_tsub_single {M : β →₀ ℕ} {b : β} (hb : b ∈ M.support) :
    (M - Finsupp.single b 1) + Finsupp.single b 1 = M ∧
      (M - Finsupp.single b 1).degree + 1 = M.degree := by
  have h : Finsupp.single b 1 ≤ M := Finsupp.single_le_iff.2 <| Nat.one_le_iff_ne_zero.2 <|
    Finsupp.mem_support_iff.1 hb
  have e := tsub_add_cancel_of_le h
  refine ⟨e, ?_⟩
  conv_rhs => rw [← e]
  simp [map_add]

/-- The auxiliary operators multiply a monomial by the variable up to lower degree. -/
theorem leftMulAux_sub_mem : ∀ (k : ℕ) (a : β) (M : β →₀ ℕ), M.degree < k →
    leftMulAux f k a M - monomial (M + Finsupp.single a 1) 1 ∈ degreeBelow R β (M.degree + 1)
  | 0, _, M, h => absurd h (Nat.not_lt_zero _)
  | k + 1, a, M, h => by
    rw [leftMulAux, add_sub_cancel_left]
    split_ifs with hne
    · dsimp only
      obtain ⟨hb, -⟩ := mem_filter.1 ((M.support.filter (· < a)).min'_mem hne)
      set b := (M.support.filter (· < a)).min' hne
      obtain ⟨-, hdeg⟩ := degree_tsub_single hb
      set N := M - Finsupp.single b 1
      have hN : N.degree < k := by omega
      have hval : ∀ c (K : β →₀ ℕ), K.degree < k →
          leftMulAux f k c K ∈ degreeBelow R β (K.degree + 2) := fun c K hK ↦ by
        have h1 := degreeBelow_mono (Nat.le_succ _) (leftMulAux_sub_mem k c K hK)
        have h2 : monomial (K + Finsupp.single c 1) (1 : R) ∈ degreeBelow R β (K.degree + 2) :=
          monomial_mem_degreeBelow (by simp [map_add]) 1
        simpa using add_mem h1 h2
      refine add_mem (apply_mem_of_degreeBelow _ _ (fun K hK ↦ ?_) (leftMulAux_sub_mem k a N hN))
        (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
          (degreeBelow_mono (by omega) (hval c N hN)))
      rw [onMonomials_monomial]
      exact degreeBelow_mono (by omega) (hval b K (by omega))
    · exact zero_mem _

/-- One more step of the recursion changes nothing once it exceeds the degree. -/
theorem leftMulAux_succ : ∀ (k : ℕ) (a : β) (M : β →₀ ℕ), M.degree < k →
    leftMulAux f (k + 1) a M = leftMulAux f k a M
  | 0, _, M, h => absurd h (Nat.not_lt_zero _)
  | k + 1, a, M, h => by
    rw [leftMulAux.eq_def f (k + 1 + 1), leftMulAux.eq_def f (k + 1)]
    dsimp only
    split_ifs with hne
    · obtain ⟨hb, -⟩ := mem_filter.1 ((M.support.filter (· < a)).min'_mem hne)
      set b := (M.support.filter (· < a)).min' hne
      obtain ⟨-, hdeg⟩ := degree_tsub_single hb
      set N := M - Finsupp.single b 1
      have hN : N.degree < k := by omega
      rw [leftMulAux_succ k a N hN]
      congr 1
      congr 1
      · refine induction_degreeBelow (fun K hK ↦ ?_) (leftMulAux_sub_mem f k a N hN)
        rw [onMonomials_monomial, onMonomials_monomial, leftMulAux_succ k b K (by omega)]
      · exact sum_congr rfl fun c _ ↦ by rw [leftMulAux_succ k c N hN]
    · rfl

/-- Beyond the degree all depths of the recursion give the same value. -/
theorem leftMulAux_eq {k : ℕ} (a : β) {M : β →₀ ℕ} (h : M.degree < k) :
    leftMulAux f k a M = leftMulAux f (M.degree + 1) a M := by
  induction k, (Nat.succ_le_of_lt h) using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [leftMulAux_succ f k a M hk, ih hk]

/-- Multiplication by the variable `a` on the left, in the enveloping algebra. -/
def leftMul (a : β) : Module.End R (MvPolynomial β R) :=
  onMonomials fun M ↦ leftMulAux f (M.degree + 1) a M

/-- The operator of a variable multiplies a monomial by it up to lower degree. -/
theorem leftMul_sub_mem (a : β) (M : β →₀ ℕ) :
    leftMul f a (monomial M 1) - monomial (M + Finsupp.single a 1) 1 ∈
      degreeBelow R β (M.degree + 1) := by
  rw [leftMul, onMonomials_monomial]
  exact leftMulAux_sub_mem f _ a M (Nat.lt_succ_self _)

/-- The operators raise the degree by at most one. -/
theorem leftMul_mem_degreeBelow (a : β) {n : ℕ} {p : MvPolynomial β R}
    (hp : p ∈ degreeBelow R β n) : leftMul f a p ∈ degreeBelow R β (n + 1) := by
  refine apply_mem_of_degreeBelow _ _ (fun M hM ↦ ?_) hp
  have h1 := degreeBelow_mono (show M.degree + 1 ≤ n + 1 by omega) (leftMul_sub_mem f a M)
  have h2 := add_mem h1 (monomial_mem_degreeBelow (R := R)
    (show (M + Finsupp.single a 1).degree < n + 1 by simp [map_add]; omega) 1)
  rwa [sub_add_cancel] at h2

/-- On a monomial in larger or equal variables the operator is multiplication by the variable. -/
theorem leftMul_of_le {a : β} {M : β →₀ ℕ} (h : ∀ b ∈ M.support, a ≤ b) :
    leftMul f a (monomial M 1) = monomial (M + Finsupp.single a 1) 1 := by
  rw [leftMul, onMonomials_monomial, leftMulAux, dif_neg, add_zero]
  rintro ⟨b, hb⟩
  obtain ⟨hb, hba⟩ := mem_filter.1 hb
  exact (h b hb).not_gt hba

/-- The bracket relation holds on monomials in variables at least the smaller of the two. -/
theorem leftMul_of_lt {a b : β} (hba : b < a) {N : β →₀ ℕ} (hN : ∀ x ∈ N.support, b ≤ x) :
    leftMul f a (leftMul f b (monomial N 1)) =
      leftMul f b (leftMul f a (monomial N 1)) + ∑ c, f a b c • leftMul f c (monomial N 1) := by
  rw [leftMul_of_le f hN]
  set M := N + Finsupp.single b 1 with hM
  have hdeg : M.degree = N.degree + 1 := by simp [hM, map_add]
  have hbM : b ∈ M.support.filter (· < a) := mem_filter.2 ⟨by simp [hM], hba⟩
  have hmin : (M.support.filter (· < a)).min' ⟨b, hbM⟩ = b := by
    refine le_antisymm (min'_le _ _ hbM) (le_min' _ _ _ fun x hx ↦ ?_)
    have hx' := (mem_filter.1 hx).1
    rcases eq_or_ne x b with rfl | hxb
    · exact le_rfl
    · exact hN x (by simpa [hM, Finsupp.single_eq_of_ne hxb] using hx')
  have hsub : M - Finsupp.single b 1 = N := by rw [hM, add_tsub_cancel_right]
  rw [leftMul, onMonomials_monomial, hdeg, leftMulAux, dif_pos ⟨b, hbM⟩]
  dsimp only
  rw [hmin, hsub, ← leftMul]
  have h1 : ∀ c, leftMulAux f (N.degree + 1) c N = leftMul f c (monomial N 1) := fun c ↦ by
    rw [leftMul, onMonomials_monomial]
  simp only [h1]
  have h2 : onMonomials (leftMulAux f (N.degree + 1) b)
      (leftMul f a (monomial N 1) - monomial (N + Finsupp.single a 1) 1) =
      leftMul f b (leftMul f a (monomial N 1) - monomial (N + Finsupp.single a 1) 1) := by
    refine induction_degreeBelow (fun K hK ↦ ?_) (leftMul_sub_mem f a N)
    rw [onMonomials_monomial, leftMul, onMonomials_monomial]
    exact leftMulAux_eq f b hK
  rw [h2, map_sub, leftMul_of_le (M := N + Finsupp.single a 1) f fun x hx ↦ ?_]
  · rw [show N + Finsupp.single a 1 + Finsupp.single b 1 = M + Finsupp.single a 1 by
      rw [hM, add_right_comm]]
    abel
  · rcases eq_or_ne x a with rfl | hxa
    · exact hba.le
    · exact hN x (by simpa [Finsupp.single_eq_of_ne hxa] using hx)

variable (hskew : ∀ a b c, f b a c = -f a b c) (hdiag : ∀ a c, f a a c = 0)
  (hjac : ∀ a b c e, ∑ d, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0)

/-- The bracket relation on one polynomial. -/
def CommutatorAt (a b : β) (p : MvPolynomial β R) : Prop :=
  leftMul f a (leftMul f b p) = leftMul f b (leftMul f a p) + ∑ c, f a b c • leftMul f c p

/-- A bracket relation that holds on monomials of low degree holds on all polynomials there. -/
theorem commutatorAt_of_degreeBelow {a b : β} {n : ℕ}
    (h : ∀ M : β →₀ ℕ, M.degree < n → CommutatorAt f a b (monomial M 1))
    {p : MvPolynomial β R} (hp : p ∈ degreeBelow R β n) : CommutatorAt f a b p := by
  have := induction_degreeBelow
    (f := leftMul f a * leftMul f b)
    (g := leftMul f b * leftMul f a + ∑ c, f a b c • leftMul f c)
    (fun M hM ↦ by simpa [CommutatorAt] using h M hM) hp
  simpa [CommutatorAt] using this

include hskew in
/-- The bracket relation is antisymmetric in the two variables. -/
theorem CommutatorAt.symm {a b : β} {p : MvPolynomial β R} (h : CommutatorAt f a b p) :
    CommutatorAt f b a p := by
  simp only [CommutatorAt, hskew a b, neg_smul, sum_neg_distrib] at h ⊢
  rw [h]
  abel

include hskew hdiag hjac in
/-- The operators satisfy the brackets. -/
theorem leftMul_commutator (a b : β) (p : MvPolynomial β R) : CommutatorAt f a b p := by
  suffices ∀ (n : ℕ) (M : β →₀ ℕ), M.degree = n → ∀ a b, b < a →
      CommutatorAt f a b (monomial M 1) by
    have hall : ∀ M : β →₀ ℕ, CommutatorAt f a b (monomial M 1) := fun M ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · exact (this _ M rfl b a h).symm f hskew
      · simp [CommutatorAt, hdiag]
      · exact this _ M rfl a b h
    exact commutatorAt_of_degreeBelow f (n := p.support.sup Finsupp.degree + 1) (fun M _ ↦ hall M)
      ((mem_restrictSupport_iff R).2 fun M hM ↦ Nat.lt_succ_of_le (le_sup (f := Finsupp.degree) hM))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn a b hba
    by_cases hle : ∀ x ∈ N.support, b ≤ x
    · exact leftMul_of_lt f hba hle
    push Not at hle
    obtain ⟨x, hx, hxb⟩ := hle
    have hne : N.support.Nonempty := ⟨x, hx⟩
    set c := N.support.min' hne
    have hcb : c < b := (min'_le _ _ hx).trans_lt hxb
    obtain ⟨hadd, hdeg⟩ := degree_tsub_single (N.support.min'_mem hne)
    set Q := N - Finsupp.single c 1
    have hcQ : ∀ y ∈ Q.support, c ≤ y := fun y hy ↦ min'_le _ _ <| by
      rw [← hadd]
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hy ⊢
      omega
    have hlow : ∀ (p : MvPolynomial β R) (u v : β), p ∈ degreeBelow R β n →
        CommutatorAt f u v p := fun p u v hp ↦
      commutatorAt_of_degreeBelow f (fun K hK ↦ by
        rcases lt_trichotomy u v with h | rfl | h
        · exact (ih _ hK K rfl v u h).symm f hskew
        · simp [CommutatorAt, hdiag]
        · exact ih _ hK K rfl u v h) hp
    set q : MvPolynomial β R := monomial Q 1
    have hq : q ∈ degreeBelow R β n := monomial_mem_degreeBelow (by omega) 1
    have hN : (monomial N 1 : MvPolynomial β R) = leftMul f c q := by
      rw [leftMul_of_le f hcQ, hadd]
    have hmove : ∀ u v, c < u → c < v → CommutatorAt f u c (leftMul f v q) := fun u v hu hv ↦ by
      have hsplit : leftMul f v q =
          monomial (Q + Finsupp.single v 1) 1 +
            (leftMul f v q - monomial (Q + Finsupp.single v 1) 1) := by abel
      have h1 : CommutatorAt f u c (monomial (Q + Finsupp.single v 1) 1) :=
        leftMul_of_lt f hu fun y hy ↦ by
          rcases eq_or_ne y v with rfl | hyv
          · exact hv.le
          · exact hcQ y (by simpa [Finsupp.single_eq_of_ne hyv] using hy)
      have h2 : CommutatorAt f u c (leftMul f v q - monomial (Q + Finsupp.single v 1) 1) :=
        hlow _ _ _ (degreeBelow_mono (by omega) (leftMul_sub_mem f v Q))
      simp only [CommutatorAt] at h1 h2
      rw [CommutatorAt, hsplit]
      simp only [map_add, h1, h2, smul_add, sum_add_distrib]
      abel
    have hca : c < a := hcb.trans hba
    rw [hN]
    have e1 : CommutatorAt f b c q := hlow q b c hq
    have e2 : CommutatorAt f a c q := hlow q a c hq
    have e3 := hmove a b hca hcb
    have e4 := hmove b a hcb hca
    have e5 : CommutatorAt f a b q := hlow q a b hq
    have e6 : ∀ d u, CommutatorAt f d u q := fun d u ↦ hlow q d u hq
    simp only [CommutatorAt] at e1 e2 e3 e4 e5 e6 ⊢
    have hda : ∑ d, f a c d • leftMul f d (leftMul f b q) =
        ∑ d, f a c d • leftMul f b (leftMul f d q) +
          ∑ e, (∑ d, f a c d * f d b e) • leftMul f e q := by
      simp only [sum_smul]
      rw [sum_comm (γ := β) (s := univ) (t := univ), ← sum_add_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [e6 d b, smul_add, smul_sum]
      simp only [smul_smul]
    have hbd : ∑ d, f b c d • leftMul f a (leftMul f d q) =
        ∑ d, f b c d • leftMul f d (leftMul f a q) +
          ∑ e, (∑ d, f b c d * f a d e) • leftMul f e q := by
      simp only [sum_smul]
      rw [sum_comm (γ := β) (s := univ) (t := univ), ← sum_add_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [e6 a d, smul_add, smul_sum]
      simp only [smul_smul]
    have hcd : ∑ d, f a b d • leftMul f c (leftMul f d q) =
        ∑ d, f a b d • leftMul f d (leftMul f c q) +
          ∑ e, (∑ d, f a b d * f c d e) • leftMul f e q := by
      simp only [sum_smul]
      rw [sum_comm (γ := β) (s := univ) (t := univ), ← sum_add_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [e6 c d, smul_add, smul_sum]
      simp only [smul_smul]
    have hJ : ∑ e, (∑ d, f a b d * f c d e) • leftMul f e q +
        ∑ e, (∑ d, f a c d * f d b e) • leftMul f e q +
          ∑ e, (∑ d, f b c d * f a d e) • leftMul f e q = 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun e _ ↦ ?_
      rw [← add_smul, ← add_smul, ← sum_add_distrib, ← sum_add_distrib]
      have h0 : ∑ d, (f a b d * f c d e + f a c d * f d b e + f b c d * f a d e) = 0 := by
        rw [← neg_eq_zero, ← hjac a b c e, ← sum_neg_distrib]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [hskew d c, hskew c a, hskew d a]
        ring
      rw [h0, zero_smul]
    rw [e1, map_add, map_sum, e3, e2, map_add, map_sum, e4, e5, map_add, map_sum]
    simp only [map_smul]
    rw [hda, hbd, hcd]
    rw [← sub_eq_zero] at hJ ⊢
    rw [← hJ]
    abel

end Canon.StructureConstantsPBW
