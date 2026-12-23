/-
Additive non-vanishing classes are algebraically independent.
-/
import Canon.Lemmas.StableMappingClass.Kappa.GradedCohomology
import Canon.Lemmas.StableMappingClass.Kappa.Kunneth
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Independence of additive classes

Let the groups `Γ a` have classes of degree `2 (j + 1)` that are additive under homomorphisms
`Γ a × Γ b →* Γ (a + b)` and do not vanish for `a` large.  The value of a polynomial at the
classes of `Γ (b + a)` pulls back to its expansion at the sums, and the Künneth injectivity
applied to the terms of one degree in `Γ b` gives the vanishing of the coefficients of the
expansion.  So by induction on the weight no polynomial of weight `d` vanishes for `5 d ≤ a`.

## Main definitions

* `StableMappingClass.Graded.pull`: the homomorphism of algebras induced by a homomorphism of
  groups.

## Main results

* `StableMappingClass.eq_zero_of_sum_pull_mul`: Künneth injectivity in the graded algebra.
* `StableMappingClass.eq_zero_of_evenEval_eq_zero`: **independence of additive classes**.
-/

universe u

open CategoryTheory DirectSum groupCohomology StableMappingClass.Graded MvPolynomial

noncomputable section

namespace StableMappingClass.Graded

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]

/-- The map induced on the classes of one degree. -/
def pullAt (f : G →* H) (n : ℕ) : Graded k H n →ₗ[k] Graded k G n :=
  (groupCohomology.map (A := Rep.trivial k H k) (B := Rep.trivial k G k) f (𝟙 _) n).hom

/-- The image of the class of a cocycle. -/
theorem mk_pullAt (f : G →* H) {n : ℕ} (z : cocycles (Rep.trivial k H k) n) :
    GradedMonoid.mk n (pullAt f n (π (Rep.trivial k H k) n z)) =
      mkπ (cocyclesMap (A := Rep.trivial k H k) (B := Rep.trivial k G k) f (𝟙 _) n z) :=
  congrArg (GradedMonoid.mk (A := Graded k G) n) (ConcreteCategory.congr_hom
    (π_map (A := Rep.trivial k H k) (B := Rep.trivial k G k) f (𝟙 _) n) z)

/-- The unit pulls back to the unit. -/
theorem mk_pullAt_one (f : G →* H) :
    GradedMonoid.mk 0 (pullAt f 0 (GradedMonoid.GOne.one : Graded k H 0)) =
      GradedMonoid.mk 0 (GradedMonoid.GOne.one : Graded k G 0) := by
  refine (mk_pullAt f _).trans (mk_π_eq rfl _ _ fun x => ?_)
  refine Eq.trans ?_ (StableMappingClass.iCocycles_restrict f _ _).symm
  erw [iCocycles_mk, iCocycles_mk]

/-- **The homomorphism of algebras induced by a homomorphism of groups.** -/
def pull (f : G →* H) : (⨁ n, Graded k H n) →ₐ[k] ⨁ n, Graded k G n :=
  DirectSum.toAlgebra k (Graded k H) (fun n => (lof k ℕ (Graded k G) n).comp (pullAt f n))
    (of_eq_of_gradedMonoid_eq (mk_pullAt_one f))
    fun {i j} a b => Eq.trans (congrArg (lof k ℕ (Graded k G) (i + j))
      (StableMappingClass.map_trivialCup_of_hom f a b)) (of_mul_of _ _).symm

/-- The image of a homogeneous element. -/
theorem pull_of (f : G →* H) {n : ℕ} (a : Graded k H n) :
    pull f (of (Graded k H) n a) = of (Graded k G) n (pullAt f n a) := by
  exact toModule_lof (R := k) (φ := fun i => (lof k ℕ (Graded k G) i).comp (pullAt f i)) n a

end StableMappingClass.Graded

namespace StableMappingClass

variable {k : Type u} [Field k] {A B : Type u} [Group A] [Group B]

/-- **Künneth injectivity in the graded algebra**: in a vanishing sum of cross products of total
degree `n` the partners of independent classes of one degree vanish. -/
theorem eq_zero_of_sum_pull_mul {p q n : ℕ} (h : p + q = n) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → Graded k A p) (b : ι → Graded k B q) (ha : LinearIndependent k a)
    (P Q : κ → ℕ) (hn : ∀ j, P j + Q j = n) (hP : ∀ j, P j ≠ p)
    (a' : ∀ j, Graded k A (P j)) (b' : ∀ j, Graded k B (Q j))
    (hsum : ∑ i, pull (MonoidHom.fst A B) (of _ p (a i)) *
          pull (MonoidHom.snd A B) (of _ q (b i)) +
        ∑ j, pull (MonoidHom.fst A B) (of _ (P j) (a' j)) *
          pull (MonoidHom.snd A B) (of _ (Q j) (b' j)) = 0)
    (i₀ : ι) : b i₀ = 0 := by
  have key : ∀ {P₀ Q₀ : ℕ}, P₀ + Q₀ = n → ∀ (x : Graded k A P₀) (y : Graded k B Q₀),
      ∃ (z : cocycles (Rep.trivial k A k) P₀) (w : cocycles (Rep.trivial k B k) Q₀)
        (u : cocycles (Rep.trivial k (A × B) k) n) (hh : P₀ + Q₀ = n),
        π (Rep.trivial k A k) P₀ z = x ∧ π (Rep.trivial k B k) Q₀ w = y ∧
        iCocycles (Rep.trivial k (A × B) k) n u = TrivialCup.mulAt hh
          (fun x => iCocycles (Rep.trivial k A k) P₀ z (Prod.fst ∘ x))
          (fun x => iCocycles (Rep.trivial k B k) Q₀ w (Prod.snd ∘ x)) ∧
        pull (MonoidHom.fst A B) (of _ P₀ x) * pull (MonoidHom.snd A B) (of _ Q₀ y) =
          of (Graded k (A × B)) n (π (Rep.trivial k (A × B) k) n u) := fun {P₀ Q₀} hh x y => by
    subst hh
    change groupCohomology (Rep.trivial k A k) P₀ at x
    induction x using groupCohomology_induction_on with
    | h z =>
      change groupCohomology (Rep.trivial k B k) Q₀ at y
      induction y using groupCohomology_induction_on with
      | h w =>
        refine ⟨z, w, cocycleMul
          (cocyclesMap (A := Rep.trivial k A k) (B := Rep.trivial k (A × B) k)
            (MonoidHom.fst A B) (𝟙 _) P₀ z)
          (cocyclesMap (A := Rep.trivial k B k) (B := Rep.trivial k (A × B) k)
            (MonoidHom.snd A B) (𝟙 _) Q₀ w), rfl, rfl, rfl, ?_, ?_⟩
        · rw [iCocycles_cocycleMul]
          exact funext fun x => congrArg₂ (· * ·) (iCocycles_restrict _ z _)
            (iCocycles_restrict _ w _)
        · change pull (MonoidHom.fst A B) (of _ P₀ (cls (π (Rep.trivial k A k) P₀ z))) *
            pull (MonoidHom.snd A B) (of _ Q₀ (cls (π (Rep.trivial k B k) Q₀ w))) = _
          rw [pull_of, pull_of, of_mul_of]
          refine of_eq_of_gradedMonoid_eq ?_
          refine (congrArg₂ (fun x y : GradedMonoid (Graded k (A × B)) => x * y)
            (mk_pullAt (MonoidHom.fst A B) z) (mk_pullAt (MonoidHom.snd A B) w)).trans ?_
          exact mkπ_mul _ _
  choose z w u hi hz hw hu hmul using fun i => key h (a i) (b i)
  choose z' w' u' hj _ _ hu' hmul' using fun j => key (hn j) (a' j) (b' j)
  have hπ : π (Rep.trivial k (A × B) k) n ((∑ i, u i) + ∑ j, u' j) = 0 := by
    refine of_injective (β := Graded k (A × B)) n (Eq.trans ?_ (map_zero _).symm)
    rw [← hsum]
    simp only [hmul, hmul', map_add, map_sum]
    exact (map_add (of (Graded k (A × B)) n) _ _).trans
      (congrArg₂ (· + ·) (map_sum _ _ _) (map_sum _ _ _))
  rw [← hw i₀]
  refine eq_zero_of_crossProduct_sum h z w (by
    rw [← show (fun i => π (Rep.trivial k A k) p (z i)) = a from _root_.funext hz] at ha
    exact ha) P Q hn
    hP z' w' _ ?_ hπ i₀
  rw [map_add, map_sum, map_sum]
  simp only [hu, hu']

section Expansion

variable (k)

/-- The weight `2 (j + 1)` of the variable `j`. -/
abbrev kappaWeight (j : ℕ) : ℕ := 2 * (j + 1)

/-- The expansion at a sum: `X j ↦ X j + X' j`, the polynomials in the second variables being
the coefficients. -/
def sumExpansion : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ (MvPolynomial ℕ k) :=
  aeval fun j => X j + C (X j)

/-- The bidegrees of an expansion add up to `d`. -/
def IsBihomogeneous (d : ℕ) (R : MvPolynomial ℕ (MvPolynomial ℕ k)) : Prop :=
  ∀ e, coeff e R ≠ 0 → Finsupp.weight kappaWeight e ≤ d ∧
    IsWeightedHomogeneous kappaWeight (coeff e R) (d - Finsupp.weight kappaWeight e)

variable {k}

/-- The weight of a monomial vanishes only if the monomial is one. -/
theorem eq_zero_of_weight_eq_zero {ν : ℕ →₀ ℕ} (h : Finsupp.weight kappaWeight ν = 0) : ν = 0 :=
  Finsupp.ext fun j => Nat.eq_zero_of_le_zero
    ((Finsupp.le_weight kappaWeight (s := j) (by simp [kappaWeight]) ν).trans h.le)

/-- The product adds the total degrees. -/
theorem IsBihomogeneous.mul {d d' : ℕ} {R R' : MvPolynomial ℕ (MvPolynomial ℕ k)}
    (hR : IsBihomogeneous k d R) (hR' : IsBihomogeneous k d' R') :
    IsBihomogeneous k (d + d') (R * R') := fun e he => by
  classical
  rw [coeff_mul] at he ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hle : Finsupp.weight kappaWeight e ≤ d + d' := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
    exact add_le_add (hR _ (left_ne_zero_of_mul hx0)).1 (hR' _ (right_ne_zero_of_mul hx0)).1
  refine ⟨hle, IsWeightedHomogeneous.sum _ _ _ fun y hy => ?_⟩
  by_cases hy0 : coeff y.1 R * coeff y.2 R' = 0
  · rw [hy0]
    exact isWeightedHomogeneous_zero _ _ _
  obtain ⟨h1, h1'⟩ := hR _ (left_ne_zero_of_mul hy0)
  obtain ⟨h2, h2'⟩ := hR' _ (right_ne_zero_of_mul hy0)
  convert h1'.mul h2' using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, map_add]
  omega

/-- The expansion of a monomial is bihomogeneous. -/
theorem isBihomogeneous_sumExpansion_monomial (ν : ℕ →₀ ℕ) (c : k) :
    IsBihomogeneous k (Finsupp.weight kappaWeight ν) (sumExpansion k (monomial ν c)) := by
  classical
  induction ν using Finsupp.induction generalizing c with
  | zero =>
    intro e he
    rw [monomial_zero', ← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq, coeff_C] at he ⊢
    obtain rfl : 0 = e := by by_contra h; exact he (if_neg h)
    rw [if_pos rfl, map_zero]
    exact ⟨le_rfl, isWeightedHomogeneous_C _ _⟩
  | single_add j m ν hj hm ih =>
    rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
    refine IsBihomogeneous.mul ?_ (ih c)
    clear ih hj hm
    induction m with
    | zero =>
      intro e he
      rw [pow_zero, ← map_one C, coeff_C] at he ⊢
      obtain rfl : 0 = e := by by_contra h; exact he (if_neg h)
      rw [if_pos rfl, map_zero, zero_smul]
      exact ⟨le_rfl, isWeightedHomogeneous_one _ _⟩
    | succ m ihm =>
      rw [pow_succ, succ_nsmul]
      refine ihm.mul fun e he => ?_
      simp only [sumExpansion, aeval_X, coeff_add, coeff_X, coeff_C] at he ⊢
      by_cases h1 : Finsupp.single j 1 = e
      · subst h1
        have h0 : ¬0 = Finsupp.single j 1 := fun h => by simpa using DFunLike.congr_fun h j
        simpa [h0, Finsupp.weight_single] using isWeightedHomogeneous_one k kappaWeight
      · by_cases h0 : 0 = e
        · subst h0
          simpa [h1] using isWeightedHomogeneous_X k kappaWeight j
        · simp [h1, h0] at he

/-- The expansion of a homogeneous polynomial is bihomogeneous. -/
theorem isBihomogeneous_sumExpansion {p : MvPolynomial ℕ k} {d : ℕ}
    (hp : IsWeightedHomogeneous kappaWeight p d) : IsBihomogeneous k d (sumExpansion k p) := by
  classical
  intro e he
  rw [p.as_sum, map_sum, coeff_sum] at he ⊢
  have hterm : ∀ ν ∈ p.support, coeff e (sumExpansion k (monomial ν (coeff ν p))) ≠ 0 →
      Finsupp.weight kappaWeight e ≤ d ∧ IsWeightedHomogeneous kappaWeight
        (coeff e (sumExpansion k (monomial ν (coeff ν p)))) (d - Finsupp.weight kappaWeight e) :=
    fun ν hν h0 => by
      simpa [hp (mem_support_iff.1 hν)] using isBihomogeneous_sumExpansion_monomial ν _ e h0
  obtain ⟨ν, hν, hν0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  refine ⟨(hterm ν hν hν0).1, IsWeightedHomogeneous.sum _ _ _ fun μ hμ => ?_⟩
  by_cases h0 : coeff e (sumExpansion k (monomial μ (coeff μ p))) = 0
  · rw [h0]
    exact isWeightedHomogeneous_zero _ _ _
  · exact (hterm μ hμ h0).2

/-- The linear part of the expansion is the derivative, its constant part the polynomial. -/
theorem coeff_sumExpansion_single (n : ℕ) (p : MvPolynomial ℕ k) :
    coeff 0 (sumExpansion k p) = p ∧
      coeff (Finsupp.single n 1) (sumExpansion k p) = pderiv n p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hne : ¬(0 : ℕ →₀ ℕ) = Finsupp.single n 1 := fun h => by
      simpa using DFunLike.congr_fun h n
    rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq, coeff_C, coeff_C, if_pos rfl, if_neg hne, pderiv_C]
    exact ⟨rfl, rfl⟩
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | mul_X p j hp =>
    rw [map_mul, sumExpansion, aeval_X, ← sumExpansion]
    simp only [mul_add, coeff_add, coeff_mul_X', mul_comm (sumExpansion k p) (C _), coeff_C_mul,
      hp.1, hp.2]
    refine ⟨by simp [mul_comm], ?_⟩
    rw [pderiv_mul, pderiv_X]
    by_cases hjn : j = n
    · subst hjn
      simp [hp.1]
      ring
    · simp [hjn, mul_comm]

end Expansion

variable {Γ : ℕ → Type u} [∀ a, Group (Γ a)]
  (κ : ∀ a (j : ℕ), groupCohomology (Rep.trivial k (Γ a) k) (2 * (j + 1)))
  (μ : ∀ a b, Γ a × Γ b →* Γ (a + b))

/-- The value of a polynomial on a sum is the sum over its expansion of cross products. -/
theorem pull_evenEval_add
    (b a : ℕ)
    (hμ : ∀ j, groupCohomology.map (A := Rep.trivial k (Γ (b + a)) k)
        (B := Rep.trivial k (Γ b × Γ a) k) (μ b a) (𝟙 _) (2 * (j + 1)) (κ (b + a) j) =
      groupCohomology.map (A := Rep.trivial k (Γ b) k) (B := Rep.trivial k (Γ b × Γ a) k)
          (MonoidHom.fst (Γ b) (Γ a)) (𝟙 _) (2 * (j + 1)) (κ b j) +
        groupCohomology.map (A := Rep.trivial k (Γ a) k) (B := Rep.trivial k (Γ b × Γ a) k)
          (MonoidHom.snd (Γ b) (Γ a)) (𝟙 _) (2 * (j + 1)) (κ a j))
    (p : MvPolynomial ℕ k) :
    pull (μ b a) (evenEval (κ (b + a)) p) =
      ∑ e ∈ (sumExpansion k p).support,
        pull (MonoidHom.fst (Γ b) (Γ a)) (evenEval (κ b) (monomial e 1)) *
          pull (MonoidHom.snd (Γ b) (Γ a)) (evenEval (κ a) (coeff e (sumExpansion k p))) := by
  let Z := Subalgebra.center k (⨁ n, Graded k (Γ b × Γ a) n)
  let f : ∀ j : ℕ, groupCohomology (Rep.trivial k (Γ b × Γ a) k) (2 * (j + 1)) := fun j =>
    pullAt (MonoidHom.fst (Γ b) (Γ a)) _ (κ b j)
  let s : ∀ j : ℕ, groupCohomology (Rep.trivial k (Γ b × Γ a) k) (2 * (j + 1)) := fun j =>
    pullAt (MonoidHom.snd (Γ b) (Γ a)) _ (κ a j)
  have hf : ∀ q, pull (MonoidHom.fst (Γ b) (Γ a)) (evenEval (κ b) q) = evenEval f q :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (pull _).comp (evenEval (κ b))) fun j => by
      rw [AlgHom.comp_apply, evenEval_X, evenEval_X, pull_of]; rfl)
  have hs : ∀ q, pull (MonoidHom.snd (Γ b) (Γ a)) (evenEval (κ a) q) = evenEval s q :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (pull _).comp (evenEval (κ a))) fun j => by
      rw [AlgHom.comp_apply, evenEval_X, evenEval_X, pull_of]; rfl)
  let E : MvPolynomial ℕ (MvPolynomial ℕ k) →+* Z :=
    eval₂Hom (MvPolynomial.aeval (central s) : MvPolynomial ℕ k →ₐ[k] Z).toRingHom (central f)
  have hsum : pull (μ b a) (evenEval (κ (b + a)) p) = (E (sumExpansion k p) : Z).1 := by
    refine DFunLike.congr_fun (f := ((pull (μ b a)).comp (evenEval (κ (b + a)))).toRingHom)
      (g := (Z.val.toRingHom.comp E).comp (sumExpansion k).toRingHom)
      (MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_) p
    · simp [E, sumExpansion, ← algebraMap_eq]
    · have hX : pull (μ b a) (evenEval (κ (b + a)) (X j)) =
          of (Graded k (Γ b × Γ a)) (2 * (j + 1)) (cls (f j) + cls (s j)) := by
        rw [evenEval_X, pull_of]
        exact congrArg _ (hμ j)
      refine hX.trans ?_
      rw [map_add]
      simp [E, sumExpansion, central]
  rw [hsum]
  conv_lhs => rw [(sumExpansion k p).as_sum, map_sum]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hf, hs]
  have hm : (evenEval f) (monomial e 1) = ((e.prod fun j m => central f j ^ m) : Z).1 := by
    simp [evenEval, MvPolynomial.aeval_monomial, Z]
  rw [hm]
  change (E (monomial e _) : Z).1 = (_ : Z).1 * (_ : Z).1
  rw [← MulMemClass.coe_mul, mul_comm]
  exact congrArg Subtype.val (eval₂Hom_monomial _ _ _ _)

/-- **Additive classes that do not vanish are algebraically independent**: a polynomial of weight
`d`, the variable `j` having weight `2 (j + 1)`, that vanishes at the classes of `Γ c` with
`5 d ≤ c` is zero. -/
theorem eq_zero_of_evenEval_eq_zero [CharZero k]
    (hμ : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j, groupCohomology.map (A := Rep.trivial k (Γ (a + b)) k)
        (B := Rep.trivial k (Γ a × Γ b) k) (μ a b) (𝟙 _) (2 * (j + 1)) (κ (a + b) j) =
      groupCohomology.map (A := Rep.trivial k (Γ a) k) (B := Rep.trivial k (Γ a × Γ b) k)
          (MonoidHom.fst (Γ a) (Γ b)) (𝟙 _) (2 * (j + 1)) (κ a j) +
        groupCohomology.map (A := Rep.trivial k (Γ b) k) (B := Rep.trivial k (Γ a × Γ b) k)
          (MonoidHom.snd (Γ a) (Γ b)) (𝟙 _) (2 * (j + 1)) (κ b j))
    (hne : ∀ a j, 6 * (j + 1) + 3 ≤ a → κ a j ≠ 0) {d c : ℕ} (hc : 5 * d ≤ c)
    {p : MvPolynomial ℕ k} (hp : IsWeightedHomogeneous kappaWeight p d)
    (h0 : evenEval (κ c) p = 0) : p = 0 := by
  classical
  induction d using Nat.strong_induction_on generalizing c p with
  | _ d ih =>
  by_cases hd : d = 0
  · subst hd
    have hp0 : p = C (coeff 0 p) := MvPolynomial.ext _ _ fun ν => by
      rw [coeff_C]
      split_ifs with h
      · rw [h]
      · refine by_contra fun hν => h ?_
        exact (eq_zero_of_weight_eq_zero (hp hν)).symm
    rw [hp0, ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_eq_zero] at h0
    refine h0.elim (fun h => by rw [hp0, h, map_zero]) fun h1 => absurd ?_ (zero_ne_one (α := k))
    have hπ : (GradedMonoid.GOne.one : Graded k (Γ c) 0) = 0 :=
      of_injective (β := Graded k (Γ c)) 0 ((DirectSum.one_def _).symm.trans
        (h1.trans (map_zero _).symm))
    obtain ⟨h, hh⟩ := (TrivialCup.π_eq_zero_iff _).1 hπ
    have h2 := congrFun (congrArg (iCocycles (Rep.trivial k (Γ c) k) 0) hh) default
    rw [iCocycles_toCocycles, iCocycles_mk, (inhomogeneousCochains _).shape _ _ (by simp)] at h2
    exact h2
  -- the variables of weight less than `d` do not occur
  have hlow : ∀ n, kappaWeight n < d → pderiv n p = 0 := fun n hn => by
    let w := kappaWeight n
    obtain ⟨a, rfl⟩ : ∃ a, c = 5 * w + a := ⟨c - 5 * w, by simp only [w]; omega⟩
    have hb := isBihomogeneous_sumExpansion hp
    let S := (sumExpansion k p).support
    let wt : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight kappaWeight
    have hle : ∀ e ∈ S, wt e ≤ d := fun e he => (hb e (mem_support_iff.1 he)).1
    choose A hA using fun e : ℕ →₀ ℕ =>
      exists_evenEval_monomial (κ (5 * w)) e (1 : k) (d := wt e) rfl
    let B : ∀ e, Graded k (Γ a) (d - wt e) := fun e =>
      component k ℕ (Graded k (Γ a)) (d - wt e) (evenEval (κ a) (coeff e (sumExpansion k p)))
    have hB : ∀ e ∈ S, of _ (d - wt e) (B e) = evenEval (κ a) (coeff e (sumExpansion k p)) :=
      fun e he => of_component_evenEval (κ a) (hb e (mem_support_iff.1 he)).2
    by_contra hne0
    have hmem : Finsupp.single n 1 ∈ S.filter fun e => wt e = w := by
      rw [Finset.mem_filter, mem_support_iff, (coeff_sumExpansion_single n p).2]
      exact ⟨hne0, by simp [wt, w, Finsupp.weight_single]⟩
    let low := S.filter fun e => wt e = w
    let high := S.filter fun e => ¬wt e = w
    choose A' hA' using fun e : low =>
      exists_evenEval_monomial (κ (5 * w)) (e : ℕ →₀ ℕ) (1 : k) (d := w) (Finset.mem_filter.1 e.2).2
    let B' : low → Graded k (Γ a) (d - w) := fun e =>
      component k ℕ (Graded k (Γ a)) (d - w) (evenEval (κ a) (coeff e (sumExpansion k p)))
    have hhom : ∀ e : low,
        IsWeightedHomogeneous kappaWeight (coeff e (sumExpansion k p)) (d - w) := fun e => by
      have := (hb e (mem_support_iff.1 (Finset.mem_filter.1 e.2).1)).2
      rwa [(Finset.mem_filter.1 e.2).2] at this
    have hB' : ∀ e : low, of _ (d - w) (B' e) = evenEval (κ a) (coeff e (sumExpansion k p)) :=
      fun e => of_component_evenEval (κ a) (hhom e)
    have hsum : ∑ e : low, pull (MonoidHom.fst (Γ (5 * w)) (Γ a)) (of _ w (A' e)) *
          pull (MonoidHom.snd _ _) (of _ (d - w) (B' e)) +
        ∑ e : high, pull (MonoidHom.fst (Γ (5 * w)) (Γ a)) (of _ (wt e) (A e)) *
          pull (MonoidHom.snd _ _) (of _ (d - wt e) (B e)) = 0 := by
      have h := (pull_evenEval_add κ μ (5 * w) a
        (hμ _ _ (by simp only [w, kappaWeight]; omega) (by simp only [w] at hc hn ⊢; omega))
            p).symm.trans
        ((congrArg _ h0).trans (map_zero _))
      rw [← Finset.sum_filter_add_sum_filter_not S (fun e => wt e = w),
        ← Finset.sum_coe_sort low, ← Finset.sum_coe_sort high] at h
      refine Eq.trans ?_ h
      simp only [← hA', hB', ← hA]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
      rw [hB e (Finset.mem_filter.1 e.2).1]
    have hind : LinearIndependent k A' := by
      refine Fintype.linearIndependent_iff.2 fun g hg e => ?_
      have hq : ∑ e : low, monomial (e : ℕ →₀ ℕ) (g e) = 0 := by
        refine ih w hn le_rfl (IsWeightedHomogeneous.sum _ _ _ fun e _ =>
          isWeightedHomogeneous_monomial _ _ _ (Finset.mem_filter.1 e.2).2) ?_
        rw [map_sum, ← map_zero (lof k ℕ (Graded k (Γ (5 * w))) w), ← hg, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [show monomial (e : ℕ →₀ ℕ) (g e) = g e • monomial (e : ℕ →₀ ℕ) (1 : k) by
          rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hA', map_smul]
        rfl
      simpa [coeff_sum, coeff_monomial, Subtype.coe_inj] using congrArg (coeff (e : ℕ →₀ ℕ)) hq
    have hb0 := eq_zero_of_sum_pull_mul (p := w) (q := d - w) (n := d) (by omega) A' B' hind
      (fun e : high => wt e) (fun e => d - wt e)
      (fun e => Nat.add_sub_cancel' (hle e (Finset.mem_filter.1 e.2).1))
      (fun e => (Finset.mem_filter.1 e.2).2) (fun e => A e) (fun e => B e) hsum ⟨_, hmem⟩
    refine hne0 ?_
    rw [← (coeff_sumExpansion_single n p).2]
    refine ih (d - w) (by simp only [w, kappaWeight]; omega) (c := a)
      (by simp only [w] at hc ⊢; omega) (hhom ⟨_, hmem⟩) ?_
    rw [← hB' ⟨_, hmem⟩, hb0, map_zero]
  have hvar : ∀ ν, coeff ν p ≠ 0 → ∃ n, ν = Finsupp.single n 1 ∧ kappaWeight n = d := fun ν hν => by
    obtain ⟨n, hn⟩ : ∃ n, ν n ≠ 0 := by
      by_contra h
      push Not at h
      obtain rfl : ν = 0 := Finsupp.ext h
      exact hd ((hp hν).symm.trans (map_zero _))
    have hge : ¬kappaWeight n < d := fun hlt => by
      have h := congrArg (coeff (ν - Finsupp.single n 1)) (hlow n hlt)
      rw [coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hn)),
        coeff_zero, mul_eq_zero] at h
      exact h.elim hν (Nat.cast_add_one_ne_zero _)
    have hsub : ν = Finsupp.single n 1 + (ν - Finsupp.single n 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hn))).symm
    have hw := hp hν
    rw [hsub, map_add, Finsupp.weight_single, one_smul] at hw
    refine ⟨n, hsub.trans ?_, by omega⟩
    rw [eq_zero_of_weight_eq_zero
      (show Finsupp.weight kappaWeight (ν - Finsupp.single n 1) = 0 by omega), add_zero]
  by_contra hne0
  obtain ⟨ν, hν⟩ := exists_coeff_ne_zero hne0
  obtain ⟨n, rfl, hnd⟩ := hvar ν hν
  have hpX : p = monomial (Finsupp.single n 1) (coeff (Finsupp.single n 1) p) :=
    MvPolynomial.ext _ _ fun ν' => by
      rw [coeff_monomial]
      split_ifs with h
      · rw [h]
      · refine by_contra fun hν' => h ?_
        obtain ⟨n', rfl, hn'⟩ := hvar ν' hν'
        rw [show n = n' by simp only [kappaWeight] at hnd hn'; omega]
  rw [hpX, ← mul_one (coeff _ p), ← smul_eq_mul, ← smul_monomial, map_smul,
    ← X, evenEval_X, smul_eq_zero] at h0
  refine hne c n (by simp only [kappaWeight] at hnd; omega) ?_
  exact of_injective (β := Graded k (Γ c)) _ ((h0.resolve_left hν).trans (map_zero _).symm)

end StableMappingClass
