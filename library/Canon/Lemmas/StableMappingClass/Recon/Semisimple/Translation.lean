/-
The translate of a semisimple theory of degree zero on every moduli space.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Translation
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.KappaSeries

/-!
# The translate `Tω`

For a series `T(z) = ∑ T_k z^k` starting in degree two write `w_a` for the polynomial with
coefficients the `a`-th coordinates of `T_(k+1)`.  Then
`Tω_(g,n)(v) = ∑_a θ_a^(1-g) ∏ v_i(a) · ∑_m K(w_a, …, w_a) / m!`, on the whole moduli space.

## Main definitions

* `StableMappingClass.Recon.KappaFacts M`: the facts about the classes `κ` used.
* `StableMappingClass.Recon.translationValue f T N g n v`: the right hand side, with the
  polynomials cut off at `N`.

## Main results

* `StableMappingClass.Recon.translation_eq`: the formula.
* `StableMappingClass.Recon.isTranslation_translationValue`: existence.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- A product of linear combinations, expanded. -/
theorem prod_ofFn_sum_smul {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] : ∀ {m : ℕ} (c : Fin m → ι → ℂ) (x : Fin m → ι → A),
      (List.ofFn fun j => ∑ i, c j i • x j i).prod =
        ∑ k : Fin m → ι, (∏ j, c j (k j)) • (List.ofFn fun j => x j (k j)).prod
  | 0, c, x => by simp
  | m + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum_smul (fun j => c j.succ) fun j => x j.succ,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ fun p => by
      simp [List.ofFn_succ, Fin.prod_univ_succ, smul_smul, mul_comm]

/-- The facts about the classes `κ`: they are central, push-forwards of the products are given by
`kappaPush`, and their pullbacks. -/
structure KappaFacts (M : ModuliIntersectionData.{1}) : Prop where
  /-- The classes `κ` are central. -/
  commute : ∀ g n w (x : ComplexCohomology (M.space g n)), Commute (kappaPoly M g n w) x
  /-- `kappaPush` is the push-forward of products at forgotten points. -/
  push : ∀ g n (h : 2 < 2 * g + n) m W, IsPushforward (M.forgetMany h m) (M.integral g (n + m))
    (M.integral g n) (markProduct M g n W) (kappaPush M g n m W)
  /-- Relabelling fixes the classes `κ`. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) w,
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (kappaPoly M g n w) = kappaPoly M g n w
  /-- Forgetting takes off the new class `ψ`. -/
  forget : ∀ g n (h : 2 < 2 * g + n) w,
    ComplexCohomology.pullback (M.forget h) (kappaPoly M g n w) =
      kappaPoly M g (n + 1) w - Polynomial.aeval (M.psiClass (Fin.last n)) w
  /-- They are additive at a separating node. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ w,
    ComplexCohomology.pullback (M.glueSep h h').hom (kappaPoly M g n w) =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (kappaPoly M g₁ (n₁ + 1) w) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (kappaPoly M g₂ (n₂ + 1) w)
  /-- They pull back to themselves at a non-separating node. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g), 2 < 2 * g' + (n + 2) → ∀ w,
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (kappaPoly M g n w) =
      kappaPoly M g' (n + 2) w

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- A class of degree above the dimension vanishes. -/
theorem IntersectionFacts.eq_zero_of_isPureDegree (H : IntersectionFacts M)
    (h : 2 < 2 * g + n) {q : ℕ} {x : ComplexCohomology (M.space g n)} (hx : IsPureDegree q x)
    (hq : 2 * (3 * g + n - 3) < q) : x = 0 := by
  refine H.eq_zero_of_integral_mul g n h x fun y => ?_
  obtain ⟨s, hs⟩ := exists_sum_degreePart y
  rw [hs, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun p _ =>
    H.toIntegralFacts.eq_zero h (hx.mul (isPureDegree_degreePart p y)) (by omega)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  (f : Frame F)

/-- The polynomial of one coordinate of a translation, cut off at `N`. -/
def translationPoly (T : ℕ → V) (N : ℕ) (a : Fin f.rank) : Polynomial ℂ :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k (f.coord (T (k + 1)) a)

/-- The value of the translate. -/
def translationValue (T : ℕ → V) (N : ℕ) (g n : ℕ) (v : Fin n → V) :
    ComplexCohomology (M.space g n) :=
  ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
    ∑ m ∈ Finset.range (3 * g + n - 2), kappaSeries M g n (translationPoly f T N a) m

/-- One factor of the product that is pushed forward. -/
theorem aeval_X_mul_translationPoly (H : IntersectionFacts M) {T : ℕ → V} (hT : T 0 = 0)
    {N : ℕ} (h : 2 < 2 * g + n) (hN : 3 * g + n - 3 ≤ N) (j : Fin n) (a : Fin f.rank) :
    Polynomial.aeval (M.psiClass (g := g) j) (Polynomial.X * translationPoly f T N a) =
      ∑ k : Fin (3 * g + n - 2), f.coord (T k) a • M.psiClass j ^ (k : ℕ) := by
  rw [translationPoly, Finset.mul_sum, map_sum,
    Fin.sum_univ_eq_sum_range (fun k => f.coord (T k) a • M.psiClass (g := g) j ^ k)]
  simp only [Polynomial.X_mul_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def]
  have h0 : ∀ k, 3 * g + n - 2 ≤ k → M.psiClass (g := g) j ^ k = 0 := fun k hk =>
    H.eq_zero_of_isPureDegree h
      (IsPureDegree.pow (⟨M.psi j, rfl⟩ : IsPureDegree 2 (M.psiClass j)) k) (by omega)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show 3 * g + n - 3 ≤ N from hN))
    (fun k _ hk => by rw [h0 (k + 1) (by rw [Finset.mem_range] at hk; omega), smul_zero]),
    show 3 * g + n - 2 = (3 * g + n - 3) + 1 by omega, Finset.sum_range_succ']
  simp [hT]

/-- The push-forward of one term of the translate. -/
theorem isPushforward_translationTerm (H : IntersectionFacts M) (K : KappaFacts M) {T : ℕ → V}
    (hT : T 0 = 0) (h : 2 < 2 * g + n) {N : ℕ} (hN : 2 * (3 * g + n) ≤ N) (v : Fin n → V)
    (m : Fin (3 * g + n - 2)) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v)
      (∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
        kappaPush M g n m fun _ => translationPoly f T N a) := by
  classical
  have hm : 2 < 2 * g + (n + (m : ℕ)) := by omega
  have hterm : M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v =
      ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
        markProduct M g n (fun _ : Fin m => translationPoly f T N a) := by
    have e : ∀ a, markProduct M g n (fun _ : Fin m => translationPoly f T N a) =
        ∑ k : Fin (m : ℕ) → Fin (3 * g + n + (m : ℕ) - 2), (∏ j, f.coord (T (k j)) a) •
          (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod := fun a => by
      refine Eq.trans ?_ (prod_ofFn_sum_smul
        (fun _ (i : Fin (3 * g + n + (m : ℕ) - 2)) => f.coord (T i) a)
        fun j i => M.psiClass (Fin.natAdd n j) ^ (i : ℕ))
      rw [markProduct]
      congr 2
      funext j
      rw [aeval_X_mul_translationPoly f H hT hm (by have := m.2; omega)]
      exact Fintype.sum_equiv (finCongr (by omega)) _ _ fun k => rfl
    simp only [e, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, translationTerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [H.hasTQFTValues f g (n + m) hm, smul_mul_assoc, one_mul, ← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.prod_univ_add, mul_assoc]
  rw [hterm]
  exact IsPushforward.sum fun a _ => IsPushforward.smul _ (K.push g n h m _)

/-- The value is the sum of the push-forwards. -/
theorem translationValue_eq_sum (T : ℕ → V) (N : ℕ) (v : Fin n → V) :
    translationValue f T N g n v =
      ∑ m : Fin (3 * g + n - 2), ((Nat.factorial m : ℂ))⁻¹ •
        ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
          kappaPush M g n m fun _ => translationPoly f T N a := by
  simp only [translationValue, Finset.smul_sum, kappaSeries]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (3 * g + n - 2))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun m => (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
    ((m.factorial : ℂ))⁻¹ • kappaPush M g n m fun _ => translationPoly f T N a]
  exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

/-- **The translate on every moduli space.** -/
theorem translation_eq (H : IntersectionFacts M) (K : KappaFacts M) {T : ℕ → V}
    (hT : ∀ j < 2, T j = 0)
    {Θ : M.ClassFamily V} (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (h : 2 < 2 * g + n) {N : ℕ} (hN : 2 * (3 * g + n) ≤ N) (v : Fin n → V) :
    Θ g n v = translationValue f T N g n v := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  rw [hv, translationValue_eq_sum]
  exact Finset.sum_congr rfl fun m _ => congrArg _ <|
    H.pushforward_unique (hβ m) (isPushforward_translationTerm f H K (hT 0 two_pos) h hN v m)

/-- **The translate exists.** -/
theorem isTranslation_translationValue (H : IntersectionFacts M) (K : KappaFacts M) {T : ℕ → V}
    (hT : ∀ j < 2, T j = 0) : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n))
      fun g n v => translationValue f T (2 * (3 * g + n)) g n v := by
  refine FurtherNotions.GiventalAction.isTranslation_of_sum F.isDeligneMumford (hT 0 two_pos)
    F.degreeZero.mem_naturalFamilies fun g n h v => ?_
  let β : ℕ → ComplexCohomology (M.space g n) := fun m =>
    if m < 3 * g + n - 2 then ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
      kappaPush M g n m fun _ => translationPoly f T (2 * (3 * g + n)) a else 0
  refine ⟨3 * g + n - 2, β, fun m => ?_, fun m hm => if_neg (by omega), ?_⟩
  · by_cases hm : m < 3 * g + n - 2
    · simp only [β, if_pos hm]
      exact isPushforward_translationTerm f H K (hT 0 two_pos) h le_rfl v ⟨m, hm⟩
    · simp only [β, if_neg hm]
      exact fun y => by
        rw [zero_mul, map_zero, H.toIntegralFacts.integral_translationTerm_mul hT h (by omega) v]
  · refine (translationValue_eq_sum f T _ v).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun m => (Nat.factorial m : ℂ)⁻¹ • β m)]
    exact Finset.sum_congr rfl fun m _ => by simp only [β, if_pos m.2]

end StableMappingClass.Recon
