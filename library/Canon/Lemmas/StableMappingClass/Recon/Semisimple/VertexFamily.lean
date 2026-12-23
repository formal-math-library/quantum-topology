/-
The translate as a family of multilinear classes, and its laws.
-/
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.DegreeBound
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.TangentFamily

/-!
# The laws of the translate

The translate `Tω` of a semisimple theory of degree zero obeys both gluing laws, and forgetting
the last point pulls `Tω(v)` back to `∑_k Tω(v, c_k) ψ^k` for `c(z) = 1 - T(z)/z`, on the whole
moduli space.

## Main definitions

* `StableMappingClass.Recon.translationFamily f T`: the family.

## Main results

* `isGluingFamily_translationFamily`: the gluing laws.
* `pullback_forget_translationFamily`: forgetting.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F)

/-- The series of one idempotent. -/
def translationClass (T : ℕ → V) (g n : ℕ) (a : Fin f.rank) : ComplexCohomology (M.space g n) :=
  ∑ m ∈ Finset.range (3 * g + n - 2),
    kappaSeries M g n (translationPoly f T (2 * (3 * g + n)) a) m

/-- The translate as a family of multilinear classes. -/
def translationFamily (T : ℕ → V) (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
  ∑ a, f.theta a ^ (1 - (g : ℤ)) •
    ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap
      (fun _ => (LinearMap.proj a).comp f.coord.toLinearMap)).smulRight (translationClass f T g n a)

/-- Its values. -/
theorem translationFamily_apply (T : ℕ → V) (g n : ℕ) (v : Fin n → V) :
    translationFamily f T g n v =
      ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) • translationClass f T g n a := by
  simp [translationFamily, smul_smul]

/-- It is the value of the translate. -/
theorem translationFamily_eq_translationValue (T : ℕ → V) (g n : ℕ) (v : Fin n → V) :
    translationFamily f T g n v = translationValue f T (2 * (3 * g + n)) g n v :=
  translationFamily_apply f T g n v

/-- A product of sums, cut off and summed by the total index. -/
theorem sum_range_sum_antidiagonal {X : Type 1} [TopologicalSpace X] {A B : ℕ}
    (x y : ℕ → ComplexCohomology X) (hx : ∀ m, A ≤ m → x m = 0) (hy : ∀ m, B ≤ m → y m = 0) :
    ∑ m ∈ Finset.range (A + B), ∑ p ∈ antidiagonal m, x p.1 * y p.2 =
      (∑ m ∈ Finset.range A, x m) * ∑ m ∈ Finset.range B, y m := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
  refine (Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_).symm
  · intro p hp _
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show p.1 + p.2 < A + B by omega), by simp⟩
  · intro p _ _ q _ _ hpq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    exact hpq.2
  · rintro ⟨m, p⟩ hp hne
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨-, rfl⟩ := hp
    refine ⟨p, Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, hne, rfl⟩
    · by_contra hc
      exact hne (show x p.1 * y p.2 = 0 by rw [hx _ (by omega), zero_mul])
    · by_contra hc
      exact hne (show x p.1 * y p.2 = 0 by rw [hy _ (by omega), mul_zero])
  · intros; rfl

/-- The two coordinates of dual bases contract to `1 / θ`. -/
theorem sum_coord_mul_coord_dualBasis {r : ℕ} (b : Module.Basis (Fin r) ℂ V) (a c : Fin f.rank) :
    ∑ i, f.coord (b i) a * f.coord (F.pairing.dualBasis F.pairing_nondegenerate b i) c =
      if a = c then (f.theta a)⁻¹ else 0 := by
  classical
  have hb : f.basis a = ∑ i, (f.theta a * f.coord (b i) a) •
      F.pairing.dualBasis F.pairing_nondegenerate b i := by
    conv_lhs => rw [← (F.pairing.dualBasis F.pairing_nondegenerate b).sum_repr (f.basis a)]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, f.pairing_eq,
      Finset.sum_eq_single a (fun x _ hx => by simp [f.coord_basis, hx]) (by simp)]
    simp [f.coord_basis]
  have h := congrArg (fun y => f.coord y c) hb
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, f.coord_basis] at h
  refine mul_left_cancel₀ (f.theta_ne_zero a) (h.symm.trans ?_)
  rcases eq_or_ne a c with rfl | hac
  · simp [f.theta_ne_zero a]
  · simp [hac, hac.symm]

/-- A pullback of a class `κ` is central. -/
theorem commute_pullback_kappaPoly (H : IntersectionFacts M) {X : Type 1} [TopologicalSpace X]
    {g n : ℕ} (b : C(X, M.space g n)) (w : Polynomial ℂ) (x : ComplexCohomology X) :
    Commute (ComplexCohomology.pullback b (kappaPoly M g n w)) x := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_left hq
  | monomial j c =>
    rw [kappaPoly_monomial, map_smul]
    obtain ⟨a, ha⟩ := IsPureDegree.pullback b
      (isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul j g n)
    rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
    exact (commute_of_even ℂ (even_two_mul j) a x).smul_left c

variable {T : ℕ → V} (H : IntersectionFacts M) (K : KappaFacts M) (hT0 : T 0 = 0) (hT1 : T 1 = 0)

include H K hT0 hT1

/-- **The family is the translate.** -/
theorem isTranslation_translationFamily :
    M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n))
      fun g n => ⇑(translationFamily f T g n) :=
  FurtherNotions.GiventalAction.isTranslation_congr (fun _ _ _ => rfl)
    (fun g n _ => funext fun v => (translationFamily_eq_translationValue f T g n v).symm)
    (isTranslation_translationValue f H K fun j hj => by interval_cases j <;> assumption)

/-- The family with any cut-offs that are large enough. -/
theorem translationFamily_eq {g n : ℕ} (h : 2 < 2 * g + n) {N L : ℕ} (hN : 2 * (3 * g + n) ≤ N)
    (hL : 3 * g + n - 2 ≤ L) (v : Fin n → V) :
    translationFamily f T g n v = ∑ a, (f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a) •
      ∑ m ∈ Finset.range L, kappaSeries M g n (translationPoly f T N a) m := by
  have hT : ∀ j < 2, T j = 0 := fun j hj => by interval_cases j <;> assumption
  rw [translationFamily_eq_translationValue,
    ← translation_eq f H K hT (isTranslation_translationValue f H K hT) h le_rfl v,
    translation_eq f H K hT (isTranslation_translationValue f H K hT) h hN v, translationValue]
  exact Finset.sum_congr rfl fun a _ => by
    rw [sum_range_kappaSeries H K h (X_dvd_translationPoly f hT1 N a) hL]

/-- **Forgetting the last point.** -/
theorem pullback_forget_translationFamily {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    ComplexCohomology.pullback (M.forget h) (translationFamily f T g n v) =
      ∑ k : Fin (3 * g + (n + 1) - 2),
        translationFamily f T g (n + 1)
          (Fin.snoc v ((if (k : ℕ) = 0 then F.unit else 0) - T (k + 1))) *
        M.psiClass (Fin.last n) ^ (k : ℕ) := by
  classical
  have h' : 2 < 2 * g + (n + 1) := by omega
  let N := 2 * (3 * g + (n + 1))
  let M' := 3 * g + n - 2
  let ψ : ComplexCohomology (M.space g (n + 1)) := M.psiClass (Fin.last n)
  have hψ : ∀ x, Commute ψ x := commute_psiClass M (Fin.last n)
  have hterm : ∀ a,
      ComplexCohomology.pullback (M.forget h)
          (∑ m ∈ Finset.range (M' + 2), kappaSeries M g n (translationPoly f T N a) m) =
        (∑ m ∈ Finset.range (M' + 1), kappaSeries M g (n + 1) (translationPoly f T N a) m) *
          (1 - Polynomial.aeval ψ (translationPoly f T N a)) := fun a => by
    rw [map_sum, Finset.sum_congr rfl fun m _ =>
      pullback_kappaSeries_forget (K.commute g n) (M.forget h) (K.commute g (n + 1)) hψ
        (K.forget g n h) _ m, IsExpSeq.sum_range_mul_one_neg, add_eq_left]
    exact H.eq_zero_of_isDegreeGE h'
      (isDegreeGE_kappaSeries H K (X_dvd_translationPoly f hT1 N a) _)
      (by simp only [M']; omega)
  have hc : ∀ a, ∑ k : Fin (3 * g + (n + 1) - 2),
      f.coord ((if (k : ℕ) = 0 then F.unit else 0) - T (k + 1)) a • ψ ^ (k : ℕ) =
        1 - Polynomial.aeval ψ (translationPoly f T N a) := fun a => by
    simp only [map_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (3 * g + (n + 1) - 2))]
      · simp [f.coord_unit]
      · intro k _ hk
        rw [if_neg fun h0 => hk (Fin.ext h0), map_zero, Pi.zero_apply, zero_smul]
      · simp
    · rw [translationPoly, map_sum,
        Fin.sum_univ_eq_sum_range fun k => f.coord (T (k + 1)) a • ψ ^ k]
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def]
      refine Finset.sum_subset (Finset.range_subset_range.2 (by simp only [N]; omega))
        fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [H.eq_zero_of_isPureDegree h'
        (IsPureDegree.pow (⟨M.psi _, rfl⟩ : IsPureDegree 2 ψ) k) (by omega), smul_zero]
  rw [translationFamily_eq f H K hT0 hT1 h (N := N) (L := M' + 2) (by simp only [N]; omega)
    (by omega), map_sum]
  simp only [translationFamily_eq f H K hT0 hT1 h' (N := N) (L := M' + 1) le_rfl
    (by simp only [M']; omega), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, hterm, ← hc, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_smul, smul_mul_assoc]
  congr 1
  simp [Fin.prod_univ_castSucc, mul_assoc]

/-- **The gluing laws.** -/
theorem isGluingFamily_translationFamily :
    IsGluingFamily F.pairing F.pairing_nondegenerate (translationFamily f T) where
  relabel g n h σ v := by
    rw [translationFamily_apply, translationFamily_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Fintype.prod_equiv σ (fun i => f.coord ((v ∘ σ) i) a) (fun i => f.coord (v i) a)
      fun _ => rfl]
    refine congrArg _ ?_
    rw [translationClass, map_sum]
    exact Finset.sum_congr rfl fun m _ =>
      pullback_kappaSeries_eq (K.commute g n) _ (K.commute g n) (K.relabel g n h σ) _ m
  glueNonsep g g' n hg _ hs r b v := by
    classical
    subst hg
    have h : 2 < 2 * (g' + 1) + n := by omega
    simp only [translationFamily_eq f H K hT0 hT1 hs (N := 2 * (3 * (g' + 1) + (n + 2)))
      (L := 3 * (g' + 1) + n - 2) (by omega) (by omega)]
    rw [translationFamily_eq f H K hT0 hT1 h (N := 2 * (3 * (g' + 1) + (n + 2)))
      (L := 3 * (g' + 1) + n - 2) (by omega) le_rfl, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_sum, Finset.sum_congr rfl fun m _ =>
      pullback_kappaSeries_eq (K.commute _ _) _ (K.commute _ _) (K.glueNonsep _ _ n rfl hs) _ m,
      ← Finset.sum_smul]
    congr 1
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [← mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => mul_assoc _ _ _, ← Finset.mul_sum,
      sum_coord_mul_coord_dualBasis, if_pos rfl]
    rw [show f.theta a ^ (1 - (g' : ℤ)) = f.theta a ^ (1 - ((g' + 1 : ℕ) : ℤ)) * f.theta a by
      rw [← zpow_add_one₀ (f.theta_ne_zero a)]; push_cast; ring_nf]
    field_simp [f.theta_ne_zero a]
  glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b v := by
    classical
    subst hg hn
    have h : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
    let N := 2 * (3 * (g₁ + g₂) + (n₁ + n₂) + 2)
    let A := 3 * g₁ + (n₁ + 1) - 2
    let B := 3 * g₂ + (n₂ + 1) - 2
    simp only [translationFamily_eq f H K hT0 hT1 h₁ (N := N) (L := A)
        (by simp only [N]; omega) le_rfl,
      translationFamily_eq f H K hT0 hT1 h₂ (N := N) (L := B) (by simp only [N]; omega) le_rfl]
    rw [translationFamily_eq f H K hT0 hT1 h (N := N) (L := A + B) (by simp only [N]; omega)
      (by simp only [A, B]; omega), map_sum]
    simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · rw [← Finset.sum_smul, ← Finset.sum_mul_sum, Finset.sum_congr rfl fun m _ =>
        pullback_kappaSeries_sum (K.commute _ _) _ _ _ (K.commute _ _) (K.commute _ _)
          (commute_pullback_kappaPoly H _) (K.glueSep _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂) _ m]
      refine (congrArg _ (sum_range_sum_antidiagonal (A := A) (B := B)
        (fun m => ComplexCohomology.pullback _ (kappaSeries M g₁ (n₁ + 1) _ m))
        (fun m => ComplexCohomology.pullback _ (kappaSeries M g₂ (n₂ + 1) _ m)) ?_ ?_)).trans ?_
      rotate_right
      · congr 1
        simp only [Fin.prod_univ_castSucc, Fin.prod_univ_add, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.cast_refl, id_eq]
        have h1 : f.theta a ^ (1 - (g₁ : ℤ)) * (f.theta a ^ (1 - (g₂ : ℤ)) * (f.theta a)⁻¹) =
            f.theta a ^ (1 - ((g₁ + g₂ : ℕ) : ℤ)) := by
          rw [← zpow_neg_one, ← zpow_add₀ (f.theta_ne_zero a), ← zpow_add₀ (f.theta_ne_zero a)]
          congr 1
          push_cast
          ring
        rw [← h1]
        have h2 := sum_coord_mul_coord_dualBasis f b a a
        rw [if_pos rfl] at h2
        rw [← h2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      · intro m hm
        rw [H.eq_zero_of_isDegreeGE h₁ (isDegreeGE_kappaSeries H K
          (X_dvd_translationPoly f hT1 N a) m) (by simp only [A] at hm; omega), map_zero]
      · intro m hm
        rw [H.eq_zero_of_isDegreeGE h₂ (isDegreeGE_kappaSeries H K
          (X_dvd_translationPoly f hT1 N a) m) (by simp only [B] at hm; omega), map_zero]
    · intro c _ hc
      rw [← Finset.sum_smul]
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      refine smul_eq_zero_of_left ?_ _
      have h2 := sum_coord_mul_coord_dualBasis f b a c
      rw [if_neg hc.symm] at h2
      rw [← mul_zero (f.theta a ^ (1 - (g₁ : ℤ)) *
        (∏ x, f.coord (v (Fin.cast rfl (Fin.castAdd n₂ x))) a) *
        (f.theta c ^ (1 - (g₂ : ℤ)) * ∏ x, f.coord (v (Fin.cast rfl (Fin.natAdd n₁ x))) c)),
        ← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp

end StableMappingClass.Recon
