/-
A bilinear form on smooth functions bounded between the supremum and the mean is bounded in
square mean.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Square mean bounds of bilinear forms on smooth functions

Let `B` be a bilinear form on the smooth functions on a compact manifold with values in an inner
product space `V` of dimension `n`, with `|B b c| ≤ K ‖b‖_∞ ‖c‖₁` and `|B b c| ≤ K ‖b‖₁ ‖c‖_∞`.
On the functions `∑ ρ k • v k` of a partition of unity `ρ` the form is a matrix with row and
column sums at most `n K ∫ ρ k`, so the test of Schur gives `|B b c| ≤ n K ‖b‖₂ ‖c‖₂` there,
hence for all smooth functions.

## Main result

* `Manifold.abs_bilinear_le_sqrt_integral_sq`.
-/

open Set Module MeasureTheory Filter Topology Function
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
/-- A form which is additive and homogeneous in the first argument on smooth functions takes
finite combinations to combinations. -/
theorem bilinear_sum_smul_left {B : (M → V) → ℝ}
    (hadd : ∀ b b', ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ b' → B (b + b') = B b + B b')
    (hsmul : ∀ (r : ℝ) b, ContMDiff I 𝓘(ℝ, V) ∞ b → B (r • b) = r * B b)
    {α : Type*} (s : Finset α) (r : α → ℝ) {f : α → M → V}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f a)) :
    ContMDiff I 𝓘(ℝ, V) ∞ (∑ a ∈ s, r a • f a) ∧
      B (∑ a ∈ s, r a • f a) = ∑ a ∈ s, r a * B (f a) := by
  classical
  have hs : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (r a • f a) := fun a =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r a)).smul (hf a)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact contMDiff_const, ?_⟩
    have h := hsmul 0 (fun _ => 0) contMDiff_const
    rw [zero_smul, zero_mul] at h
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hs a).add ih.1, by rw [hadd _ _ (hs a) ih.1, hsmul _ _ (hf a), ih.2]⟩

/-- **The test of Schur on smooth functions.**  A bilinear form bounded by the supremum of one
argument times the mean of the other, both ways, is bounded in square mean. -/
theorem abs_bilinear_le_sqrt_integral_sq (ν : Measure M) [IsFiniteMeasure ν]
    {B : (M → V) → (M → V) → ℝ}
    (hadd₁ : ∀ b b' c, ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ b' →
      ContMDiff I 𝓘(ℝ, V) ∞ c → B (b + b') c = B b c + B b' c)
    (hsmul₁ : ∀ (r : ℝ) b c, ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ c →
      B (r • b) c = r * B b c)
    (hadd₂ : ∀ b c c', ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ c →
      ContMDiff I 𝓘(ℝ, V) ∞ c' → B b (c + c') = B b c + B b c')
    (hsmul₂ : ∀ (r : ℝ) b c, ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ c →
      B b (r • c) = r * B b c)
    {K : ℝ} (hK : 0 ≤ K)
    (hleft : ∀ b c (R : ℝ), ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ c →
      (∀ x, ‖b x‖ ≤ R) → |B b c| ≤ K * R * ∫ x, ‖c x‖ ∂ν)
    (hright : ∀ b c (R : ℝ), ContMDiff I 𝓘(ℝ, V) ∞ b → ContMDiff I 𝓘(ℝ, V) ∞ c →
      (∀ x, ‖c x‖ ≤ R) → |B b c| ≤ K * R * ∫ x, ‖b x‖ ∂ν)
    {b c : M → V} (hb : ContMDiff I 𝓘(ℝ, V) ∞ b) (hc : ContMDiff I 𝓘(ℝ, V) ∞ c) :
    |B b c| ≤ finrank ℝ V * K * Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂ν) *
      Real.sqrt (∫ x, ‖c x‖ ^ 2 ∂ν) := by
  classical
  set o := stdOrthonormalBasis ℝ V
  set n : ℝ := (finrank ℝ V : ℝ) with hn
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the bound up to `ε`
  have happrox : ∀ ε : ℝ, 0 < ε → |B b c| ≤ K * ε * (∫ x, ‖c x‖ ∂ν + ∫ x, (‖b x‖ + ε) ∂ν) +
      n * K * (Real.sqrt (∫ x, (‖b x‖ + ε) ^ 2 ∂ν) * Real.sqrt (∫ x, (‖c x‖ + ε) ^ 2 ∂ν)) := by
    intro ε hε
    set U : M → Set M := fun x => {y | ‖b y - b x‖ < ε ∧ ‖c y - c x‖ < ε} with hU
    have hUo : ∀ x, IsOpen (U x) := fun x =>
      (isOpen_lt (hb.continuous.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (hc.continuous.sub continuous_const).norm continuous_const)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ =>
      mem_iUnion.2 ⟨x, by simp [hU, hε]⟩
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := M))
      (fun k : t => U k) (fun k => hUo k) fun x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
    have hone : ∀ x, ∑ k, ρ k x = 1 := fun x => by
      rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
    have hρ0 : ∀ k x, 0 ≤ ρ k x := fun k x => ρ.nonneg k x
    -- the approximations
    set ap : (M → V) → M → V := fun f => ∑ k, fun x => ρ k x • f k with hap
    have haps : ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ (ap f) := fun f => by
      have h : ContMDiff I 𝓘(ℝ, V) ∞ fun x => ∑ k, ρ k x • f k :=
        contMDiff_finsetSum fun k _ => ((ρ k).contMDiff).smul contMDiff_const
      simpa [hap, Finset.sum_fn] using h
    have hnear : ∀ f : M → V, (∀ k : t, ∀ y ∈ U k, ‖f y - f k‖ < ε) →
        ∀ x, ‖f x - ap f x‖ ≤ ε ∧ ∑ k, ρ k x * ‖f k‖ ^ 2 ≤ (‖f x‖ + ε) ^ 2 := by
      intro f hf x
      have hk : ∀ k : t, ρ k x ≠ 0 → ‖f x - f k‖ < ε := fun k hk =>
        hf k x (hρ k (subset_tsupport _ hk))
      constructor
      · have h1 : f x - ap f x = ∑ k, ρ k x • (f x - f k) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone x, one_smul]
          simp [hap, Finset.sum_apply]
        rw [h1]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k, ‖ρ k x • (f x - f k)‖ ≤ ∑ k, ρ k x * ε := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hρ0 k x)]
              by_cases h0 : ρ k x = 0
              · simp [h0]
              · exact mul_le_mul_of_nonneg_left (hk k h0).le (hρ0 k x)
          _ = ε := by rw [← Finset.sum_mul, hone x, one_mul]
      · calc ∑ k, ρ k x * ‖f k‖ ^ 2 ≤ ∑ k, ρ k x * (‖f x‖ + ε) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases h0 : ρ k x = 0
              · simp [h0]
              · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hρ0 k x)
                have h2 := norm_le_norm_add_norm_sub (f x) (f k)
                have h3 := hk k h0
                linarith
          _ = (‖f x‖ + ε) ^ 2 := by rw [← Finset.sum_mul, hone x, one_mul]
    have hnb := hnear b fun k y hy => hy.1
    have hnc := hnear c fun k y hy => hy.2
    -- the matrix
    set e : t × Fin (finrank ℝ V) → M → V := fun p x => ρ p.1 x • o p.2 with he
    have hes : ∀ p, ContMDiff I 𝓘(ℝ, V) ∞ (e p) := fun p =>
      ((ρ p.1).contMDiff).smul contMDiff_const
    set v : t × Fin (finrank ℝ V) → ℝ := fun p => o.repr (b p.1) p.2 with hv
    set w : t × Fin (finrank ℝ V) → ℝ := fun p => o.repr (c p.1) p.2 with hw
    have hexp : ∀ f : M → V,
        ap f = ∑ p : t × Fin (finrank ℝ V), o.repr (f p.1) p.2 • e p := fun f => by
      funext x
      simp only [hap, he, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => rw [← o.sum_repr (f k), Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
    set m : t × Fin (finrank ℝ V) → t × Fin (finrank ℝ V) → ℝ := fun p q => B (e p) (e q) with hm
    set I₁ : t → ℝ := fun k => ∫ x, ρ k x ∂ν with hI
    have hnorm_e : ∀ p, ∫ x, ‖e p x‖ ∂ν = I₁ p.1 := fun p =>
      integral_congr_ae (ae_of_all _ fun x => by
        simp [he, norm_smul, abs_of_nonneg (hρ0 p.1 x)])
    have hsigned : ∀ (r : t × Fin (finrank ℝ V) → ℝ), (∀ p, |r p| ≤ 1) →
        ∀ x, ‖(∑ p, r p • e p) x‖ ≤ n := fun r hr x => by
      rw [Finset.sum_apply]
      calc ‖∑ p, (r p • e p) x‖ ≤ ∑ p : t × Fin (finrank ℝ V), ρ p.1 x := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            simp only [he, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
              o.norm_eq_one, mul_one, abs_of_nonneg (hρ0 p.1 x)]
            exact mul_le_of_le_one_left (hρ0 p.1 x) (hr p)
        _ = n := by
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, hone x, hn, mul_one]
    have hrow : ∀ p, ∑ q, |m p q| ≤ n * K * I₁ p.1 := fun p => by
      set r : t × Fin (finrank ℝ V) → ℝ := fun q => if 0 ≤ m p q then 1 else -1 with hr
      obtain ⟨hs, hB⟩ := bilinear_sum_smul_left (B := fun g => B (e p) g)
        (fun g g' hg hg' => hadd₂ _ _ _ (hes p) hg hg') (fun a g hg => hsmul₂ a _ _ (hes p) hg)
        Finset.univ r hes
      have h1 : ∑ q, |m p q| = B (e p) (∑ q, r q • e q) := by
        rw [hB]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [hr, hm]
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · rw [abs_of_neg (not_le.1 h)]; ring
      rw [h1]
      refine (le_abs_self _).trans ((hright _ _ n (hes p) hs (hsigned r fun q => ?_)).trans_eq ?_)
      · simp only [hr]; split_ifs <;> simp
      · rw [hnorm_e]; ring
    have hcol : ∀ q, ∑ p, |m p q| ≤ n * K * I₁ q.1 := fun q => by
      set r : t × Fin (finrank ℝ V) → ℝ := fun p => if 0 ≤ m p q then 1 else -1 with hr
      obtain ⟨hs, hB⟩ := bilinear_sum_smul_left (B := fun g => B g (e q))
        (fun g g' hg hg' => hadd₁ _ _ _ hg hg' (hes q)) (fun a g hg => hsmul₁ a _ _ hg (hes q))
        Finset.univ r hes
      have h1 : ∑ p, |m p q| = B (∑ p, r p • e p) (e q) := by
        rw [hB]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hr, hm]
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]
        · rw [abs_of_neg (not_le.1 h)]; ring
      rw [h1]
      refine (le_abs_self _).trans ((hleft _ _ n hs (hes q) (hsigned r fun p => ?_)).trans_eq ?_)
      · simp only [hr]; split_ifs <;> simp
      · rw [hnorm_e]; ring
    have hBap : B (ap b) (ap c) = ∑ p, ∑ q, v p * (w q * m p q) := by
      rw [hexp b, hexp c]
      obtain ⟨hs, -⟩ := bilinear_sum_smul_left (B := fun g => B g c)
        (fun g g' hg hg' => hadd₁ _ _ _ hg hg' hc) (fun a g hg => hsmul₁ a _ _ hg hc)
        Finset.univ w hes
      rw [(bilinear_sum_smul_left (B := fun g => B g (∑ q, w q • e q))
        (fun g g' hg hg' => hadd₁ _ _ _ hg hg' hs) (fun a g hg => hsmul₁ a _ _ hg hs)
        Finset.univ v hes).2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [(bilinear_sum_smul_left (B := fun g => B (e p) g)
        (fun g g' hg hg' => hadd₂ _ _ _ (hes p) hg hg') (fun a g hg => hsmul₂ a _ _ (hes p) hg)
        Finset.univ w hes).2, Finset.mul_sum]
    have hsq : ∀ f : M → V, (∀ x, ∑ k, ρ k x * ‖f k‖ ^ 2 ≤ (‖f x‖ + ε) ^ 2) → Continuous f →
        ∑ p : t × Fin (finrank ℝ V), o.repr (f p.1) p.2 ^ 2 * I₁ p.1 ≤
          ∫ x, (‖f x‖ + ε) ^ 2 ∂ν := fun f hf hfc => by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ k : t, ∑ a, o.repr (f k) a ^ 2 * I₁ k = ∫ x, ρ k x * ‖f k‖ ^ 2 ∂ν := fun k => by
        rw [integral_mul_const, ← Finset.sum_mul, mul_comm]
        congr 1
        rw [← o.repr.norm_map (f k), EuclideanSpace.norm_sq_eq]
        simp
      simp only [h1]
      rw [← integral_finsetSum _ fun k _ => hint ((ρ k).contMDiff.continuous.mul_const _)]
      exact integral_mono (hint (continuous_finsetSum _ fun k _ =>
        (ρ k).contMDiff.continuous.mul_const _)) (hint ((hfc.norm.add continuous_const).pow 2)) hf
    have hschur : |B (ap b) (ap c)| ≤ n * K * (Real.sqrt (∫ x, (‖b x‖ + ε) ^ 2 ∂ν) *
        Real.sqrt (∫ x, (‖c x‖ + ε) ^ 2 ∂ν)) := by
      have hnK : 0 ≤ n * K := mul_nonneg (Nat.cast_nonneg _) hK
      set P : ℝ := ∑ p, ∑ q, v p ^ 2 * |m p q| with hP
      set Q : ℝ := ∑ p, ∑ q, w q ^ 2 * |m p q| with hQ
      have hP1 : P ≤ n * K * ∫ x, (‖b x‖ + ε) ^ 2 ∂ν := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsq b (fun x => (hnb x).2) hb.continuous) hnK)
        rw [hP, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← Finset.mul_sum]
        calc v p ^ 2 * ∑ q, |m p q| ≤ v p ^ 2 * (n * K * I₁ p.1) :=
              mul_le_mul_of_nonneg_left (hrow p) (sq_nonneg _)
          _ = _ := by ring
      have hQ1 : Q ≤ n * K * ∫ x, (‖c x‖ + ε) ^ 2 ∂ν := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsq c (fun x => (hnc x).2) hc.continuous) hnK)
        rw [hQ, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← Finset.mul_sum]
        calc w q ^ 2 * ∑ p, |m p q| ≤ w q ^ 2 * (n * K * I₁ q.1) :=
              mul_le_mul_of_nonneg_left (hcol q) (sq_nonneg _)
          _ = _ := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
        (fun pq : (t × Fin (finrank ℝ V)) × (t × Fin (finrank ℝ V)) =>
          |v pq.1| * Real.sqrt |m pq.1 pq.2|)
        (fun pq => |w pq.2| * Real.sqrt |m pq.1 pq.2|)
      simp only [Finset.sum_product, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)] at hcs
      have hsum : |B (ap b) (ap c)| ≤
          ∑ p, ∑ q, |v p| * Real.sqrt |m p q| * (|w q| * Real.sqrt |m p q|) := by
        rw [hBap]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_))
        rw [abs_mul, abs_mul, mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _)]
        exact le_of_eq (by ring)
      have h2 : |B (ap b) (ap c)| ^ 2 ≤ (n * K) ^ 2 *
          ((∫ x, (‖b x‖ + ε) ^ 2 ∂ν) * ∫ x, (‖c x‖ + ε) ^ 2 ∂ν) :=
        calc |B (ap b) (ap c)| ^ 2 ≤ P * Q := (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans hcs
          _ ≤ _ * _ := mul_le_mul hP1 hQ1 (by positivity)
              (mul_nonneg hnK (integral_nonneg fun x => sq_nonneg _))
          _ = _ := by ring
      calc |B (ap b) (ap c)| = Real.sqrt (|B (ap b) (ap c)| ^ 2) :=
            (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt h2
        _ = _ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnK,
              Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
    -- the error
    have hd : ∀ {f : M → V}, ContMDiff I 𝓘(ℝ, V) ∞ f → ContMDiff I 𝓘(ℝ, V) ∞ (f - ap f) :=
      fun hf => hf.sub (haps _)
    have e1 : B b c = B (b - ap b) c + B (ap b) c := by
      rw [← hadd₁ _ _ _ (hd hb) (haps b) hc, sub_add_cancel]
    have e2 : B (ap b) c = B (ap b) (c - ap c) + B (ap b) (ap c) := by
      rw [← hadd₂ _ _ _ (haps b) (hd hc) (haps c), sub_add_cancel]
    have k1 := hleft _ _ ε (hd hb) hc fun x => (hnb x).1
    have k2 := hright _ _ ε (haps b) (hd hc) fun x => (hnc x).1
    have k3 : ∫ x, ‖ap b x‖ ∂ν ≤ ∫ x, (‖b x‖ + ε) ∂ν :=
      integral_mono (hint (haps b).continuous.norm)
        (hint (hb.continuous.norm.add continuous_const)) fun x => by
          have h2 := norm_le_norm_add_norm_sub (b x) (ap b x)
          have h3 := (hnb x).1
          linarith
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_nonneg hK hε.le)
    have h5 := abs_add_le (B (b - ap b) c) (B (ap b) (c - ap c) + B (ap b) (ap c))
    have h6 := abs_add_le (B (ap b) (c - ap c)) (B (ap b) (ap c))
    rw [e1, e2, mul_add]
    linarith
  -- the limit
  have hquad : ∀ f : M → V, Continuous f → ∀ ε : ℝ, ∫ x, (‖f x‖ + ε) ^ 2 ∂ν =
      ∫ x, ‖f x‖ ^ 2 ∂ν + 2 * ε * ∫ x, ‖f x‖ ∂ν + ε ^ 2 * ν.real univ := fun f hf ε => by
    have hpt : ∀ x, (‖f x‖ + ε) ^ 2 = (‖f x‖ ^ 2 + 2 * ε * ‖f x‖) + ε ^ 2 := fun x => by ring
    simp_rw [hpt]
    have hf2 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
    have hf1 : Continuous fun x => 2 * ε * ‖f x‖ := continuous_const.mul hf.norm
    rw [integral_add (hint (hf2.fun_add hf1)) (integrable_const _),
      integral_add (hint hf2) (hint hf1), integral_const_mul, integral_const, smul_eq_mul]
    ring
  have hlin : ∀ ε : ℝ, ∫ x, (‖b x‖ + ε) ∂ν = ∫ x, ‖b x‖ ∂ν + ε * ν.real univ := fun ε => by
    rw [integral_add (hint hb.continuous.norm) (integrable_const _), integral_const, smul_eq_mul]
    ring
  set G : ℝ → ℝ := fun ε => K * ε * (∫ x, ‖c x‖ ∂ν + (∫ x, ‖b x‖ ∂ν + ε * ν.real univ)) +
    n * K * (Real.sqrt (∫ x, ‖b x‖ ^ 2 ∂ν + 2 * ε * ∫ x, ‖b x‖ ∂ν + ε ^ 2 * ν.real univ) *
      Real.sqrt (∫ x, ‖c x‖ ^ 2 ∂ν + 2 * ε * ∫ x, ‖c x‖ ∂ν + ε ^ 2 * ν.real univ)) with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  have h : |B b c| ≤ G 0 :=
    ge_of_tendsto (b := |B b c|) (hGc.continuousWithinAt (s := Ioi 0)).tendsto
      (eventually_nhdsWithin_of_forall fun ε hε => by
        have h1 := happrox ε hε
        rwa [hquad b hb.continuous, hquad c hc.continuous, hlin] at h1)
  simpa [hG, mul_assoc] using h

end Manifold

end
