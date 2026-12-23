import Canon.Lemmas.VonNeumann.FiniteFactor.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases

/-!
# Uniform partitions at independent sites of a finite factor

Let a finite factor on a separable space contain at every site `n` a partition of the identity
into `N` equivalent projections, with everything at one site commuting with everything at
another. If one member tends weakly to a scalar along far sites, the scalar is `1 / N`.

Otherwise the average over many far sites is bounded away from the scalar outside a part of the
product partition that is small by Chebyshev's inequality. These small parts tend strongly to one
and fit under mutually orthogonal projections that miss a nonzero one, so some injective element
of the algebra has a range that is not dense; its polar part is then a non-unitary isometry.

## Main results

* `VonNeumannAlgebra.IsFiniteFactor.eq_inv_card`: the weak limit of a member is `1 / N`.
-/

open Filter Topology
open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : VonNeumannAlgebra H}

/-- The squared norm of a combination of orthogonal projections at a vector. -/
theorem norm_sq_sum_smul_apply {κ : Type*} (s : Finset κ) {P : κ → H →L[ℂ] H}
    (hP : ∀ a ∈ s, IsStarProjection (P a)) (hPP : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → P a * P b = 0)
    (d : κ → ℂ) (ξ : H) :
    ‖(∑ a ∈ s, d a • P a) ξ‖ ^ 2 = ∑ a ∈ s, ‖d a‖ ^ 2 * ‖P a ξ‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have horth : ⟪(d a • P a) ξ, (∑ b ∈ t, d b • P b) ξ⟫_ℂ = 0 := by
      rw [sum_apply, inner_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (hP a (Finset.mem_insert_self a t)).isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        hPP a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) fun h => hat (h ▸ hb)]
      simp
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
        (fun b hb b' hb' => hPP b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb')),
      smul_apply, norm_smul, mul_pow]

/-- An injective element of a finite factor has dense range: an operator that kills the range is
zero. -/
theorem IsFiniteFactor.eq_zero_of_mul_eq_zero (hM : M.IsFiniteFactor) {x r : H →L[ℂ] H}
    (hxM : x ∈ M) (hx : ∀ ξ, x ξ = 0 → ξ = 0) (hr : r * x = 0) : r = 0 := by
  set a := CFC.sqrt (star x * x) with ha
  have h0 : (0 : H →L[ℂ] H) ≤ star x * x := star_mul_self_nonneg x
  have haM : a ∈ M := by
    rw [ha, CFC.sqrt_eq_real_sqrt (star x * x) h0, cfcₙ_eq_cfc]
    exact cfc_mem M (mul_mem (star_mem hxM) hxM) _
  have has : star a = a := (CFC.sqrt_nonneg (star x * x)).isSelfAdjoint.star_eq
  have haa : star a * a = star x * x := by rw [has, ha, CFC.sqrt_mul_sqrt_self _ h0]
  have hnorm : ∀ ξ, ‖a ξ‖ = ‖x ξ‖ := fun ξ => by
    have e : ∀ T : H →L[ℂ] H, ⟪T ξ, T ξ⟫_ℂ = ⟪ξ, (star T * T) ξ⟫_ℂ := fun T => by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪a ξ, a ξ⟫_ℂ = ⟪x ξ, x ξ⟫_ℂ := by rw [e, e, haa]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)
  have hdense : DenseRange a.toLinearMap := by
    rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro ξ hξ
    refine hx ξ (norm_eq_zero.1 ?_)
    have h1 : ⟪a ξ, a ξ⟫_ℂ = 0 := by
      nth_rw 2 [← has]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ ξ).1 hξ _ ⟨a ξ, rfl⟩
    rw [← hnorm, norm_eq_zero]
    exact inner_self_eq_zero.1 h1
  set w : H →L[ℂ] H := x.toLinearMap.extendOfNorm a.toLinearMap with hw
  have hwa : ∀ ξ, w (a ξ) = x ξ := fun ξ =>
    LinearMap.extendOfNorm_eq hdense ⟨1, fun η => by simpa using (hnorm η).ge⟩ ξ
  have hwM : w ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    refine ContinuousLinearMap.ext fun v => ?_
    refine hdense.induction_on (p := fun v => (g * w) v = (w * g) v) v
      (isClosed_eq (g * w).continuous (w * g).continuous) fun ξ => ?_
    show g (w (a ξ)) = w (g (a ξ))
    have ha' := congrArg (fun T : H →L[ℂ] H => T ξ) ((mem_iff_forall_commutant M).1 haM g hg)
    have hx' := congrArg (fun T : H →L[ℂ] H => T ξ) ((mem_iff_forall_commutant M).1 hxM g hg)
    simp only [mul_apply_eq_comp] at ha' hx'
    rw [hwa, hx', ha', hwa]
  have hiso : ∀ v, ‖w v‖ = ‖v‖ := fun v =>
    hdense.induction_on (p := fun v => ‖w v‖ = ‖v‖) v
      (isClosed_eq w.continuous.norm continuous_norm) fun ξ => by
        show ‖w (a ξ)‖ = ‖a ξ‖
        rw [hwa, hnorm]
  have h2 := hM.mul_star_eq_one w hwM (w.norm_map_iff_adjoint_comp_self.1 hiso)
  have h3 : r * w = 0 := ContinuousLinearMap.ext fun v =>
    hdense.induction_on (p := fun v => (r * w) v = (0 : H →L[ℂ] H) v) v
      (isClosed_eq (r * w).continuous continuous_const) fun ξ => by
        show r (w (a ξ)) = 0
        rw [hwa]
        exact congrArg (fun T : H →L[ℂ] H => T ξ) hr
  rw [← mul_one r, ← h2, ← mul_assoc, h3, zero_mul]

/-- Chebyshev's count: the occurrences of one of `N` letters in the words of length `k` have
squared deviation at most `k N ^ k` in total from `k / N`. -/
theorem sum_sq_count_sub_le (a₀ : ι) (k : ℕ) :
    ∑ g : Fin k → ι, (∑ i, ((if g i = a₀ then 1 else 0) - (Fintype.card ι : ℝ)⁻¹)) ^ 2 ≤
      k * (Fintype.card ι : ℝ) ^ k := by
  have : Nonempty ι := ⟨a₀⟩
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set z : ι → ℝ := fun a => (if a = a₀ then 1 else 0) - N⁻¹ with hz
  have hz0 : ∑ a, z a = 0 := by
    simp only [hz, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hN, mul_inv_cancel₀ (by linarith), sub_self]
  have hz2 : ∑ a, z a ^ 2 ≤ N := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans (by simp [hN])
    have h1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have h2 : 0 ≤ N⁻¹ := by positivity
    simp only [hz]
    split_ifs <;> nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp]
    simp only [Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    set T : (Fin k → ι) → ℝ := fun g => ∑ i, z (g i) with hT
    show ∑ a, ∑ g, (z a + T g) ^ 2 ≤ _
    have ih' : ∑ g, T g ^ 2 ≤ k * N ^ k := ih
    have e : ∑ a, ∑ g, (z a + T g) ^ 2 = N ^ k * ∑ a, z a ^ 2 + N * ∑ g, T g ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← hN]
      rw [← Finset.mul_sum]
      have : ∑ a, ∑ g, 2 * z a * T g = 0 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hz0]
        simp
      rw [this, add_zero]
    rw [e, pow_succ N k, Nat.cast_succ]
    have hk : 0 ≤ N ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hz2 hk, mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ N)]

/-- The product of one member from each site of a finite list. -/
def atom (e : ℕ → ι → H →L[ℂ] H) {k : ℕ} (s : Fin k → ℕ) (g : Fin k → ι) : H →L[ℂ] H :=
  (List.ofFn fun i => e (s i) (g i)).prod

/-- Partitions at independent sites of a von Neumann algebra. -/
structure IndependentSites (M : VonNeumannAlgebra H) (B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H))
    (e : ℕ → ι → H →L[ℂ] H) : Prop where
  /-- The sites lie in the algebra. -/
  le : ∀ n, B n ≤ M.toStarSubalgebra
  /-- Different sites commute. -/
  comm : ∀ n m, n ≠ m → ∀ x ∈ B n, ∀ y ∈ B m, x * y = y * x
  /-- Each site has a uniform partition. -/
  part : ∀ n, IsUniformPartition (B n) (e n)

namespace IndependentSites

variable {B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} {e : ℕ → ι → H →L[ℂ] H}

/-- The products over a list of distinct sites form a uniform partition in every algebra that
contains those sites, and refine each of the partitions. -/
theorem atom_partition (h : IndependentSites M B e) {k : ℕ} :
    ∀ (s : Fin k → ℕ), Function.Injective s → ∀ A : StarSubalgebra ℂ (H →L[ℂ] H),
      (∀ i, B (s i) ≤ A) → IsUniformPartition A (atom e s) ∧
        ∀ i a, e (s i) a = ∑ g, (if g i = a then (1 : ℂ) else 0) • atom e s g := by
  induction k with
  | zero =>
    intro s _ A _
    have h1 : ∀ g, atom e s g = 1 := fun g => by simp [atom]
    exact ⟨⟨fun g => by rw [h1]; exact .one _, fun a b hab => absurd (Subsingleton.elim a b) hab,
      by simp [h1], fun a b => by rw [h1, h1]; exact .refl (.one _) (one_mem A)⟩,
      fun i => i.elim0⟩
  | succ k ih =>
    intro s hs A hA
    set t : Fin k → ℕ := fun i => s i.succ
    have ht : Function.Injective t := hs.comp (Fin.succ_injective k)
    have hle : ∀ i, B (t i) ≤ A ⊓ StarSubalgebra.centralizer ℂ (B (s 0) : Set (H →L[ℂ] H)) :=
      fun i => le_inf (hA _) fun x hx => (StarSubalgebra.mem_centralizer_iff _).2 fun g hg =>
        have hne : s 0 ≠ t i := hs.ne (Fin.succ_ne_zero i).symm
        ⟨h.comm _ _ hne g hg x hx, h.comm _ _ hne _ (star_mem hg) x hx⟩
    obtain ⟨hpart, hsum⟩ := ih t ht _ hle
    have hprod := (h.part (s 0)).prod hpart (hA 0) inf_le_left fun x hx y hy =>
      ((StarSubalgebra.mem_centralizer_iff _).1 (StarSubalgebra.mem_inf.1 hy).2 x hx).1
    have hat : ∀ g, atom e s g = e (s 0) (g 0) * atom e t (fun i => g i.succ) := fun g => by
      simp [atom, t, List.ofFn_succ]
    refine ⟨?_, fun i a => ?_⟩
    · have h1 := hprod.reindex (Fin.consEquiv fun _ : Fin (k + 1) => ι).symm
      convert h1 using 1
      funext g
      exact hat g
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp]
    simp only [hat, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fintype.sum_prod_type]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, ite_smul, one_smul, zero_smul, ← Finset.mul_sum,
        Finset.sum_ite_irrel, Finset.sum_const_zero, hpart.sum_eq_one, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp only [Fin.cons_succ, ← mul_smul_comm, ← Finset.mul_sum, ← hsum, ← Finset.sum_mul,
        (h.part (s 0)).sum_eq_one, one_mul]
      rfl

/-- A product lies under each of its members. -/
theorem mul_atom (h : IndependentSites M B e) {k : ℕ} {s : Fin k → ℕ} (hs : Function.Injective s)
    (g : Fin k → ι) (i : Fin k) (a : ι) :
    e (s i) a * atom e s g = (if g i = a then (1 : ℂ) else 0) • atom e s g := by
  obtain ⟨hpart, hsum⟩ := h.atom_partition s hs M.toStarSubalgebra fun i => h.le _
  rw [hsum i a, Finset.sum_mul, Finset.sum_eq_single g
    (fun g' _ hg => by rw [smul_mul_assoc, hpart.mul_eq_zero g' g hg, smul_zero])
    (fun hg => absurd (Finset.mem_univ g) hg), smul_mul_assoc,
    (hpart.isStarProjection g).isIdempotentElem.eq]

omit [CompleteSpace H] [Fintype ι] [DecidableEq ι] in
/-- Far sites whose deviations from the weak limit are almost orthogonal at given vectors. -/
theorem exists_sites {l : Filter ℕ} [l.NeBot] (hl : l ≤ Filter.cofinite) (y : ℕ → H →L[ℂ] H)
    (c : ℂ) (hy : ∀ ξ η : H, Tendsto (fun n => ⟪ξ, y n η⟫_ℂ) l (𝓝 (c * ⟪ξ, η⟫_ℂ)))
    (F : Finset ℕ) (m : ℕ) (ξ : ℕ → H) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ s : Fin k → ℕ, Function.Injective s ∧ (∀ i, s i ∉ F) ∧ ∀ i j, i ≠ j → ∀ p ≤ m,
      ‖⟪y (s i) (ξ p) - c • ξ p, y (s j) (ξ p) - c • ξ p⟫_ℂ‖ ≤ ε := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨s, hs, hsF, hsε⟩ := ih
    have h1 : ∀ᶠ n in l, n ∉ F ∪ Finset.univ.image s :=
      hl ((Finset.finite_toSet _).compl_mem_cofinite)
    have h2 : ∀ᶠ n in l, ∀ i : Fin k, ∀ p ∈ Finset.range (m + 1),
        ‖⟪y (s i) (ξ p) - c • ξ p, y n (ξ p) - c • ξ p⟫_ℂ‖ ≤ ε := by
      refine eventually_all.2 fun i => (eventually_all_finset _).2 fun p _ => ?_
      set w := y (s i) (ξ p) - c • ξ p
      have h0 : Tendsto (fun n => ‖⟪w, y n (ξ p) - c • ξ p⟫_ℂ‖) l (𝓝 0) := by
        have := ((hy w (ξ p)).sub_const (c * ⟪w, ξ p⟫_ℂ)).norm
        rw [sub_self, norm_zero] at this
        simpa [inner_sub_right, inner_smul_right] using this
      exact h0.eventually_le_const hε
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hn1
    refine ⟨Fin.cons n s, Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hn1.2 i hi, hs⟩, ?_, ?_⟩
    · exact Fin.cases (by simpa using hn1.1) (by simpa using hsF)
    · intro i j hij p hp
      have hp' : p ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp)
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => rw [Fin.cons_zero, Fin.cons_succ, norm_inner_symm]; exact hn2 j p hp'
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [Fin.cons_zero, Fin.cons_succ]; exact hn2 i p hp'
        | succ j =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hsε i j (fun h' => hij (h' ▸ rfl)) p hp

/-- If the weak limit `c` of the member `a₀` is not `1 / N`, projections as small as a product
over `j + 1` given sites are almost one at given vectors. -/
theorem exists_small_projection (h : IndependentSites M B e) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ Filter.cofinite) (a₀ : ι) {c : ℂ}
    (hc : ∀ ξ η : H, Tendsto (fun n => ⟪ξ, e n a₀ η⟫_ℂ) l (𝓝 (c * ⟪ξ, η⟫_ℂ)))
    (hne : c ≠ (Fintype.card ι : ℂ)⁻¹) (ξ : ℕ → H) (j : ℕ) (g₁ : Fin (j + 1) → ι) :
    ∃ Q, IsStarProjection Q ∧
      ProjLE M.toStarSubalgebra Q (atom e (fun i : Fin (j + 1) => (i : ℕ)) g₁) ∧
      ∀ p ≤ j, ‖ξ p - Q (ξ p)‖ ≤ ((j : ℝ) + 1)⁻¹ := by
  classical
  set N := Fintype.card ι with hN
  set δ : ℝ := ‖c - (N : ℂ)⁻¹‖ / 2 with hδdef
  have hδ : 0 < δ := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  set C : ℝ := ∑ p ∈ Finset.range (j + 1), (1 + ‖c‖) * ‖ξ p‖ with hCdef
  set r : ℝ := δ * ((j : ℝ) + 1)⁻¹ with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (max ((N : ℝ) ^ (j + 1) / δ ^ 2) (2 * C ^ 2 / r ^ 2)))
  obtain ⟨hk1, hk2, hk3⟩ : 1 < (k : ℝ) ∧ (N : ℝ) ^ (j + 1) / δ ^ 2 < k ∧
      2 * C ^ 2 / r ^ 2 < k := by
    exact ⟨(le_max_left _ _).trans_lt hk,
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk⟩
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  obtain ⟨s, hs, hsF, hsε⟩ := exists_sites hl (fun n => e n a₀) c hc (Finset.range (j + 1)) j ξ
    (ε := r ^ 2 / 2) (by positivity) k
  set t : Fin (j + 1) → ℕ := fun i => (i : ℕ) with htdef
  -- the algebras of the two lists of sites
  set A₁ := M.toStarSubalgebra ⊓
    StarSubalgebra.centralizer ℂ (⋃ i, (B (t i) : Set (H →L[ℂ] H))) with hA₁
  have hsA : ∀ i, B (s i) ≤ A₁ := fun i => le_inf (h.le _) fun x hx =>
    (StarSubalgebra.mem_centralizer_iff _).2 fun g hg => by
      obtain ⟨i', hg⟩ := Set.mem_iUnion.1 hg
      have hne' : t i' ≠ s i := fun he => hsF i (Finset.mem_range.2 (he ▸ i'.2))
      exact ⟨h.comm _ _ hne' g hg x hx, h.comm _ _ hne' _ (star_mem hg) x hx⟩
  set A₂ := M.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ (A₁ : Set (H →L[ℂ] H)) with hA₂
  have htA : ∀ i, B (t i) ≤ A₂ := fun i => le_inf (h.le _) fun x hx =>
    (StarSubalgebra.mem_centralizer_iff _).2 fun g hg => by
      have key : ∀ g' ∈ A₁, g' * x = x * g' := fun g' hg' =>
        (((StarSubalgebra.mem_centralizer_iff _).1 (StarSubalgebra.mem_inf.1 hg').2 x
          (Set.mem_iUnion.2 ⟨i, hx⟩)).1).symm
      exact ⟨key g hg, key _ (star_mem hg)⟩
  obtain ⟨hE, hEsum⟩ := h.atom_partition s hs A₁ hsA
  obtain ⟨hF, -⟩ := h.atom_partition t Fin.val_injective A₂ htA
  have hEF := hE.prod hF (B := M.toStarSubalgebra) inf_le_left inf_le_left fun x hx y hy =>
    ((StarSubalgebra.mem_centralizer_iff _).1 (StarSubalgebra.mem_inf.1 hy).2 x hx).1
  -- the words with a frequency close to `c`
  set d : (Fin k → ι) → ℂ := fun g =>
    ((k : ℂ)⁻¹ * ∑ i, if g i = a₀ then (1 : ℂ) else 0) - c with hd
  set G : Finset (Fin k → ι) := Finset.univ.filter fun g => ‖d g‖ < δ with hG
  have hdev : ∀ g ∈ G, ((k : ℝ) * δ) ^ 2 ≤
      (∑ i, ((if g i = a₀ then 1 else 0) - (N : ℝ)⁻¹)) ^ 2 := fun g hg => by
    have h1 := (Finset.mem_filter.1 hg).2
    set D : ℝ := ∑ i, ((if g i = a₀ then 1 else 0) - (N : ℝ)⁻¹) with hD
    have h2 : (((k : ℝ)⁻¹ * D : ℝ) : ℂ) = d g + (c - (N : ℂ)⁻¹) := by
      simp only [hd, hD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast [apply_ite]
      field_simp
      ring
    have h3 : δ ≤ |(k : ℝ)⁻¹ * D| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
      have h4 := norm_sub_le (d g + (c - (N : ℂ)⁻¹)) (d g)
      rw [add_sub_cancel_left] at h4
      linarith
    rw [abs_mul, abs_inv, Nat.abs_cast, ← div_eq_inv_mul, le_div_iff₀ hk0] at h3
    rw [← sq_abs D]
    gcongr
    linarith
  have hcard : (G.card : ℝ) * (k * δ ^ 2) ≤ (N : ℝ) ^ k := by
    have h1 := (Finset.card_nsmul_le_sum G _ _ hdev).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (sum_sq_count_sub_le a₀ k))
    rw [nsmul_eq_mul, mul_pow, sq (k : ℝ)] at h1
    exact le_of_mul_le_mul_left (by linarith) hk0
  have hGN : G.card * N ^ (j + 1) ≤ N ^ k := by
    have h1 : (N : ℝ) ^ (j + 1) ≤ k * δ ^ 2 := ((div_lt_iff₀ (by positivity)).1 hk2).le
    exact_mod_cast (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg G.card)).trans hcard
  refine ⟨∑ g ∈ G, atom e s g, hE.isStarProjection_sum G, ?_, fun p hp => ?_⟩
  · have h1 := hEF.projLE_of_card_le (s := G ×ˢ Finset.univ) (t := Finset.univ ×ˢ {g₁})
      (by simpa [hN] using hGN)
    rw [Finset.sum_product, Finset.sum_product] at h1
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_singleton, hF.sum_eq_one,
      hE.sum_eq_one, mul_one, one_mul] at h1
    exact h1
  -- the average deviation
  set W : H := ∑ i, (e (s i) a₀ (ξ p) - c • ξ p) with hW
  have hWle : ‖W‖ ^ 2 ≤ k * C ^ 2 + (k : ℝ) ^ 2 * (r ^ 2 / 2) := by
    have hterm : ∀ i, ‖e (s i) a₀ (ξ p) - c • ξ p‖ ≤ C := fun i => by
      refine le_trans ?_ (Finset.single_le_sum (f := fun q => (1 + ‖c‖) * ‖ξ q‖)
        (fun q _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hp)))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, add_mul, one_mul]
      gcongr
      exact ((e (s i) a₀).le_of_opNorm_le ((h.part _).isStarProjection a₀).norm_le (ξ p)).trans
        (one_mul _).le
    calc ‖W‖ ^ 2 = (⟪W, W⟫_ℂ).re := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ ≤ ∑ i, ∑ i', ‖⟪e (s i) a₀ (ξ p) - c • ξ p, e (s i') a₀ (ξ p) - c • ξ p⟫_ℂ‖ := by
          refine (Complex.re_le_norm _).trans ?_
          rw [hW, sum_inner]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [inner_sum]
          exact norm_sum_le _ _
      _ ≤ ∑ i, ∑ i', ((if i = i' then C ^ 2 else 0) + r ^ 2 / 2) := by
          gcongr with i _ i' _
          split_ifs with hii
          · subst hii
            refine (norm_inner_le_norm _ _).trans ?_
            rw [← sq]
            have := pow_le_pow_left₀ (norm_nonneg _) (hterm i) 2
            nlinarith [sq_nonneg r]
          · rw [zero_add]
            exact hsε i i' hii p hp
      _ = k * C ^ 2 + (k : ℝ) ^ 2 * (r ^ 2 / 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hS : (k : ℂ)⁻¹ • W = (∑ g, d g • atom e s g) (ξ p) := by
    have h1 : ∑ i, e (s i) a₀ = ∑ g, (∑ i, if g i = a₀ then (1 : ℂ) else 0) • atom e s g := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hEsum i a₀
    have h2 : (∑ g, d g • atom e s g) = (k : ℂ)⁻¹ • ∑ i, e (s i) a₀ - c • 1 := by
      rw [h1, ← hE.sum_eq_one, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [hd, sub_smul, smul_smul]
    rw [h2, sub_apply, smul_apply, smul_apply, one_apply_eq_self, sum_apply, hW,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hk0', one_smul]
  have hout : ξ p - (∑ g ∈ G, atom e s g) (ξ p) = (∑ g ∈ Gᶜ, (1 : ℂ) • atom e s g) (ξ p) := by
    conv_lhs =>
      arg 1
      rw [show ξ p = (1 : H →L[ℂ] H) (ξ p) from rfl, ← hE.sum_eq_one]
    simp only [one_smul]
    rw [← sub_apply, ← Finset.sum_compl_add_sum G (atom e s), add_sub_cancel_right]
  have horth := fun (S : Finset (Fin k → ι)) => fun a (_ : a ∈ S) b (_ : b ∈ S) hab =>
    hE.mul_eq_zero a b hab
  have hineq : δ ^ 2 * ‖ξ p - (∑ g ∈ G, atom e s g) (ξ p)‖ ^ 2 ≤ ‖(k : ℂ)⁻¹ • W‖ ^ 2 := by
    rw [hout, hS, norm_sq_sum_smul_apply _ (fun a _ => hE.isStarProjection a) (horth _),
      norm_sq_sum_smul_apply _ (fun a _ => hE.isStarProjection a) (horth _), Finset.mul_sum]
    refine (Finset.sum_le_sum fun g hg => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gᶜ)
        fun g _ _ => by positivity)
    rw [norm_one, one_pow, one_mul]
    gcongr
    simpa [hG] using hg
  have hWk : ‖(k : ℂ)⁻¹ • W‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).1 hk3).le hk0.le
    nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h3 := hineq.trans hWk
  rw [hrdef, mul_pow] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

end IndependentSites

/-- **Uniform partitions at independent sites**: if the member `a₀` at far sites tends weakly to
the scalar `c`, then `c` is the inverse of the number of members. -/
theorem IsFiniteFactor.eq_inv_card [Nontrivial H] [TopologicalSpace.SeparableSpace H]
    (hM : M.IsFiniteFactor) {B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} {e : ℕ → ι → H →L[ℂ] H}
    (h : IndependentSites M B e) {l : Filter ℕ} [l.NeBot] (hl : l ≤ Filter.cofinite) (a₀ : ι)
    {c : ℂ} (hc : ∀ ξ η : H, Tendsto (fun n => ⟪ξ, e n a₀ η⟫_ℂ) l (𝓝 (c * ⟪ξ, η⟫_ℂ))) :
    c = (Fintype.card ι : ℂ)⁻¹ := by
  by_contra hne
  by_cases ha : ∃ a₁, a₁ ≠ a₀
  swap
  · -- a single member
    push Not at ha
    have hu : (Finset.univ : Finset ι) = {a₀} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun a _ => ha a⟩
    have hcard : Fintype.card ι = 1 := by
      rw [← Finset.card_univ, hu, Finset.card_singleton]
    refine hne ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h1 : ∀ n, e n a₀ = 1 := fun n => by simpa [hu] using (h.part n).sum_eq_one
    have h2 := hc v v
    simp only [h1, one_apply_eq_self] at h2
    have h3 : c * ⟪v, v⟫_ℂ = 1 * ⟪v, v⟫_ℂ := by
      rw [one_mul]; exact tendsto_nhds_unique h2 tendsto_const_nhds
    rw [hcard, Nat.cast_one, inv_one]
    exact mul_right_cancel₀ (inner_self_ne_zero.2 hv) h3
  obtain ⟨a₁, ha₁⟩ := ha
  set f : ℕ → H →L[ℂ] H := fun j =>
    atom e (fun i : Fin (j + 1) => (i : ℕ)) (Fin.snoc (fun _ : Fin j => a₀) a₁) with hf
  have hfp : ∀ j, IsUniformPartition M.toStarSubalgebra
      (atom e fun i : Fin (j + 1) => (i : ℕ)) :=
    fun j => (h.atom_partition _ Fin.val_injective _ fun i => h.le _).1
  have hfs : ∀ j, star (f j) = f j := fun j => ((hfp j).isStarProjection _).isSelfAdjoint.star_eq
  have hlt : ∀ i j, i < j → f i * f j = 0 := fun i j hij => by
    have h1 : e i a₁ * f i = f i := by
      simpa using h.mul_atom (Fin.val_injective) (Fin.snoc (fun _ : Fin i => a₀) a₁) (Fin.last i) a₁
    have h2 : e i a₁ * f j = 0 := by
      have := h.mul_atom (Fin.val_injective) (Fin.snoc (fun _ : Fin j => a₀) a₁)
        (Fin.castSucc ⟨i, hij⟩) a₁
      rw [Fin.snoc_castSucc] at this
      simpa [ha₁.symm] using this
    calc f i * f j = star (e i a₁ * f i) * f j := by rw [h1, hfs]
      _ = f i * (e i a₁ * f j) := by
        rw [star_mul, hfs, ((h.part i).isStarProjection a₁).isSelfAdjoint.star_eq, mul_assoc]
      _ = 0 := by rw [h2, mul_zero]
  have hff : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij => by
    rcases hij.lt_or_gt with h' | h'
    · exact hlt i j h'
    · simpa [hfs] using congrArg star (hlt j i h')
  obtain ⟨ξ, hξ⟩ := TopologicalSpace.exists_dense_seq H
  choose Q hQp hQf hQξ using fun j : ℕ =>
    h.exists_small_projection hl a₀ hc hne ξ (j + 1) (Fin.snoc (fun _ : Fin (j + 1) => a₀) a₁)
  choose v hvM hv1 hv2 using hQf
  change ∀ j, f (j + 1) * v j = v j at hv2
  have hvn : ∀ j, ‖v j‖ ≤ 1 := fun j => norm_le_one_of_partialIsometry
    (mul_star_mul_of_isStarProjection ((hv1 j).symm ▸ hQp j))
  -- the weighted sum
  set u : ℕ → H →L[ℂ] H := fun j => ((2 : ℂ)⁻¹ ^ j) • v j with hu
  have husum : Summable u := by
    refine Summable.of_norm_bounded (g := fun j => (2 : ℝ)⁻¹ ^ j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun j => ?_
    rw [hu, norm_smul, norm_pow, norm_inv, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by positivity) (hvn j)
  set x : H →L[ℂ] H := ∑' j, u j with hx
  have hxM : x ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    rw [hx, ← husum.tsum_mul_left, ← husum.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [hu, mul_smul_comm, smul_mul_assoc, (mem_iff_forall_commutant M).1 (hvM j) g hg]
  have hfx : f 0 * x = 0 := by
    rw [hx, ← husum.tsum_mul_left, ← tsum_zero (α := H →L[ℂ] H) (β := ℕ)]
    refine tsum_congr fun j => ?_
    rw [hu, mul_smul_comm, ← hv2 j, ← mul_assoc, hff 0 (j + 1) (Nat.succ_ne_zero j).symm,
      zero_mul, smul_zero]
  have hxi : ∀ w, x w = 0 → w = 0 := fun w hw => by
    have hQw : ∀ j, Q j w = 0 := fun j => by
      have h1 : star (v j) * x = (2 : ℂ)⁻¹ ^ j • Q j := by
        rw [hx, ← husum.tsum_mul_left, tsum_eq_single j fun i hi => ?_, hu, mul_smul_comm, hv1]
        rw [hu, mul_smul_comm, ← hv2 i, ← hv2 j, star_mul, hfs, mul_assoc,
          ← mul_assoc (f (j + 1)), hff _ _ (fun h' => hi (Nat.succ_injective h').symm),
          zero_mul, mul_zero, smul_zero]
      have h2 := congrArg (fun T : H →L[ℂ] H => T w) h1
      simp only [mul_apply_eq_comp, hw, map_zero, smul_apply] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (by norm_num))
    by_contra hw0
    have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
    obtain ⟨p, hp⟩ := hξ.exists_dist_lt w (ε := ‖w‖ / 3) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_gt (max (p : ℝ) (3 / ‖w‖))
    have hpj : p ≤ j + 1 := by
      have : (p : ℝ) < j := (le_max_left _ _).trans_lt hj
      exact_mod_cast (this.trans (lt_add_one _)).le
    have h1 := hQξ j p hpj
    have h2 : ((j + 1 : ℕ) : ℝ) + 1 > 3 / ‖w‖ := by
      push_cast
      linarith [le_max_right (p : ℝ) (3 / ‖w‖)]
    have h3 : ((((j + 1 : ℕ) : ℝ)) + 1)⁻¹ < ‖w‖ / 3 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity), inv_div]
      exact h2
    rw [dist_eq_norm] at hp
    have h4 : ‖Q j (w - ξ p)‖ ≤ ‖w - ξ p‖ :=
      ((Q j).le_of_opNorm_le (hQp j).norm_le _).trans (one_mul _).le
    rw [map_sub, hQw, zero_sub, norm_neg] at h4
    have h5 : ‖w‖ ≤ ‖w - ξ p‖ + (‖ξ p - Q j (ξ p)‖ + ‖Q j (ξ p)‖) := by
      refine (norm_le_norm_add_norm_sub' w (ξ p)).trans ?_
      have := norm_le_norm_add_norm_sub' (ξ p) (Q j (ξ p))
      linarith
    linarith
  exact (hfp 0).ne_zero _ (hM.eq_zero_of_mul_eq_zero hxM hxi hfx)

end VonNeumannAlgebra
