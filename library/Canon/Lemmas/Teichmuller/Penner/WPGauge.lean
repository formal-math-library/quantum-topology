/-
The motion of vectors and holonomy along a twist, and the lengths it keeps.
-/
import Canon.Lemmas.Teichmuller.Penner.WPTwistField

/-!
# The gauge of a variation and the lengths kept by a twist

Two variations of the vectors with the same variations of the edges differ by one infinitesimal
motion.  Along a twist field the vectors therefore move by the shift and one such motion, and the
holonomy of a deck element by the shift between a cusp and its translate.  A twist keeps the
length of every closed geodesic whose axis it does not cross.

## Main statements

* `Teichmuller.Penner.exists_gauge`, `fderiv_logVec_eq`: the motion.
* `Teichmuller.Penner.fderiv_axisLength_eq_zero`: the lengths kept.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

section Algebra

variable {K : Type*} [Field K]

/-- The generator squares to a quarter. -/
theorem mulVec_mulVec_axis {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) (u : Fin 2 → ℝ) : A *ᵥ (A *ᵥ u) = (1 / 4 : ℝ) • u := by
  have h11 : A 1 1 = -A 0 0 := by linear_combination hA
  rw [Matrix.det_fin_two, h11] at hA2
  funext i
  fin_cases i <;> simp [mulVec_pair, h11] <;>
    first
      | linear_combination (-(u 0) / 4) * hA2
      | linear_combination (-(u 1) / 4) * hA2

end Algebra

/-- The attracting end of an axis, from any vector. -/
noncomputable def endPlus (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  A *ᵥ u + (1 / 2 : ℝ) • u

/-- The repelling end of an axis, from any vector. -/
noncomputable def endMinus (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  A *ᵥ u - (1 / 2 : ℝ) • u

section Ends

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- The attracting end is an eigenvector. -/
theorem mulVec_endPlus (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) (u : Fin 2 → ℝ) :
    A *ᵥ endPlus A u = (1 / 2 : ℝ) • endPlus A u := by
  rw [endPlus, mulVec_add, mulVec_smul, mulVec_mulVec_axis hA hA2]
  module

/-- The repelling end is an eigenvector. -/
theorem mulVec_endMinus (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) (u : Fin 2 → ℝ) :
    A *ᵥ endMinus A u = (-(1 / 2) : ℝ) • endMinus A u := by
  rw [endMinus, mulVec_sub, mulVec_smul, mulVec_mulVec_axis hA hA2]
  module

/-- The ends do not vanish off the axis. -/
theorem endPlus_ne_zero {u : Fin 2 → ℝ} (h : axisForm A u ≠ 0) :
    endPlus A u ≠ 0 ∧ endMinus A u ≠ 0 := by
  constructor <;> intro he <;> refine h ?_ <;> rw [axisForm]
  · rw [eq_neg_of_add_eq_zero_left (show A *ᵥ u + (1 / 2 : ℝ) • u = 0 from he)]
    simp only [det_pair, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [sub_eq_zero.1 (show A *ᵥ u - (1 / 2 : ℝ) • u = 0 from he)]
    simp only [det_pair, Pi.smul_apply, smul_eq_mul]
    ring

end Ends

include B in
/-- **The gauge.**  Two variations of vectors with the same variations of the edges differ by an
infinitesimal motion. -/
theorem exists_gauge {K : Type*} [Field K] {u δu δu' : C → Fin 2 → K}
    (hu : ∀ a b, a ≠ b → det (of ![u a, u b]) ≠ 0) {X : ι → K}
    (h : IsEdgeVariation T u δu X) (h' : IsEdgeVariation T u δu' X) :
    ∃ W : Matrix (Fin 2) (Fin 2) K, W 0 0 + W 1 1 = 0 ∧ ∀ c, δu' c = δu c + W *ᵥ u c := by
  have hd : ∀ a b, T.IsEdge s(a, b) →
      det (of ![δu' a - δu a, u b]) + det (of ![u a, δu' b - δu b]) = 0 := by
    intro a b he
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 he
    have e := (h a b i hi).symm.trans (h' a b i hi)
    rw [dlogDet, dlogDet, div_left_inj' (hu a b he.ne)] at e
    simp only [det_pair, Pi.sub_apply] at e ⊢
    linear_combination -e
  obtain ⟨hb, e1, e2, e3⟩ := B.2
  set a := B.1.1
  set b := B.1.2.1
  set o := B.1.2.2
  set δ : C → Fin 2 → K := fun c => δu' c - δu c
  set d := det (of ![u a, u b]) with hd'
  have hdne : d ≠ 0 := hu _ _ (T.isEdge_comm.1 (T.isEdge_comm.1 e1)).ne
  set W : Matrix (Fin 2) (Fin 2) K :=
    !![(δ a 0 * u b 1 - δ b 0 * u a 1) / d, (δ b 0 * u a 0 - δ a 0 * u b 0) / d;
      (δ a 1 * u b 1 - δ b 1 * u a 1) / d, (δ b 1 * u a 0 - δ a 1 * u b 0) / d] with hW
  have hWtr : W 0 0 + W 1 1 = 0 := by
    have h0 := hd a b e1
    simp only [hW, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [← add_div, div_eq_zero_iff]
    left
    simp only [det_pair, δ, Pi.sub_apply] at h0 ⊢
    linear_combination h0
  have hWa : W *ᵥ u a = δ a := by
    rw [det_pair] at hd'
    funext i
    fin_cases i <;> simp [hW, mulVec_pair] <;> field_simp <;> rw [hd'] <;> ring
  have hWb : W *ᵥ u b = δ b := by
    rw [det_pair] at hd'
    funext i
    fin_cases i <;> simp [hW, mulVec_pair] <;> field_simp <;> rw [hd'] <;> ring
  have step : ∀ p q c, T.IsEdge s(p, c) → T.IsEdge s(c, q) → T.IsEdge s(p, q) →
      W *ᵥ u p = δ p → W *ᵥ u q = δ q → W *ᵥ u c = δ c := by
    intro p q c hpc hcq hpq hp hq
    have h1 := det_mulVec_add_det_mulVec hWtr (u p) (u c)
    have h2 := det_mulVec_add_det_mulVec hWtr (u c) (u q)
    have h3 := hd p c hpc
    have h4 := hd c q hcq
    rw [hp] at h1
    rw [hq] at h2
    have hne := hu p q hpq.ne
    simp only [det_pair, δ, Pi.sub_apply] at h1 h2 h3 h4 hne
    set v := W *ᵥ u c
    have k1 : u p 0 * (v 1 - δ c 1) - u p 1 * (v 0 - δ c 0) = 0 := by
      simp only [δ, Pi.sub_apply]; linear_combination h1 - h3
    have k2 : (v 0 - δ c 0) * u q 1 - (v 1 - δ c 1) * u q 0 = 0 := by
      simp only [δ, Pi.sub_apply]; linear_combination h2 - h4
    have z0 : (v 0 - δ c 0) * (u p 0 * u q 1 - u p 1 * u q 0) = 0 := by
      linear_combination u q 0 * k1 + u p 0 * k2
    have z1 : (v 1 - δ c 1) * (u p 0 * u q 1 - u p 1 * u q 0) = 0 := by
      linear_combination u q 1 * k1 + u p 1 * k2
    funext i
    fin_cases i
    · exact sub_eq_zero.1 ((mul_eq_zero.1 z0).resolve_right hne)
    · exact sub_eq_zero.1 ((mul_eq_zero.1 z1).resolve_right hne)
  refine ⟨W, hWtr, fun c => ?_⟩
  suffices hc : W *ᵥ u c = δ c by rw [hc]; simp [δ]
  induction hn : rank B c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hc : IsBase B c
    · rcases hc with rfl | rfl | rfl
      · exact hWa
      · exact hWb
      · exact step a b o (T.isEdge_comm.1 e3) (T.isEdge_comm.1 e2) e1 hWa hWb
    · obtain ⟨q, r, w, hcut, h1, h2, h3, h4, h5⟩ := exists_parent B hc
      obtain ⟨rq, rr, -⟩ := rank_lt B hcut h1 h2 h3 h4 h5
      exact step q r c h1 h2 hcut.1 (ih _ (hn ▸ rq) _ rfl) (ih _ (hn ▸ rr) _ rfl)

/-- The derivative of the vectors varies the edges by the direction. -/
theorem isEdgeVariation_fderiv [Fintype ι] (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (y v : ι → ℝ) :
    IsEdgeVariation T (logVec T B y)
      (fun c i => fderiv ℝ (fun y => logVec T B y c i) y v) v := by
  intro a b i hi
  have hdu : ∀ c i, HasDerivAt (fun t : ℝ => logVec T B (y + t • v) c i)
      (fderiv ℝ (fun y => logVec T B y c i) y v) 0 :=
    fun c i => hasDerivAt_line (contDiff_logVec c i) y v
  have h1 := hasDerivAt_log_abs_det (u := fun t => logVec T B (y + t • v) a)
    (v := fun t => logVec T B (y + t • v) b) (hdu a) (hdu b)
    (det_logVec_ne_zero _ (T.isEdge_of_label_eq_some hi).ne)
  simp only [zero_smul, add_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ => y i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
  refine h2.unique (h1.congr_of_eventuallyEq (.of_forall fun t => ?_))
  dsimp only
  rw [log_abs_det_logVec hin _ hi]
  simp

/-- A shift along a hyperbolic element is orthogonal to its generator when the sides are
eventually constant along its powers: the pairing is additive along the powers and bounded. -/
theorem trace_mul_shift_eq_zero {P Y : Type*} [MulAction G P] [MulAction G Y]
    {A : P → Matrix (Fin 2) (Fin 2) ℝ} {left : P → Y → Prop} {g : G}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D * M = M * D) (hA : ∀ k, A (g • k) = M * A k * M.adjugate)
    (hleft : ∀ k x, left (g • k) (g • x) ↔ left k x)
    (hfin : ∀ x y : Y, {k | ¬(left k x ↔ left k y)}.Finite) (b : Y)
    (hev : ∀ k, ∃ N : ℕ, ∀ i j : ℤ, (N : ℤ) ≤ |i| → (N : ℤ) ≤ |j| →
      (left k (g ^ i • b) ↔ left k (g ^ j • b))) :
    Matrix.trace (D * shift A left b (g • b)) = 0 := by
  classical
  have hcyc : ∀ Z, Matrix.trace (D * (M * Z * M.adjugate)) = Matrix.trace (D * Z) := fun Z => by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc D, hD, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.adjugate_mul, hM, one_smul, Matrix.one_mul]
  set t : P → ℝ := fun k => Matrix.trace (D * A k)
  have ht : ∀ k, t (g • k) = t k := fun k => by simp only [t]; rw [hA, hcyc]
  have htz : ∀ (m : ℤ) k, t (g ^ m • k) = t k := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => intro k; rw [_root_.zpow_add_one, mul_smul, ih, ht]
    | pred i ih => intro k; rw [_root_.zpow_sub_one, mul_smul, ih, ← ht (g⁻¹ • k), smul_inv_smul]
  have hleftz : ∀ (m : ℤ) k x, left (g ^ m • k) (g ^ m • x) ↔ left k x := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => intro k x; rw [_root_.zpow_add_one, mul_smul, mul_smul, ih, hleft]
    | pred i ih =>
      intro k x
      rw [_root_.zpow_sub_one, mul_smul, mul_smul, ih, ← hleft (g⁻¹ • k), smul_inv_smul,
        smul_inv_smul]
  set φ : Y → Y → ℝ := fun x y => Matrix.trace (D * shift A left x y)
  have hφadd : ∀ x y z, φ x y + φ y z = φ x z := fun x y z => by
    simp only [φ]
    rw [← Matrix.trace_add, ← Matrix.mul_add, shift_add A left hfin]
  have hφg : ∀ x y, φ (g • x) (g • y) = φ x y := fun x y => by
    simp only [φ]
    rw [shift_smul A left g hA hleft hfin, hcyc]
  have hφn : ∀ n : ℕ, φ b (g ^ n • b) = n * φ b (g • b) := by
    intro n
    induction n with
    | zero =>
      have h := hφadd b b b
      rw [pow_zero, one_smul, Nat.cast_zero, zero_mul]
      linarith
    | succ n ih =>
      rw [← hφadd b (g • b), pow_succ', mul_smul, hφg, ih, Nat.cast_succ]
      ring
  choose N hN using hev
  set F := (hfin b (g • b)).toFinset
  set T₀ := ∑ k ∈ F, |t k|
  set C₀ : ℕ := ∑ k ∈ F, (4 * N k + 2)
  have hbound : ∀ n : ℕ, |φ b (g ^ n • b)| ≤ C₀ * T₀ := by
    intro n
    set s : Finset P := F.biUnion fun k =>
      (Finset.Icc (-(N k : ℤ)) (N k) ∪ Finset.Icc ((n : ℤ) - N k) (n + N k)).image
        fun j => g ^ j • k
    have hsep : ∀ k, ¬(left k b ↔ left k (g ^ n • b)) → k ∈ s := by
      intro k hk
      obtain ⟨j, hj, hjs⟩ : ∃ j < n, ¬(left k (g ^ j • b) ↔ left k (g ^ (j + 1) • b)) := by
        by_contra! h
        have hall : ∀ j ≤ n, (left k b ↔ left k (g ^ j • b)) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => intro hj; exact (ih (by omega)).trans (h j (by omega))
        exact hk (hall n le_rfl)
      set k' := g ^ (-(j : ℤ)) • k with hk'
      have hkk : g ^ (j : ℤ) • k' = k := by rw [hk', smul_smul, ← _root_.zpow_add]; simp
      have hmem : k' ∈ F := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        rwa [← hleftz j k' b, ← hleftz j k' (g • b), hkk, smul_smul, ← _root_.zpow_add_one,
          show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast]
      have hsep' : ¬(left k' (g ^ (-(j : ℤ)) • b) ↔ left k' (g ^ ((n : ℤ) - j) • b)) := by
        rwa [← hleftz j k' (g ^ (-(j : ℤ)) • b), ← hleftz j k' (g ^ ((n : ℤ) - j) • b), hkk,
          smul_smul, smul_smul, ← _root_.zpow_add, ← _root_.zpow_add, add_neg_cancel,
          add_sub_cancel, zpow_zero, one_smul, zpow_natCast]
      refine Finset.mem_biUnion.2 ⟨k', hmem, Finset.mem_image.2 ⟨j, ?_, hkk⟩⟩
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_contra hout
      exact hsep' (hN k' _ _ (by rw [abs_neg, le_abs]; omega) (by rw [le_abs]; omega))
    have hsum : φ b (g ^ n • b) = ∑ k ∈ s, crossSign (K := ℝ) left k b (g ^ n • b) * t k := by
      simp only [φ, t, shift]
      rw [finsum_eq_sum_of_support_subset _ (s := s) fun k hk => hsep k fun h =>
        hk (by simp [crossSign, h]), Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcs : ∀ k, |crossSign (K := ℝ) left k b (g ^ n • b)| ≤ 1 := fun k => by
      simp only [crossSign]
      split_ifs <;> simp
    have ht' : ∀ k ∈ s, |t k| ≤ T₀ := fun k hk => by
      obtain ⟨k', hk', hk''⟩ := Finset.mem_biUnion.1 hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk''
      rw [htz]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (t k)) hk'
    have hcard : s.card ≤ C₀ := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
      rw [Int.card_Icc, Int.card_Icc]
      omega
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ T₀ fun k hk =>
      ?_).trans ?_)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hcs k) (abs_nonneg _)).trans (by simpa using ht' k hk)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard)
        (Finset.sum_nonneg fun k _ => abs_nonneg _)
  show φ b (g • b) = 0
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((C₀ * T₀) / |φ b (g • b)|)
  have h := hbound n
  rw [hφn, abs_mul, Nat.abs_cast] at h
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hn
  linarith

/-- Along the powers of a hyperbolic matrix the sign of a form is eventually that of its ends. -/
theorem exists_sign_eventually (A : Matrix (Fin 2) (Fin 2) ℝ) {e e' : Fin 2 → ℝ}
    (h : 0 < axisForm A e * axisForm A e') {μ : ℝ} (hμ : 1 < μ) :
    ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| →
      (0 < axisForm A (μ ^ i • e - μ ^ (-i) • e') ↔ 0 < axisForm A e) := by
  set a := axisForm A e
  set c := axisForm A e'
  set Kc := det (of ![e, A *ᵥ e']) + det (of ![e', A *ᵥ e])
  have ha : a ≠ 0 := left_ne_zero_of_mul h.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|a * Kc| / min (a * a) (a * c)) hμ
  refine ⟨N, fun i hi => ?_⟩
  have hpos : ∀ z : ℤ, 0 < μ ^ z := fun z => zpow_pos (zero_lt_one.trans hμ) z
  have hxy : μ ^ i * μ ^ (-i) = 1 := by
    rw [← zpow_add₀ (zero_lt_one.trans hμ).ne', add_neg_cancel, zpow_zero]
  have hQ : a * axisForm A (μ ^ i • e - μ ^ (-i) • e') =
      a * a * (μ ^ i) ^ 2 + a * c * (μ ^ (-i)) ^ 2 - a * Kc := by
    have e0 : axisForm A (μ ^ i • e - μ ^ (-i) • e') =
        (μ ^ i) ^ 2 * a + (μ ^ (-i)) ^ 2 * c - μ ^ i * μ ^ (-i) * Kc := by
      simp only [a, c, Kc, axisForm, det_pair, mulVec_pair, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [e0, hxy]
    ring
  have hmin : 0 < min (a * a) (a * c) := lt_min (mul_self_pos.2 ha) h
  rw [div_lt_iff₀ hmin] at hN
  have hbig : μ ^ N ≤ (μ ^ i) ^ 2 ∨ μ ^ N ≤ (μ ^ (-i)) ^ 2 := by
    have hsq : ∀ z : ℤ, (N : ℤ) ≤ z → μ ^ N ≤ (μ ^ z) ^ 2 := fun z hz => by
      have h1 : μ ^ (N : ℤ) ≤ μ ^ z := zpow_le_zpow_right₀ hμ.le hz
      have h2 : 1 ≤ μ ^ z := one_le_zpow₀ hμ.le (by omega)
      rw [zpow_natCast] at h1
      nlinarith
    rcases le_abs.1 hi with h' | h'
    · exact Or.inl (hsq _ h')
    · exact Or.inr (hsq _ h')
  have hgt : 0 < a * axisForm A (μ ^ i • e - μ ^ (-i) • e') := by
    rw [hQ]
    have p1 := mul_le_mul_of_nonneg_right (min_le_left (a * a) (a * c)) (sq_nonneg (μ ^ i))
    have p2 := mul_le_mul_of_nonneg_right (min_le_right (a * a) (a * c)) (sq_nonneg (μ ^ (-i)))
    have p3 := le_abs_self (a * Kc)
    rcases hbig with hb | hb
    · have := mul_le_mul_of_nonneg_left hb hmin.le
      nlinarith [mul_nonneg hmin.le (sq_nonneg (μ ^ (-i)))]
    · have := mul_le_mul_of_nonneg_left hb hmin.le
      nlinarith [mul_nonneg hmin.le (sq_nonneg (μ ^ i))]
  exact (pos_iff_pos_of_mul_pos hgt).symm

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {g : G} (hyp : ∀ y, 2 < |ρ g y 0 0 + ρ g y 1 1|)

include hdet hsm hsgn hyp

omit hsm [Fintype ι] in
/-- The powers of a hyperbolic element carry a cusp along the two eigenvectors of its axis. -/
theorem exists_orbit (y : ι → ℝ) (b : C) :
    ∃ ε μ : ℝ, ε * ε = 1 ∧ 1 < μ ∧
      ρ g y *ᵥ endPlus (axisMat (ρ g y)) (logVec T B y b) =
        (ε * μ) • endPlus (axisMat (ρ g y)) (logVec T B y b) ∧
      ρ g y *ᵥ endMinus (axisMat (ρ g y)) (logVec T B y b) =
        (ε * μ⁻¹) • endMinus (axisMat (ρ g y)) (logVec T B y b) ∧
      ∀ i : ℤ, ∃ t : ℝ, t * t = 1 ∧ logVec T B y (g ^ i • b) =
        t • (μ ^ i • endPlus (axisMat (ρ g y)) (logVec T B y b) -
          μ ^ (-i) • endMinus (axisMat (ρ g y)) (logVec T B y b)) := by
  obtain ⟨ε, c, s, hε, hs, hsc, hcs, hA2, hdec⟩ := exists_hyperbolic_decomp (hdet g y) (hyp y)
  set A := axisMat (ρ g y)
  set M := ρ g y
  set u := logVec T B y b
  set ep := endPlus A u with hep
  set em := endMinus A u with hem
  have hA := axisMat_trace M
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : M = ε • (c • 1 + (2 * s) • A) := by rw [← hdec, smul_smul, hεε, one_smul]
  set μ := c + s
  have hμ : 1 < μ := by simp only [μ]; nlinarith
  have hμ0 : μ ≠ 0 := (zero_lt_one.trans hμ).ne'
  have hp : M *ᵥ ep = (ε * μ) • ep := by
    rw [hM, smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      mulVec_endPlus hA hA2]
    module
  have hm : M *ᵥ em = (ε * μ⁻¹) • em := by
    rw [hM, smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      mulVec_endMinus hA hA2,
      show μ⁻¹ = c - s from inv_eq_of_mul_eq_one_right (by simp only [μ]; linear_combination hcs)]
    module
  refine ⟨ε, μ, hεε, hμ, hp, hm, fun i => ?_⟩
  set w : ℤ → Fin 2 → ℝ := fun i => μ ^ i • ep - μ ^ (-i) • em
  have hstep : ∀ i : ℤ, M *ᵥ w i = ε • w (i + 1) := by
    intro i
    simp only [w, mulVec_sub, mulVec_smul, hp, hm]
    rw [zpow_add_one₀ hμ0, neg_add, ← sub_eq_add_neg (-i), zpow_sub_one₀ hμ0]
    module
  induction i using Int.induction_on with
  | zero =>
    refine ⟨1, one_mul 1, ?_⟩
    simp only [zpow_zero, one_smul, neg_zero, hep, hem, endPlus, endMinus]
    module
  | succ i ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨r, hr, h⟩ := hsgn g (g ^ (i : ℤ) • b)
    have hrr : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    refine ⟨r * t * ε, by linear_combination (t * t * ε * ε) * hrr + (ε * ε) * ht + hεε, ?_⟩
    rw [_root_.zpow_add_one, (Commute.self_zpow g i).eq.symm, mul_smul, h y, e, mulVec_smul,
      hstep, smul_smul, smul_smul]
  | pred i ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨r, hr, h⟩ := hsgn g (g ^ (-(i : ℤ) - 1) • b)
    have hrr : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    refine ⟨r * t * ε, by linear_combination (t * t * ε * ε) * hrr + (ε * ε) * ht + hεε, ?_⟩
    have hh := h y
    rw [smul_smul, ← _root_.zpow_one_add, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring,
      e] at hh
    have hw' := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at hw'
    have hinj : M *ᵥ logVec T B y (g ^ (-(i : ℤ) - 1) • b) =
        M *ᵥ ((r * t * ε) • w (-(i : ℤ) - 1)) := by
      have := congrArg (r • ·) hh
      simp only [smul_smul, hrr, one_smul] at this
      rw [mulVec_smul, hw', smul_smul, ← this]
      congr 1
      linear_combination (-(r * t)) * hεε
    have := congrArg (M.adjugate *ᵥ ·) hinj
    simpa only [mulVec_mulVec, Matrix.adjugate_mul, show M.det = 1 from hdet g y, one_smul,
      one_mulVec] using this

/-- Along a twist field the vectors move by the shift and one infinitesimal motion. -/
theorem fderiv_logVec_eq (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {y : ι → ℝ}
    {b₀ : C} {v : ι → ℝ} (hv : IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ g y) (axisSide T B ρ g) b₀ c *ᵥ logVec T B y c) v) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W 0 0 + W 1 1 = 0 ∧
      (∀ c i, fderiv ℝ (fun y => logVec T B y c i) y v =
        ((shift (axisAt ρ g y) (axisSide T B ρ g) b₀ c + W) *ᵥ logVec T B y c) i) ∧
      ∀ h, (of fun i j => fderiv ℝ (fun y => ρ h y i j) y v) =
        (shift (axisAt ρ g y) (axisSide T B ρ g) b₀ (h • b₀) + W) * ρ h y - ρ h y * W := by
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  obtain ⟨W, hW, hWc⟩ := exists_gauge (B := B) (fun a b => det_logVec_ne_zero (T := T) (B := B) y)
    hv (isEdgeVariation_fderiv hin y v)
  have hform : ∀ c i, fderiv ℝ (fun y => logVec T B y c i) y v =
      ((shift (axisAt ρ g y) (axisSide T B ρ g) b₀ c + W) *ᵥ logVec T B y c) i := fun c i => by
    rw [add_mulVec]
    exact congrFun (hWc c) i
  refine ⟨W, hW, hform, fun h => ?_⟩
  set u := logVec T B y
  set S' := shift (axisAt ρ g y) (axisSide T B ρ g)
  set δρ : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => fderiv ℝ (fun y => ρ h y i j) y v
  have key : ∀ c, δρ *ᵥ u c = ((S' b₀ (h • b₀) + W) * ρ h y - ρ h y * W) *ᵥ u c := by
    intro c
    obtain ⟨s, hs, hh⟩ := hsgn h c
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h2 : ∀ i, fderiv ℝ (fun y => logVec T B y (h • c) i) y v =
        (s • (δρ *ᵥ u c + ρ h y *ᵥ fun i => fderiv ℝ (fun y => logVec T B y c i) y v)) i := by
      intro i
      have h2 := hasDerivAt_smul_mulVec (M := fun t => ρ h (y + t • v))
        (v := fun t => logVec T B (y + t • v) c) s
        (fun i j => hasDerivAt_line (hsm h i j) y v)
        (fun i => hasDerivAt_line (contDiff_logVec (T := T) (B := B) c i) y v) i
      simp only [zero_smul, add_zero] at h2
      exact (hasDerivAt_line (contDiff_logVec (h • c) i) y v).unique
        (h2.congr_of_eventuallyEq (.of_forall fun t => congrFun (hh _) i))
    have e : (S' b₀ (h • c) + W) *ᵥ u (h • c) =
        s • (δρ *ᵥ u c + ρ h y *ᵥ ((S' b₀ c + W) *ᵥ u c)) := by
      funext i
      rw [← hform, h2, show (fun i => fderiv ℝ (fun y => logVec T B y c i) y v) =
        (S' b₀ c + W) *ᵥ u c from funext (hform c)]
    rw [show u (h • c) = s • (ρ h y *ᵥ u c) from hh y, mulVec_smul] at e
    have e' := smul_right_injective (Fin 2 → ℝ) hs0 e
    rw [add_mulVec, shift_mulVec_smul _ _ h (hdet h y) (axisAt_smul hdet hsgn y h)
      (axisSide_smul hdet hsgn h) (finite_separating hdet hsgn hyp hin),
      add_mulVec (S' b₀ c) W, mulVec_add] at e'
    rw [sub_mulVec, Matrix.add_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    funext i
    have := congrFun e' i
    simp only [S', ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  obtain ⟨-, e1, -, -⟩ := B.2
  replace e1 : T.IsEdge s(B.1.1, B.1.2.1) := e1
  exact eq_of_mulVec_pair (det_logVec_ne_zero y e1.ne) (key _) (key _)

/-- **A twist keeps the length of an axis it does not cross.** -/
theorem fderiv_axisLength_eq_zero (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {g' : G}
    (hyp' : ∀ y, 2 < |ρ g' y 0 0 + ρ g' y 1 1|) {y : ι → ℝ}
    (hun : ∀ k : G ⧸ Subgroup.zpowers g, g' • k = k ∨ ∀ e e' : Fin 2 → ℝ, e ≠ 0 → e' ≠ 0 →
      axisMat (ρ g' y) *ᵥ e = (1 / 2 : ℝ) • e → axisMat (ρ g' y) *ᵥ e' = (-(1 / 2) : ℝ) • e' →
      0 < axisForm (axisAt ρ g y k) e * axisForm (axisAt ρ g y k) e')
    {b₀ : C} {v : ι → ℝ} (hv : IsEdgeVariation T (logVec T B y)
      (fun c => shift (axisAt ρ g y) (axisSide T B ρ g) b₀ c *ᵥ logVec T B y c) v) :
    fderiv ℝ (axisLength ρ g') y v = 0 := by
  have hcont : ∀ g i j, Continuous fun y => ρ g y i j := fun g i j => (hsm g i j).continuous
  have hfin := finite_separating hdet hsgn hyp hin
  obtain ⟨ε, c, s, hε, hs, hsc, hcs, hA2, hdec⟩ :=
    exists_hyperbolic_decomp (hdet g' y) (hyp' y)
  set A := axisMat (ρ g' y)
  set M := ρ g' y
  have hA := axisMat_trace M
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : M = ε • (c • 1 + (2 * s) • A) := by rw [← hdec, smul_smul, hεε, one_smul]
  have hAM : A * M = M * A := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  obtain ⟨-, μ, -, hμ, -, -, hiter⟩ := exists_orbit hdet hsgn hyp' y b₀
  set u := logVec T B y b₀
  set ep := endPlus A u
  set em := endMinus A u
  obtain ⟨hep0, hem0⟩ := endPlus_ne_zero (axisForm_ne_zero hdet hsgn hyp' y b₀ : axisForm A u ≠ 0)
  have hAep := mulVec_endPlus hA hA2 u
  have hAem := mulVec_endMinus hA hA2 u
  have hev : ∀ k, ∃ N : ℕ, ∀ i j : ℤ, (N : ℤ) ≤ |i| → (N : ℤ) ≤ |j| →
      (axisSide T B ρ g k (g' ^ i • b₀) ↔ axisSide T B ρ g k (g' ^ j • b₀)) := by
    intro k
    rcases hun k with hk | hk
    · have hinv : ∀ (i : ℤ), axisSide T B ρ g k (g' ^ i • b₀) ↔ axisSide T B ρ g k b₀ := by
        intro i
        have hki : g' ^ i • k = k :=
          MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 hk) i)
        conv_lhs => rw [← hki]
        exact axisSide_smul hdet hsgn (g' ^ i) k b₀
      exact ⟨0, fun i j _ _ => (hinv i).trans (hinv j).symm⟩
    · obtain ⟨N, hN⟩ := exists_sign_eventually (axisAt ρ g y k) (hk ep em hep0 hem0 hAep hAem) hμ
      have hiff : ∀ i : ℤ, (N : ℤ) ≤ |i| →
          (axisSide T B ρ g k (g' ^ i • b₀) ↔ 0 < axisForm (axisAt ρ g y k) ep) := by
        intro i hi
        obtain ⟨t, ht, e⟩ := hiter i
        rw [axisSide_iff hdet hsgn hyp hcont y k, e, axisForm_smul _ _ ht]
        exact hN i hi
      exact ⟨N, fun i j hi hj => (hiff i hi).trans (hiff j hj).symm⟩
  set S' := shift (axisAt ρ g y) (axisSide T B ρ g) b₀ (g' • b₀)
  have hS : Matrix.trace (A * S') = 0 :=
    trace_mul_shift_eq_zero (hdet g' y) hAM (axisAt_smul hdet hsgn y g')
      (axisSide_smul hdet hsgn g') hfin b₀ hev
  have hS0 : S' 0 0 + S' 1 1 = 0 :=
    shift_trace _ _ (fun k => (axisAt_trace_det hdet hyp y k).1) b₀ _
  obtain ⟨W, hW, -, hρ⟩ := fderiv_logVec_eq hdet hsm hsgn hyp hin hv
  have htr : fderiv ℝ (fun y => ρ g' y 0 0 + ρ g' y 1 1) y v = 0 := by
    have h := hρ g'
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [of_apply] at h00 h11
    rw [fderiv_fun_add ((hsm g' 0 0).differentiable (by simp) y)
      ((hsm g' 1 1).differentiable (by simp) y), _root_.add_apply, h00, h11]
    have e : Matrix.trace ((S' + W) * M - M * W) = 0 := by
      rw [Matrix.trace_sub, Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm M W,
        add_sub_cancel_right, hM, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_mul_comm S' A, hS, Matrix.trace_fin_two, hS0]
      simp
    rwa [Matrix.trace_fin_two] at e
  have hφ : HasFDerivAt (axisLength ρ g')
      ((deriv (fun x : ℝ => 2 * Real.arcosh (|x| / 2)) (M 0 0 + M 1 1)) •
        fderiv ℝ (fun y => ρ g' y 0 0 + ρ g' y 1 1) y) y := by
    have hx : |M 0 0 + M 1 1| / 2 ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.2 (by linarith [hyp' y])
    have hne : M 0 0 + M 1 1 ≠ 0 := fun h => by
      have := hyp' y
      rw [h, abs_zero] at this
      linarith
    have hd : DifferentiableAt ℝ (fun x : ℝ => 2 * Real.arcosh (|x| / 2)) (M 0 0 + M 1 1) :=
      (DifferentiableAt.comp (f := fun x : ℝ => |x| / 2) _
        (Real.hasDerivAt_arcosh hx).differentiableAt
        ((differentiableAt_abs hne).div_const 2)).const_mul 2
    have hf := (((hsm g' 0 0).add (hsm g' 1 1)).differentiable (by simp) y).hasFDerivAt
    exact hd.hasDerivAt.comp_hasFDerivAt (f := fun y => ρ g' y 0 0 + ρ g' y 1 1) y hf
  rw [hφ.fderiv, _root_.smul_apply, htr, smul_zero]

end Teichmuller.Penner
