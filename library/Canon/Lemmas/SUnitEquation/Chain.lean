import Canon.Lemmas.SUnitEquation.Abv
import Canon.Lemmas.SUnitEquation.Gauge

/-!
# Boxes are finite and minimal chains exist

The first facts of the geometry of numbers of `S`-integral points.

* `SUnitEquation.exists_forall_abv_apply_le`: Cramer's rule, the coordinates of a point are
  bounded at every place by the values of the forms, up to a constant.
* `SUnitEquation.mulHeight₁_eq_prod_max`: the height of an `S`-integer is the product over the
  places in `S` or infinite of the larger of its absolute value and `1`.
* `SUnitEquation.finite_inBox`: a box contains finitely many `S`-integral points, by
  Northcott's theorem.
* `SUnitEquation.nonempty_minimalChain`: minimal chains exist.
* `SUnitEquation.MinimalChain.mu_mono`, `SUnitEquation.MinimalChain.mu_pos`,
  `SUnitEquation.MinimalChain.mu_le_of_linearIndependent`: the successive minima are positive
  and increase, and the minimum of index `k` is at most the factor of a box that contains
  `k + 1` linearly independent `S`-integral points.
* `SUnitEquation.MinimalChain.finrank_flag`, `SUnitEquation.MinimalChain.flag_card`: the span
  of the first `k` points has dimension `k`, and the whole chain spans the space.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Cramer's rule -/

omit [NumberField K] in
/-- Cramer's rule: the determinant times a coordinate is a combination of the values of the
forms, with the entries of the adjugate as coefficients. -/
theorem det_mul_apply_eq_sum (M : Matrix ι ι ℤ) (x : ι → K) (j : ι) :
    (M.det : K) * x j = ∑ i, (M.adjugate j i : K) * ∑ j', (M i j' : K) * x j' := by
  have h : ∀ j', ∑ i, (M.adjugate j i : K) * (M i j' : K) = if j = j' then (M.det : K) else 0 := by
    intro j'
    have h1 := congrFun (congrFun (Matrix.adjugate_mul M) j) j'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    have h2 := congrArg (Int.cast : ℤ → K) h1
    push_cast at h2
    simpa using h2
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h]
  simp

/-- Cramer's rule at a place: if the forms of the matrix `M` are bounded by `B` at `x`, then
the determinant times a coordinate of `x` is bounded by a constant times `B`. -/
theorem abv_det_mul_abv_apply_le (M : Matrix ι ι ℤ) (v : Place K S) (x : ι → K) {B : ℝ}
    (h : ∀ i, abv v (∑ j, (M i j : K) * x j) ≤ B) (j : ι) :
    abv v (M.det : K) * abv v (x j) ≤
      (Fintype.card ι : ℝ) ^ v.mult * ((∑ i, |(M.adjugate j i : ℝ)|) ^ v.mult * B) := by
  have hB : 0 ≤ B := (abv_nonneg v _).trans (h j)
  rw [← abv_mul, det_mul_apply_eq_sum, ← Finset.card_univ]
  refine abv_sum_le v _ _ (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) _)
    hB) fun i _ => ?_
  rw [abv_mul]
  refine mul_le_mul ((abv_intCast_le v _).trans ?_) (h i) (abv_nonneg v _)
    (pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) _)
  exact pow_le_pow_left₀ (abs_nonneg _)
    (Finset.single_le_sum (f := fun i => |(M.adjugate j i : ℝ)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)) _

/-- Cramer's rule for systems of forms with non-zero determinants: there is a constant `C`
such that, at every place, a bound `B` for the forms at a point gives the bound `C * B` for
its coordinates. -/
theorem exists_forall_abv_apply_le (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Place K S) (x : ι → K) (B : ℝ), (∀ i, formAbv L v i x ≤ B) →
      ∀ j, abv v (x j) ≤ C * B := by
  set c : Place K S → ι → ℝ := fun v j =>
    (Fintype.card ι : ℝ) ^ v.mult * (∑ i, |((L v).adjugate j i : ℝ)|) ^ v.mult
      / abv v ((L v).det : K) with hc
  have hdet : ∀ v, 0 < abv v ((L v).det : K) := fun v =>
    abv_pos (Int.cast_ne_zero.2 (hL v))
  have hc0 : ∀ v j, 0 ≤ c v j := fun v j =>
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) _)) (hdet v).le
  refine ⟨1 + ∑ v, ∑ j, c v j, by
    have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hc0 v j
    linarith, fun v x B h j => ?_⟩
  have hB : 0 ≤ B := (abv_nonneg v _).trans (h j)
  have h1 := abv_det_mul_abv_apply_le (L v) v x h j
  have h2 : abv v (x j) ≤ c v j * B := by
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (hdet v), mul_comm, mul_assoc]
    exact h1
  have h3 : c v j ≤ 1 + ∑ v, ∑ j, c v j := by
    have h4 : c v j ≤ ∑ j, c v j :=
      Finset.single_le_sum (f := fun j => c v j) (fun j _ => hc0 v j) (Finset.mem_univ j)
    have h5 : ∑ j, c v j ≤ ∑ v, ∑ j, c v j :=
      Finset.single_le_sum (f := fun v => ∑ j, c v j)
        (fun v _ => Finset.sum_nonneg fun j _ => hc0 v j) (Finset.mem_univ v)
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right h3 hB)

/-! ### Heights of `S`-integers and the finiteness of boxes -/

omit [Fintype ι] [DecidableEq ι] in
/-- The height of an `S`-integer is the product, over the places in `S` or infinite, of the
larger of its absolute value and `1`. -/
theorem mulHeight₁_eq_prod_max {y : K} (hy : IsSInteger K S y) :
    Height.mulHeight₁ y = ∏ v : Place K S, max (abv v y) 1 := by
  classical
  rw [NumberField.mulHeight₁_eq, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    change _ = max (w y ^ w.mult) 1
    rcases le_total (w y) 1 with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_one₀ (apply_nonneg w y) h), one_pow]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  · rw [finprod_eq_prod_of_mulSupport_subset (s := S), ← Finset.prod_coe_sort]
    · rfl
    · intro w hw
      by_contra hwS
      exact hw (max_eq_right (hy w hwS))

/-- (GN-N0) Boxes contain finitely many `S`-integral points. -/
theorem finite_inBox (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (A : Place K S → ι → ℝ) (t : ℝ) : {x : ι → K | InBox L A t x}.Finite := by
  obtain ⟨C, hC, hCr⟩ := exists_forall_abv_apply_le L hL
  set B : ℝ := ∑ v, ∑ i, |t * A v i| with hB
  have hBle : ∀ v i, t * A v i ≤ B := fun v i =>
    (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun i => |t * A v i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ i, |t * A v i|)
        (fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ v))
  have hfin : (Set.univ.pi fun _ : ι =>
      {y : K | Height.mulHeight₁ y ≤ ∏ _v : Place K S, max (C * B) 1}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_mulHeight₁_le K _
  refine hfin.subset fun x hx j _ => ?_
  change Height.mulHeight₁ (x j) ≤ _
  rw [mulHeight₁_eq_prod_max (hx.1 j)]
  exact Finset.prod_le_prod (fun v _ => le_max_of_le_right zero_le_one) fun v _ =>
    max_le_max (hCr v x B (fun i => (hx.2 v i).trans (hBle v i)) j) le_rfl

/-! ### Boxes -/

omit [DecidableEq ι] in
/-- A box with bounds that are not negative grows with its factor. -/
theorem InBox.mono {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ} {t t' : ℝ}
    {x : ι → K} (h : InBox L A t x) (hA : ∀ v i, 0 ≤ A v i) (htt' : t ≤ t') :
    InBox L A t' x :=
  ⟨h.1, fun v i => (h.2 v i).trans (mul_le_mul_of_nonneg_right htt' (hA v i))⟩

omit [DecidableEq ι] in
/-- Every `S`-integral point lies in some enlargement of a box with positive bounds. -/
theorem exists_inBox (L : Place K S → Matrix ι ι ℤ) {A : Place K S → ι → ℝ}
    (hA : ∀ v i, 0 < A v i) {x : ι → K} (hx : ∀ i, IsSInteger K S (x i)) :
    ∃ t, InBox L A t x := by
  refine ⟨∑ v, ∑ i, formAbv L v i x / A v i, hx, fun v i => ?_⟩
  rw [← div_le_iff₀ (hA v i)]
  have h0 : ∀ v i, 0 ≤ formAbv L v i x / A v i := fun v i =>
    div_nonneg (abv_nonneg v _) (hA v i).le
  exact (Finset.single_le_sum (f := fun i => formAbv L v i x / A v i) (fun i _ => h0 v i)
    (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun v => ∑ i, formAbv L v i x / A v i)
      (fun v _ => Finset.sum_nonneg fun i _ => h0 v i) (Finset.mem_univ v))

/-- Forms with a non-zero determinant do not all vanish at a non-zero point. -/
theorem exists_formAbv_pos (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (hL : (L v).det ≠ 0)
    {x : ι → K} (hx : x ≠ 0) : ∃ i, 0 < formAbv L v i x := by
  by_contra hcon
  push Not at hcon
  refine hx (funext fun j => ?_)
  have h1 := abv_det_mul_abv_apply_le (L v) v x hcon j
  rw [mul_zero, mul_zero] at h1
  have h2 : 0 < abv v ((L v).det : K) := abv_pos (Int.cast_ne_zero.2 hL)
  have h3 : abv v (x j) ≤ 0 := by
    by_contra h4
    exact absurd h1 (not_le.2 (mul_pos h2 (not_le.1 h4)))
  exact abv_eq_zero.1 (le_antisymm h3 (abv_nonneg v _))

/-- The factor of a box with positive bounds that contains a non-zero point is positive. -/
theorem InBox.pos {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ} {t : ℝ} {x : ι → K}
    (h : InBox L A t x) (hL : ∀ v, (L v).det ≠ 0) (hA : ∀ v i, 0 < A v i) (hx : x ≠ 0) :
    0 < t := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨i, hi⟩ := exists_formAbv_pos L (Sum.inl w) (hL _) hx
  exact (pos_iff_pos_of_mul_pos (hi.trans_le (h.2 (Sum.inl w) i))).2 (hA _ i)

/-! ### Existence of minimal chains -/

/-- Among the `S`-integral points outside a proper subspace there is one of least gauge. -/
theorem exists_inBox_notMem_forall_le (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    {A : Place K S → ι → ℝ} (hA : ∀ v i, 0 < A v i) {W : Submodule K (ι → K)} (hW : W ≠ ⊤) :
    ∃ (x : ι → K) (t : ℝ), InBox L A t x ∧ x ∉ W ∧
      ∀ (x' : ι → K) (t' : ℝ), InBox L A t' x' → x' ∉ W → t ≤ t' := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, (Pi.single i 1 : ι → K) ∉ W := by
    by_contra hcon
    push Not at hcon
    refine hW (eq_top_iff.2 fun x _ => ?_)
    rw [pi_eq_sum_univ' x]
    exact W.sum_mem fun i _ => W.smul_mem _ (hcon i)
  have he : ∀ i, IsSInteger K S ((Pi.single i₀ 1 : ι → K) i) := fun i => by
    by_cases h : i = i₀
    · subst h
      simpa using IsSInteger.one
    · simpa [Pi.single_eq_of_ne h] using IsSInteger.zero
  obtain ⟨t₀, ht₀⟩ := exists_inBox L hA he
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hnonneg : ∀ {t : ℝ} {x : ι → K}, InBox L A t x → 0 ≤ t := fun {t x} h =>
    nonneg_of_mul_nonneg_left ((abv_nonneg (Sum.inl w) _).trans (h.2 (Sum.inl w) i₀)) (hA _ i₀)
  set T : Set ℝ := ⋃ x ∈ {x : ι → K | InBox L A t₀ x ∧ x ∉ W},
    {t | InBox L A t x} ∩ Set.Iic t₀ with hT
  have hTclosed : IsClosed T := by
    refine Set.Finite.isClosed_biUnion ((finite_inBox L hL A t₀).subset fun x hx => hx.1)
      fun x hx => ?_
    have h1 : {t | InBox L A t x} = ⋂ v, ⋂ i, {t : ℝ | formAbv L v i x ≤ t * A v i} := by
      ext t
      simp [InBox, hx.1.1]
    rw [h1]
    exact (isClosed_iInter fun v => isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_id.mul continuous_const)).inter isClosed_Iic
  have hT₀ : t₀ ∈ T :=
    Set.mem_biUnion (show _ ∈ {x : ι → K | InBox L A t₀ x ∧ x ∉ W} from ⟨ht₀, hi₀⟩)
      ⟨ht₀, Set.mem_Iic.2 le_rfl⟩
  have hTbdd : BddBelow T := ⟨0, fun t ht => by
    obtain ⟨x, -, hx, -⟩ := Set.mem_iUnion₂.1 ht
    exact hnonneg hx⟩
  obtain ⟨x, hxW, hx, hxt₀⟩ := Set.mem_iUnion₂.1 (hTclosed.csInf_mem ⟨t₀, hT₀⟩ hTbdd)
  refine ⟨x, sInf T, hx, hxW.2, fun x' t' hx' hx'W => ?_⟩
  rcases le_or_gt t' t₀ with h | h
  · exact csInf_le hTbdd (Set.mem_biUnion
      (show x' ∈ {x : ι → K | InBox L A t₀ x ∧ x ∉ W} from
        ⟨hx'.mono (fun v i => (hA v i).le) h, hx'W⟩) ⟨hx', Set.mem_Iic.2 h⟩)
  · exact hxt₀.trans h.le

/-- The entries of a family extended by one point at the indices before an index `j` of the family
are the entries of the family before `j`. -/
private theorem image_snoc_lt_castSucc {α : Type*} {k : ℕ} (pt : Fin k → α) (x : α)
    (j : Fin k) :
    (Fin.snoc pt x : Fin (k + 1) → α) '' {i | i < Fin.castSucc j} = pt '' {i | i < j} := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hik : (i : ℕ) < k := lt_trans (Fin.lt_def.1 hi) j.2
    refine ⟨⟨i, hik⟩, Fin.lt_def.2 (Fin.lt_def.1 hi), ?_⟩
    have h1 : i = Fin.castSucc ⟨i, hik⟩ := rfl
    conv_rhs => rw [h1]
    rw [Fin.snoc_castSucc]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.castSucc i, Fin.castSucc_lt_castSucc_iff.2 hi, Fin.snoc_castSucc ..⟩

/-- The entries of a family extended by one point at the indices before the last one are all the
entries of the family. -/
private theorem image_snoc_lt_last {α : Type*} {k : ℕ} (pt : Fin k → α) (x : α) :
    (Fin.snoc pt x : Fin (k + 1) → α) '' {i | i < Fin.last k} = Set.range pt := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hik : (i : ℕ) < k := Fin.lt_def.1 hi
    refine ⟨⟨i, hik⟩, ?_⟩
    have h1 : i = Fin.castSucc ⟨i, hik⟩ := rfl
    conv_rhs => rw [h1]
    rw [Fin.snoc_castSucc]
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, Fin.castSucc_lt_last i, Fin.snoc_castSucc ..⟩

/-- For forms with nonzero determinants, a box with positive sides and `k` at most the number of
coordinates, there are `k` linearly independent points `pt j` and reals `mu j` such that `pt j` lies
in the box enlarged by `mu j` and no point outside the span of the points before `pt j` lies in the
box enlarged by a factor less than `mu j`. -/
private theorem exists_partial_chain (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    {A : Place K S → ι → ℝ} (hA : ∀ v i, 0 < A v i) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ (pt : Fin k → ι → K) (mu : Fin k → ℝ), (∀ j, InBox L A (mu j) (pt j)) ∧
      LinearIndependent K pt ∧ ∀ (j : Fin k) (x : ι → K) (t : ℝ), InBox L A t x →
        x ∉ Submodule.span K (pt '' {i | i < j}) → mu j ≤ t := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, linearIndependent_empty_type,
      fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨pt, mu, hbox, hli, hmin⟩ := ih (Nat.le_of_succ_le hk)
    have hW : Submodule.span K (Set.range pt) ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank K (Submodule.span K (Set.range pt)) = k := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
      omega
    obtain ⟨x, t, hx, hxW, hxmin⟩ := exists_inBox_notMem_forall_le L hL hA hW
    refine ⟨Fin.snoc pt x, Fin.snoc mu t, fun j => ?_, linearIndependent_finSnoc.2 ⟨hli, hxW⟩,
      fun j => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hx
      · simpa using hbox j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro x' t' hx' hx'W
        rw [Fin.snoc_last]
        refine hxmin x' t' hx' ?_
        rwa [image_snoc_lt_last] at hx'W
      · intro x' t' hx' hx'W
        rw [Fin.snoc_castSucc]
        refine hmin j x' t' hx' ?_
        rwa [image_snoc_lt_castSucc] at hx'W

/-- (GN-CH1) Minimal chains exist. -/
theorem nonempty_minimalChain (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (A : Place K S → ι → ℝ) (hA : ∀ v i, 0 < A v i) : Nonempty (MinimalChain L A) := by
  obtain ⟨pt, mu, hbox, hli, hmin⟩ := exists_partial_chain L hL hA (Fintype.card ι) le_rfl
  exact ⟨⟨pt, mu, hbox, hli, hmin⟩⟩

/-! ### Properties of minimal chains -/

namespace MinimalChain

variable {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ} (c : MinimalChain L A)

omit [DecidableEq ι] in
/-- The points of a minimal chain are not zero. -/
theorem pt_ne_zero (k : Fin (Fintype.card ι)) : c.pt k ≠ 0 :=
  c.linearIndependent.ne_zero k

omit [DecidableEq ι] in
/-- (GN-CH2) The successive minima of a minimal chain increase. -/
theorem mu_mono : Monotone c.mu := fun j k hjk =>
  c.le_of_notMem j (c.pt k) (c.mu k) (c.inBox k)
    (c.linearIndependent.notMem_span_image (not_lt.2 hjk))

omit [DecidableEq ι] in
/-- The successive minima of a box with positive bounds are not negative. -/
theorem mu_nonneg (hA : ∀ v i, 0 < A v i) (c : MinimalChain L A) (k : Fin (Fintype.card ι)) :
    0 ≤ c.mu k := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) k.2)
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact nonneg_of_mul_nonneg_left ((abv_nonneg (Sum.inl w) _).trans ((c.inBox k).2 (Sum.inl w) i))
    (hA _ i)

/-- The successive minima of a box with positive bounds, for forms with non-zero determinants,
are positive. -/
theorem mu_pos (hL : ∀ v, (L v).det ≠ 0) (hA : ∀ v i, 0 < A v i) (k : Fin (Fintype.card ι)) :
    0 < c.mu k :=
  (c.inBox k).pos hL hA (c.pt_ne_zero k)

omit [DecidableEq ι] in
/-- The spans of the first points of a minimal chain increase. -/
theorem flag_mono : Monotone c.flag := fun _ _ hjk =>
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi hjk)

omit [DecidableEq ι] in
/-- The span of no points is zero. -/
@[simp]
theorem flag_zero : c.flag 0 = ⊥ := by
  simp [flag]

omit [DecidableEq ι] in
/-- The span of the first `k` points of a minimal chain has dimension `k`. -/
theorem finrank_flag (k : ℕ) (hk : k ≤ Fintype.card ι) : Module.finrank K (c.flag k) = k := by
  have h1 : c.flag k = Submodule.span K (Set.range (c.pt ∘ Fin.castLE hk)) := by
    rw [flag, Set.range_comp, Fin.range_castLE]
  rw [h1, finrank_span_eq_card (c.linearIndependent.comp _ (Fin.castLE_injective hk)),
    Fintype.card_fin]

omit [DecidableEq ι] in
/-- The span of the first `k` points of a minimal chain has dimension at most `k`. -/
theorem finrank_flag_le (k : ℕ) : Module.finrank K (c.flag k) ≤ k := by
  rcases le_total k (Fintype.card ι) with hk | hk
  · exact (c.finrank_flag k hk).le
  · exact (Submodule.finrank_le _).trans (by rwa [Module.finrank_fintype_fun_eq_card])

omit [DecidableEq ι] in
/-- The points of a minimal chain span the whole space. -/
theorem flag_card : c.flag (Fintype.card ι) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [c.finrank_flag _ le_rfl, Module.finrank_fintype_fun_eq_card]

omit [DecidableEq ι] in
/-- (GN-CH3) If `k + 1` linearly independent `S`-integral points lie in the box enlarged by `t`,
then the minimum of index `k` is at most `t`. -/
theorem mu_le_of_linearIndependent (k : Fin (Fintype.card ι)) (y : Fin (k + 1) → ι → K)
    (hy : LinearIndependent K y) {t : ℝ} (h : ∀ a, InBox L A t (y a)) : c.mu k ≤ t := by
  obtain ⟨a, ha⟩ : ∃ a, y a ∉ c.flag k := by
    by_contra hcon
    push Not at hcon
    have h1 : Submodule.span K (Set.range y) ≤ c.flag k :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hcon)
    have h2 := Submodule.finrank_mono h1
    rw [finrank_span_eq_card hy, c.finrank_flag k k.2.le, Fintype.card_fin] at h2
    omega
  exact c.le_of_notMem k (y a) t (h a) ha

end MinimalChain

end SUnitEquation
