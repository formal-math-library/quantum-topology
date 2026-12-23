import Canon.Lemmas.UnitaryApprox.ApproxComputable
import Canon.Lemmas.UnitaryApprox.CostAccuracy
import Canon.Lemmas.UnitaryApprox.HalvingMatrix
import Canon.Lemmas.UnitaryApprox.HalvingPolyTime
import Canon.Lemmas.UnitaryApprox.Levels
import Canon.Lemmas.UnitaryApprox.NumericPolyTime
import Canon.Lemmas.UnitaryApprox.NumericRot
import Canon.Lemmas.UnitaryApprox.ProductError

/-!
# Words for special unitary matrices with exponential accuracy

Let finitely many letters have unitary matrices, closed under the adjoint, whose words of
determinant one approximate every special unitary matrix, and let the entries of these matrices
be approximated in polynomial time (`UnitaryApprox.IsApproxComputable`). Then every special
unitary matrix `U` with entries approximated in polynomial time has words `comp m`, computed in
time polynomial in `m`, whose matrices lie within Frobenius distance `2 ^ (-m)` of `U`
(`UnitaryApprox.exists_polyTime_word_exp_of_base`, and `UnitaryApprox.exists_polyTime_word_exp`
for letters with determinants of finite order that generate a dense subgroup).

The words are those of the greedy scheme with halved levels of
`Canon.Lemmas.UnitaryApprox.HalvingMatrix`, after `m + c₀` levels. The machine compares
candidate words through the exact arithmetic of `Canon.Lemmas.UnitaryApprox.Numeric`: at the
level `j` it multiplies approximations of the matrices of the letters with `a * j + b` binary
digits, and the squared Frobenius distances of these products to the rational rotations and to
an approximation of `U` are the costs. The words of the level `j` have length at most
`ℓ₀ (4 K) ^ Nat.size j ≤ ℓ₀ (4 K) ^ j`, which this precision absorbs
(`two_mul_add_one_mul_half_pow_le`), and their lengths are polynomial in the level, so the
machine of `Canon.Lemmas.UnitaryApprox.HalvingPolyTime` runs in time polynomial in the number of
levels.
-/

open Complexity Complexity.PCode Matrix

namespace UnitaryApprox

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The error of a numeric word.** If the numeric matrices of the letters are within `δ` of
unitary matrices `M a`, entry by entry, and `2 * w.length * (card ι * δ) ≤ 1`, then the numeric
matrix of the word `w` is within Frobenius distance `2 * w.length * (card ι * δ)` of the product
of the `M a` along `w`. -/
theorem sqrt_sum_normSq_numWord_sub_le {α : Type*} {M : α → Matrix ι ι ℂ}
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) {gen : α → NumMat ι} {δ : ℝ} (hδ : 0 ≤ δ)
    (hgen : ∀ a i k, ‖(gen a).val i k - M a i k‖ ≤ δ) (w : List α)
    (hw : 2 * (w.length : ℝ) * (Fintype.card ι * δ) ≤ 1) :
    Real.sqrt (∑ i, ∑ k, Complex.normSq (((numWord gen w).val - (w.map M).prod) i k)) ≤
      2 * (w.length : ℝ) * (Fintype.card ι * δ) := by
  rw [val_numWord]
  exact sqrt_sum_normSq_prod_map_sub_prod_map_le_mul (N := fun a => (gen a).val) hM
    (fun a => sqrt_sum_normSq_le_card_mul hδ fun i k => by
      rw [Matrix.sub_apply]
      exact hgen a i k) w (by positivity) hw

section Frobenius

open scoped Matrix.Norms.Frobenius

omit [DecidableEq ι] in
/-- The Frobenius distances from `X` to `T'` and from `T` to `W` differ by at most the sum of
the Frobenius distances from `X` to `W` and from `T'` to `T`. -/
theorem abs_sqrt_sum_normSq_sub_sqrt_le (X T' T W : Matrix ι ι ℂ) :
    |Real.sqrt (∑ i, ∑ k, Complex.normSq ((X - T') i k)) -
        Real.sqrt (∑ i, ∑ k, Complex.normSq ((T - W) i k))| ≤
      Real.sqrt (∑ i, ∑ k, Complex.normSq ((X - W) i k)) +
        Real.sqrt (∑ i, ∑ k, Complex.normSq ((T' - T) i k)) := by
  simp only [← frobenius_norm_eq_sqrt_sum_normSq]
  rw [norm_sub_rev T W]
  have e : (X - T') - (W - T) = (X - W) - (T' - T) := by abel
  calc |‖X - T'‖ - ‖W - T‖| ≤ ‖(X - T') - (W - T)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(X - W) - (T' - T)‖ := by rw [e]
    _ ≤ ‖X - W‖ + ‖T' - T‖ := norm_sub_le _ _

end Frobenius

/-- The precision of the level `j`: for words of length at most `L₀ * (4 * K) ^ j` and numbers
with `a * j + b` binary digits, where `8 * K ≤ 2 ^ a`, the error `(2 * L + 1) / 2 ^ (a * j + b)`
is at most `(2 * L₀ + 1) / 2 ^ b / 2 ^ j`. -/
theorem two_mul_add_one_mul_half_pow_le {K a L₀ L j : ℕ} (b : ℕ) (hK : 0 < K)
    (ha : 8 * K ≤ 2 ^ a) (hL : L ≤ L₀ * (4 * K) ^ j) :
    (2 * (L : ℝ) + 1) * (1 / 2) ^ (a * j + b) ≤
      (2 * (L₀ : ℝ) + 1) * (1 / 2) ^ b * (1 / 2) ^ j := by
  have h1 : 2 * (L : ℝ) + 1 ≤ (2 * (L₀ : ℝ) + 1) * (4 * (K : ℝ)) ^ j := by
    have h4 : 1 ≤ (4 * K) ^ j := Nat.one_le_pow _ _ (by omega)
    have h5 : 2 * L + 1 ≤ (2 * L₀ + 1) * (4 * K) ^ j := by nlinarith
    exact_mod_cast h5
  have h2 : 4 * (K : ℝ) * (1 / 2) ^ a ≤ 1 / 2 := by
    have h6 : 8 * (K : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
    have h7 : (0 : ℝ) < 2 ^ a := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h7]
    linarith
  have h3 : (0 : ℝ) ≤ 4 * (K : ℝ) * (1 / 2) ^ a := by positivity
  calc (2 * (L : ℝ) + 1) * (1 / 2) ^ (a * j + b)
      ≤ (2 * (L₀ : ℝ) + 1) * (4 * (K : ℝ)) ^ j * (1 / 2) ^ (a * j + b) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 * (L₀ : ℝ) + 1) * (1 / 2) ^ b * (4 * (K : ℝ) * (1 / 2) ^ a) ^ j := by
        rw [pow_add, pow_mul, mul_pow]
        ring
    _ ≤ (2 * (L₀ : ℝ) + 1) * (1 / 2) ^ b * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 j) (by positivity)

/-- The unary number `a * n + b` is computed in polynomial time from the unary number `n`. -/
theorem polyTime_replicate_mul_add (a b : ℕ) :
    PolyTime fun l : List Unit => List.replicate (a * l.length + b) () := by
  have hl : ∀ l : List Unit, l = List.replicate l.length () := fun l =>
    List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
  have h : ∀ a : ℕ, PolyTime fun l : List Unit => List.replicate (a * l.length) () := by
    intro a
    induction a with
    | zero => exact (polyTime_const []).congr fun l => by rw [Nat.zero_mul, List.replicate_zero]
    | succ a ih =>
      refine (polyTime_id.append ih).congr fun l => ?_
      conv_lhs => rw [hl l]
      rw [List.replicate_append_replicate, List.length_replicate]
      congr 1
      ring
  exact ((h a).append (polyTime_const (List.replicate b ()))).congr fun l =>
    List.replicate_append_replicate

/-- **Words for special unitary matrices with exponential accuracy.** Let finitely many letters
`a` have unitary matrices `M a`, let `inv` invert letters, let the words of determinant one
approximate every special unitary matrix, and let every entry of every `M a` be approximated in
polynomial time. Then for every special unitary matrix `U` whose entries are approximated in
polynomial time there are words `comp m`, computed in time polynomial in `m` (given in unary),
such that the matrix of `comp m` is within Frobenius distance `2 ^ (-m)` of `U`. -/
theorem exists_polyTime_word_exp_of_base {α : Type} [PCode α] [Finite α] [Nontrivial ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α)
    (hinv : ∀ a, M (inv a) = star (M a))
    (hbase : ∀ U ∈ Matrix.specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ∃ w : List α,
      ((w.map M).prod).det = 1 ∧ ∑ i, ∑ j, Complex.normSq (((w.map M).prod - U) i j) < ε ^ 2)
    (hMc : ∀ a i k, IsApproxComputable (M a i k)) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) (hUc : ∀ i k, IsApproxComputable (U i k)) :
    ∃ comp : ℕ → List α, PolyTime (fun l : List Unit => comp l.length) ∧
      ∀ m, ∑ i, ∑ k, Complex.normSq ((((comp m).map M).prod - U) i k) ≤ (1 / 2 ^ m : ℝ) ^ 2 := by
  classical
  -- the scheme with halved levels
  obtain ⟨idx, hidx⟩ : ∃ idx : List (FrameIndex ι), ∀ c, c ∈ idx :=
    ⟨Finset.univ.toList, fun c => Finset.mem_toList.2 (Finset.mem_univ c)⟩
  obtain ⟨t, K, K', ℓ₀, ℓn, base, net, ε, C, ht, hε, hC, hK, hb, hn, hgreedy⟩ :=
    exists_halving_scheme_of_base M hM inv hinv hbase idx hidx
  -- the numeric matrices of the letters and of the target
  choose FM hFMp hFM using fun a => IsApproxComputable.exists_numMat (hMc a)
  obtain ⟨FU, hFUp, hFU⟩ := IsApproxComputable.exists_numMat hUc
  -- the constants of the precision
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, L₀ = ℓ₀ + ℓn + K' * ℓ₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, 8 * K ≤ 2 ^ a := ⟨8 * K, Nat.lt_two_pow_self.le⟩
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨b, hb1⟩ : ∃ b : ℕ,
      (Fintype.card ι : ℝ) * ((2 * (L₀ : ℝ) + 1) * (1 / 2) ^ b) ≤ min 1 ε := by
    have hpos : (0 : ℝ) < min 1 ε / ((Fintype.card ι : ℝ) * (2 * (L₀ : ℝ) + 1)) :=
      div_pos (lt_min one_pos hε) (by positivity)
    obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨b, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hb
    linarith
  -- the bound for the lengths of the words of the level `j`
  have hsize : ∀ j, (4 * K) ^ Nat.size j ≤ (4 * K) ^ j := fun j =>
    Nat.pow_le_pow_right (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hlenR : ∀ j, ℓ₀ * (4 * K) ^ Nat.size j ≤ L₀ * (4 * K) ^ j := fun j =>
    Nat.mul_le_mul (by omega) (hsize j)
  have hlenU : ∀ j, ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range j, (4 * K) ^ Nat.size i) ≤
      L₀ * (4 * K) ^ j := by
    intro j
    have h0 : ∑ i ∈ Finset.range j, (4 * K) ^ Nat.size i ≤ ∑ i ∈ Finset.range j, (4 * K) ^ i :=
      Finset.sum_le_sum fun i _ => hsize i
    have h1 : ∑ i ∈ Finset.range j, (4 * K) ^ i ≤ (4 * K) ^ j :=
      (Nat.geomSum_lt (by omega) fun k hk => Finset.mem_range.1 hk).le
    have h2 : 1 ≤ (4 * K) ^ j := Nat.one_le_pow _ _ (by omega)
    calc ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range j, (4 * K) ^ Nat.size i)
        ≤ ℓn * (4 * K) ^ j + K' * (ℓ₀ * (4 * K) ^ j) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ h2)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h0.trans h1)))
      _ = (ℓn + K' * ℓ₀) * (4 * K) ^ j := by ring
      _ ≤ L₀ * (4 * K) ^ j := Nat.mul_le_mul_right _ (by omega)
  -- the error of the numeric words
  have hδ : ∀ j : ℕ, (0 : ℝ) ≤ 2⁻¹ ^ (a * j + b) := fun j => by positivity
  have herr : ∀ (j : ℕ) (w : List α), w.length ≤ L₀ * (4 * K) ^ j →
      (Fintype.card ι : ℝ) * ((2 * (w.length : ℝ) + 1) * 2⁻¹ ^ (a * j + b)) ≤
        min 1 ε * (1 / 2) ^ j := by
    intro j w hw
    have h1 := two_mul_add_one_mul_half_pow_le b hK ha hw
    rw [one_div] at h1 hb1 ⊢
    calc (Fintype.card ι : ℝ) * ((2 * (w.length : ℝ) + 1) * 2⁻¹ ^ (a * j + b))
        ≤ (Fintype.card ι : ℝ) * ((2 * (L₀ : ℝ) + 1) * 2⁻¹ ^ b * 2⁻¹ ^ j) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = (Fintype.card ι : ℝ) * ((2 * (L₀ : ℝ) + 1) * 2⁻¹ ^ b) * 2⁻¹ ^ j := by ring
      _ ≤ min 1 ε * 2⁻¹ ^ j := mul_le_mul_of_nonneg_right hb1 (by positivity)
  have hword : ∀ (j : ℕ) (w : List α), w.length ≤ L₀ * (4 * K) ^ j →
      Real.sqrt (∑ i, ∑ k, Complex.normSq
        (((numWord (fun x => FM x (a * j + b)) w).val - (w.map M).prod) i k)) ≤
        2 * (w.length : ℝ) * (Fintype.card ι * 2⁻¹ ^ (a * j + b)) := by
    intro j w hw
    refine sqrt_sum_normSq_numWord_sub_le hM (hδ j) (fun x i k => (hFM x _).2 i k) w ?_
    have h1 := herr j w hw
    have h2 : min 1 ε * (1 / 2 : ℝ) ^ j ≤ 1 :=
      mul_le_one₀ (min_le_left _ _) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h3 := hδ j
    nlinarith
  -- the costs
  obtain ⟨costR, hcostR⟩ : ∃ costR : ℕ → FrameIndex ι → List α → ℕ × ℕ × ℕ,
      costR = fun j c w => sqCost (numWord (fun x => FM x (a * j + b)) w)
        (rotNum c t.num.toNat t.den (2 ^ j)) := ⟨_, rfl⟩
  obtain ⟨costU, hcostU⟩ : ∃ costU : ℕ → List α → ℕ × ℕ × ℕ,
      costU = fun j w => sqCost (numWord (fun x => FM x (a * j + b)) w) (FU (a * j + b)) :=
    ⟨_, rfl⟩
  have hposW : ∀ (j : ℕ) (w : List α), 0 < (numWord (fun x => FM x (a * j + b)) w).2 :=
    fun j w => numWord_snd_pos (fun x => (hFM x _).1) w
  have hposRot : ∀ (j : ℕ) (c : FrameIndex ι), 0 < (rotNum c t.num.toNat t.den (2 ^ j)).2 :=
    fun j c => rotNum_snd_pos c _ t.den_pos (by positivity)
  have hposR : ∀ j c w, 0 < (costR j c w).2.2 := fun j c w => by
    rw [hcostR, sqCost_snd_snd]
    exact Nat.mul_pos (hposW j w) (hposRot j c)
  have hposU : ∀ j w, 0 < (costU j w).2.2 := fun j w => by
    rw [hcostU, sqCost_snd_snd]
    exact Nat.mul_pos (hposW j w) (hFU _).1
  have hvalR : ∀ j c w, costVal (costR j c w) = ∑ i, ∑ k, Complex.normSq
      (((numWord (fun x => FM x (a * j + b)) w).val - rot c ((t : ℝ) * (1 / 2) ^ j)) i k) :=
    fun j c w => by
      rw [hcostR, costVal_sqCost _ _ (hposW j w) (hposRot j c), val_rotNum_rat c ht.le j]
  have hvalU : ∀ j w, costVal (costU j w) = ∑ i, ∑ k, Complex.normSq
      (((numWord (fun x => FM x (a * j + b)) w).val - (FU (a * j + b)).val) i k) :=
    fun j w => by rw [hcostU, costVal_sqCost _ _ (hposW j w) (hFU _).1]
  -- the scheme converges
  have hconv := hgreedy ℝ (fun j c w => costVal (costR j c w))
    (fun j c w => Real.sqrt (costVal (costR j c w))) (fun j w => costVal (costU j w))
    (fun j w => Real.sqrt (costVal (costU j w))) U hU
    (fun j c v w h => Real.sqrt_le_sqrt h)
    (fun j c w hw => by
      have hw' := hw.trans (hlenR j)
      rw [hvalR]
      refine (abs_sqrt_sum_normSq_sub_sqrt_le _ _ _ _).trans ?_
      have h0 : Real.sqrt (∑ i, ∑ k, Complex.normSq
          ((rot c ((t : ℝ) * (1 / 2) ^ j) - rot c ((t : ℝ) * (1 / 2) ^ j)) i k)) = 0 := by
        simp
      rw [h0, add_zero]
      refine (hword j w hw').trans ?_
      have h1 := herr j w hw'
      have h2 : min 1 ε * (1 / 2 : ℝ) ^ j ≤ ε * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h3 := hδ j
      nlinarith)
    (fun j v w h => Real.sqrt_le_sqrt h)
    (fun j w hw => by
      have hw' := hw.trans (hlenU j)
      rw [hvalU]
      refine (abs_sqrt_sum_normSq_sub_sqrt_le _ _ _ _).trans ?_
      have hU' : Real.sqrt (∑ i, ∑ k, Complex.normSq (((FU (a * j + b)).val - U) i k)) ≤
          Fintype.card ι * 2⁻¹ ^ (a * j + b) :=
        sqrt_sum_normSq_le_card_mul (hδ j) fun i k => by
          rw [Matrix.sub_apply]
          exact (hFU _).2 i k
      have h1 := herr j w hw'
      have h2 : min 1 ε * (1 / 2 : ℝ) ^ j ≤ ε * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h3 := hword j w hw'
      nlinarith)
  -- the number of levels
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, C ≤ 2 ^ c₀ :=
    (pow_unbounded_of_one_lt C one_lt_two).imp fun _ h => h.le
  -- the machine
  obtain ⟨s, hs⟩ := PCode.exists_size_le α
  have hprec : PolyTime fun p : List Unit × List Unit × List α =>
      numWord (fun x => FM x (a * p.2.1.length + b)) p.2.2 := by
    have h1 : PolyTime fun p : List Unit × List Unit × List α =>
        (List.replicate (a * p.2.1.length + b) (), p.2.2) :=
      ((polyTime_replicate_mul_add a b).comp (PolyTime.fst'.comp PolyTime.snd')).prodMk
        (PolyTime.snd'.comp PolyTime.snd')
    exact ((polyTime_numWord (gen := fun p x => FM x p) hFMp).comp h1).congr fun p => by
      simp only [List.length_replicate]
  have hpolyR : ∀ c, PolyTime fun p : List Unit × List Unit × List α =>
      costR p.2.1.length c p.2.2 := by
    intro c
    rw [hcostR]
    exact PolyTime.sqCost hprec
      ((polyTime_rotNum c t.num.toNat t.den).comp (PolyTime.fst'.comp PolyTime.snd'))
  have hpolyU : PolyTime fun p : List Unit × List Unit × List α => costU p.2.1.length p.2.2 := by
    rw [hcostU]
    exact PolyTime.sqCost hprec (((hFUp.comp (polyTime_replicate_mul_add a b)).comp
      (PolyTime.fst'.comp PolyTime.snd')).congr fun p => by
        simp only [List.length_replicate])
  have hpoly := polyTime_approxH (γ := List Unit) hs (polyTime_map_reverse inv)
    (fun w => by rw [List.length_reverse, List.length_map]) hidx FrameIndex.left
    FrameIndex.right base net K K' polyTime_costLE
    (ndR := fun _ j c w => costVal (costR j c w)) (costR := fun _ j c w => costR j c w) hpolyR
    (fun _ j c w w' => costVal_le_iff (hposR j c w) (hposR j c w'))
    (ndU := fun _ j w => costVal (costU j w)) (costU := fun _ j w => costU j w) hpolyU
    (fun _ j w w' => costVal_le_iff (hposU j w) (hposU j w'))
    (J := fun l => 1 * l.length + c₀) (polyTime_replicate_mul_add 1 c₀)
  refine ⟨fun m => approx idx (famH (fun w => (w.map inv).reverse) idx FrameIndex.left
    FrameIndex.right base (fun j c w => costVal (costR j c w)) K) net
    (fun j w => costVal (costU j w)) K' (1 * m + c₀), hpoly, fun m => ?_⟩
  have h1 := (hconv (1 * m + c₀)).1
  have h2 : C * (1 / 2 : ℝ) ^ (1 * m + c₀) ≤ 1 / 2 ^ m := by
    have h3 : (0 : ℝ) < 2 ^ c₀ := by positivity
    calc C * (1 / 2 : ℝ) ^ (1 * m + c₀) ≤ 2 ^ c₀ * (1 / 2 : ℝ) ^ (1 * m + c₀) :=
          mul_le_mul_of_nonneg_right hc₀ (by positivity)
      _ = 1 / 2 ^ m := by
          rw [one_mul, pow_add, one_div, inv_pow, inv_pow]
          field_simp
  have h3 := (Real.sqrt_le_left (by positivity)).1 (h1.trans h2)
  refine le_trans (le_of_eq ?_) h3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, ← neg_sub, Complex.normSq_neg]

/-- **Words for special unitary matrices with exponential accuracy, for letters with
determinants of finite order.** Let finitely many letters `a` have unitary matrices `M a` whose
determinants are `N`-th roots of unity, let `inv` invert letters, let the closure of the monoid
of the matrices of the words contain the special unitary group, and let every entry of every
`M a` be approximated in polynomial time. Then for every special unitary matrix `U` whose
entries are approximated in polynomial time there are words `comp m`, computed in time
polynomial in `m` (given in unary), such that the matrix of `comp m` is within Frobenius
distance `2 ^ (-m)` of `U`. -/
theorem exists_polyTime_word_exp {α : Type} [PCode α] [Finite α] [Nontrivial ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α)
    (hinv : ∀ a, M (inv a) = star (M a)) {N : ℕ} (hN : 0 < N) (hdet : ∀ a, (M a).det ^ N = 1)
    (hdense : ∀ U ∈ Matrix.specialUnitaryGroup ι ℂ,
      U ∈ closure (Submonoid.closure (Set.range M) : Set (Matrix ι ι ℂ)))
    (hMc : ∀ a i k, IsApproxComputable (M a i k)) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup ι ℂ) (hUc : ∀ i k, IsApproxComputable (U i k)) :
    ∃ comp : ℕ → List α, PolyTime (fun l : List Unit => comp l.length) ∧
      ∀ m, ∑ i, ∑ k, Complex.normSq ((((comp m).map M).prod - U) i k) ≤ (1 / 2 ^ m : ℝ) ^ 2 :=
  exists_polyTime_word_exp_of_base M hM inv hinv
    (fun _ hV _ hε => exists_word_det_eq_one_sum_normSq_lt M hN hdet hdense hV hε) hMc hU hUc

end UnitaryApprox
