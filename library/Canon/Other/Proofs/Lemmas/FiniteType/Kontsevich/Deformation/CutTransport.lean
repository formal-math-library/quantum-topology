import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PairAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PicardSum

/-!
# The transport with the neighbourhoods of the critical values cut out

With the levels near the critical values left out the rates are integrable and the Picard sum of
the sum of the rates times the letters is defined. Its value at the empty word tends to the term of
the integral as the cut shrinks, and its norm grows at most like a small power of the width.

## Main definitions

* `Canon.Kontsevich.Mesh.cutRate`, `Canon.Kontsevich.Mesh.cutForm`.

## Main results

* `Canon.Kontsevich.IsCriticalMesh.tendsto_readOff_picardSum`: the limit of the cut transports.
* `Canon.Kontsevich.exists_norm_picardSum_cutForm_le`: the uniform bound.
-/

noncomputable section

open Set MeasureTheory Filter Topology Function Canon.NilpotentODE

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

namespace Mesh

variable (M) (up : M.Arc → Prop) (m : ℕ) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))

/-- The rate of a pair of arcs at the levels at least `δ` away from `S`. -/
def cutRate (S : Finset ℝ) (δ : ℝ) (p : M.Pair) : ℝ → ℂ :=
  {t | ∀ v ∈ S, δ ≤ |t - v|}.indicator (M.pairRate γ p)

/-- The sum of the cut rates times the letters. -/
def cutForm (S : Finset ℝ) (δ : ℝ) (t : ℝ) : (M.pairMap up m).Operator :=
  ∑ p, M.cutRate γ S δ p t • (M.pairMap up m).op p

/-- The levels away from finitely many values are measurable. -/
lemma measurableSet_cut (S : Finset ℝ) (δ : ℝ) :
    MeasurableSet {t : ℝ | ∀ v ∈ S, δ ≤ |t - v|} := by
  rw [show {t : ℝ | ∀ v ∈ S, δ ≤ |t - v|} = ⋂ v ∈ S, {t | δ ≤ |t - v|} by ext; simp]
  exact S.measurableSet_biInter fun v _ =>
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable

/-- The class of a word of `m` letters as a value of the functional on words. -/
lemma pairMap_ofFn (c : Fin m → M.Pair) :
    (M.pairMap up m).toFun (List.ofFn c) = M.wordClass up c := by
  rw [wordClass_eq_arcsClass]
  show M.listClass up m _ = _
  rw [listClass, dif_pos (by simp)]
  congr 1
  funext ⟨j, s⟩
  cases s <;> simp [arcsOf, endArc]

variable {M γ m}

set_option maxSynthPendingDepth 3 in
/-- Away from the cut the scaled cut form is the scaled sum of the rates. -/
theorem smul_cutForm_eq {S : Finset ℝ} {δ t : ℝ} (c : ℂ) (hv : ∀ v ∈ S, δ ≤ |t - v|) :
    c • M.cutForm up m γ S δ t = ∑ r, (c * M.pairRate γ r t) • (M.pairMap up m).op r := by
  rw [cutForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, cutRate, indicator_of_mem (show t ∈ {t : ℝ | ∀ v ∈ S, δ ≤ |t - v|} from hv)]

set_option maxSynthPendingDepth 3 in
/-- Within the cut the cut form vanishes. -/
theorem cutForm_eq_zero {S : Finset ℝ} {δ t v : ℝ} (hv : v ∈ S) (ht : |t - v| < δ) :
    M.cutForm up m γ S δ t = 0 :=
  Finset.sum_eq_zero fun r _ => by
    rw [cutRate, indicator_of_notMem (show t ∉ {t : ℝ | ∀ v ∈ S, δ ≤ |t - v|} from fun h' =>
      not_le.2 ht (h' v hv)), zero_smul]

end Mesh

namespace IsCriticalMesh

/-- A pair spans levels strictly between values at marked parameters. -/
lemma exists_value_lt_of_mem (h : IsCriticalMesh M γ) {p : M.Pair} {t : ℝ}
    (ht : t ∈ M.pairLevels γ p) : (∃ q, M.value γ q < t) ∧ ∃ q, t < M.value γ q := by
  simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at ht
  obtain ⟨⟨hb, -⟩, ht', -⟩ := ht
  simp only [Mesh.bottom, Mesh.top, min_lt_iff, lt_max_iff,
    M.height_stop h.periodic p.1.1] at hb ht'
  exact ⟨hb.elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩, ht'.elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩⟩

/-- The cut rates are measurable. -/
lemma measurable_cutRate (h : IsCriticalMesh M γ) (S : Finset ℝ) (δ : ℝ) (p : M.Pair) :
    Measurable (M.cutRate γ S δ p) :=
  (h.measurable_pairRate p).indicator (Mesh.measurableSet_cut S δ)

end IsCriticalMesh

/-- The exponent of the growth of a single cut rate. -/
def cutExponent (m : ℕ) : ℝ := 1 / (5 * (m + 1))

/-- The exponent of the growth lies in `(0, 1/2]`. -/
lemma cutExponent_mem (m : ℕ) :
    0 < cutExponent m ∧ cutExponent m ≤ 1 / 2 ∧ cutExponent m * m ≤ 1 / 5 := by
  unfold cutExponent
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

/-- An integrable bound of the cut rates, up to the power of the width. -/
def cutBound (S : Finset ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ v ∈ S, (|t - v| ^ (-(1 / 2 : ℝ)) + |t - v| ^ (-(1 - cutExponent m)))

/-- The bound of the cut rates is integrable on bounded intervals. -/
lemma integrableOn_cutBound (S : Finset ℝ) (m : ℕ) (L R : ℝ) :
    IntegrableOn (cutBound S m) (Icc L R) :=
  (integrable_const 1).add (integrable_finsetSum _ fun v _ =>
    (integrableOn_abs_sub_rpow v (by norm_num) L R).add
      (integrableOn_abs_sub_rpow v (by linarith [(cutExponent_mem m).1]) L R))

variable {X : Type*} [TopologicalSpace X] {G : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Set X} {S : Finset ℝ}

/-- Along a compact family whose critical values lie in `S` a cut rate is at most a small inverse
power of the width times an integrable bound. -/
theorem exists_norm_cutRate_le (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) (hS : ∀ x ∈ K, ∀ q, M.value (G x) q ∈ S) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ δ > 0, ∀ p t,
      ‖M.cutRate (G x) S δ p t‖ ≤ C * min δ 1 ^ (-cutExponent m) * cutBound S m t := by
  classical
  obtain ⟨C, hC, hrate⟩ := exists_pairRate_bound hG hK hM
  obtain ⟨hη, hη2, -⟩ := cutExponent_mem m
  refine ⟨C * (Fintype.card M.Arc + 1), by positivity, fun x hx δ hδ p t => ?_⟩
  set d := min δ 1 ^ (-cutExponent m)
  have hd : 1 ≤ d :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min hδ one_pos) (min_le_right _ _) (by linarith)
  have hterm : ∀ v, 0 ≤ |t - v| ^ (-(1 / 2 : ℝ)) + |t - v| ^ (-(1 - cutExponent m)) := fun v =>
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hH : 1 ≤ cutBound S m t := le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hterm v)
  by_cases ht : ∀ v ∈ S, δ ≤ |t - v|
  swap
  · rw [Mesh.cutRate, indicator_of_notMem (by exact ht), norm_zero]
    positivity
  rw [Mesh.cutRate, indicator_of_mem (by exact ht)]
  refine (hrate x hx p t).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 : ∀ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) ≤
      d * |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) := fun q =>
    le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) hd
  have h2 : ∀ q, |t - M.value (G x) q|⁻¹ ≤
      d * |t - M.value (G x) q| ^ (-(1 - cutExponent m)) := fun q => by
    have hge := (min_le_left δ 1).trans (ht _ (hS x hx q))
    have hpos : 0 < |t - M.value (G x) q| := lt_of_lt_of_le (lt_min hδ one_pos) hge
    calc |t - M.value (G x) q|⁻¹
        = |t - M.value (G x) q| ^ (-cutExponent m) *
            |t - M.value (G x) q| ^ (-(1 - cutExponent m)) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_neg_one]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (lt_min hδ one_pos) hge (by linarith))
          (Real.rpow_nonneg hpos.le _)
  have hsum : (∑ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ))) +
      ∑ q ∈ M.shared p, |t - M.value (G x) q|⁻¹ ≤
      d * (Fintype.card M.Arc * (cutBound S m t - 1)) := by
    calc _ ≤ (∑ q, d * |t - M.value (G x) q| ^ (-(1 / 2 : ℝ))) +
          ∑ q, d * |t - M.value (G x) q| ^ (-(1 - cutExponent m)) :=
          add_le_add (Finset.sum_le_sum fun q _ => h1 q)
            ((Finset.sum_le_sum fun q _ => h2 q).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun q _ _ =>
                mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)))
      _ ≤ _ := by
          rw [← Finset.sum_add_distrib]
          simp only [← mul_add]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [show (Fintype.card M.Arc : ℝ) * (cutBound S m t - 1) =
            ∑ _q : M.Arc, (cutBound S m t - 1) by rw [Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]]
          refine Finset.sum_le_sum fun q _ => ?_
          rw [cutBound, add_sub_cancel_left]
          exact Finset.single_le_sum (f := fun v =>
            |t - v| ^ (-(1 / 2 : ℝ)) + |t - v| ^ (-(1 - cutExponent m)))
            (fun v _ => hterm v) (hS x hx q)
  have hd1 : (1 : ℝ) ≤ d * cutBound S m t := one_le_mul_of_one_le_of_one_le hd hH
  have hN : (0 : ℝ) ≤ Fintype.card M.Arc * d := by positivity
  nlinarith

/-- A cut rate is integrable. -/
lemma IsCriticalMesh.integrable_cutRate (h : IsCriticalMesh M γ) (hS : ∀ q, M.value γ q ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (p : M.Pair) : Integrable (M.cutRate γ S δ p) := by
  obtain ⟨C, -, hbd⟩ := exists_norm_cutRate_le h.isC2Family isCompact_univ (fun _ _ => h)
    (fun _ _ => hS) 0
  set I := Icc (max (M.bottom γ p.1.1) (M.bottom γ p.1.2)) (min (M.top γ p.1.1) (M.top γ p.1.2))
  have hI : IntegrableOn (M.cutRate γ S δ p) I :=
    ((integrableOn_cutBound S 0 _ _).const_mul _).mono'
      (h.measurable_cutRate S δ p).aestronglyMeasurable
      (Eventually.of_forall fun t => hbd () (mem_univ _) δ hδ p t)
  refine hI.integrable_of_forall_notMem_eq_zero fun t ht => ?_
  have : t ∉ M.pairLevels γ p := fun hm => ht (Ioo_subset_Icc_self hm)
  simp [Mesh.cutRate, Mesh.pairRate, indicator_of_notMem this]

/-- A combination of constants with integrable coefficients is integrable. -/
lemma integrable_sum_smul {L 𝔸 : Type*} [Fintype L] [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {f : L → ℝ → ℂ} (hf : ∀ l, Integrable (f l)) (a : L → 𝔸) :
    Integrable fun t => ∑ l, f l t • a l :=
  integrable_finsetSum _ fun l _ => (hf l).smul_const (a l)

/-- The cut form is integrable. -/
lemma IsCriticalMesh.integrable_cutForm (h : IsCriticalMesh M γ) (hS : ∀ q, M.value γ q ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (up : M.Arc → Prop) (m : ℕ) :
    Integrable (M.cutForm up m γ S δ) := by
  show Integrable fun t => ∑ p, M.cutRate γ S δ p t • (M.pairMap up m).op p
  exact integrable_sum_smul (h.integrable_cutRate hS hδ) _

/-- The cut form takes its values in the span of the letters. -/
lemma Mesh.cutForm_mem (up : M.Arc → Prop) (m : ℕ) (S : Finset ℝ) (δ t : ℝ) :
    M.cutForm up m γ S δ t ∈ (M.pairMap up m).letters :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (BoundedWordMap.op_mem_letters _ p)

/-- Along a compact family whose critical values lie in `S` the cut transports, also with the
coefficients scaled by `c`, grow at most like a small inverse power of the width. -/
theorem exists_norm_picardSum_cutForm_le (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) (hS : ∀ x ∈ K, ∀ q, M.value (G x) q ∈ S)
    (up : M.Arc → Prop) (m : ℕ) (c : ℂ) (L R : ℝ) :
    ∃ C, ∀ x ∈ K, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Icc L R, ∀ b ∈ Icc L R, a ≤ b →
      ‖picardSum (m + 1) (fun t => c • M.cutForm up m (G x) S δ t) a b‖ ≤ C * δ ^ (-(1 / 5 : ℝ)) :=
          by
  obtain ⟨C, hC, hbd⟩ := exists_norm_cutRate_le hG hK hM hS m
  obtain ⟨hη, -, hηm⟩ := cutExponent_mem m
  have hbound : ∀ t, 0 ≤ cutBound S m t := fun t => add_nonneg zero_le_one
    (Finset.sum_nonneg fun v _ => add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  set N := ‖c‖ * ∑ p, ‖(M.pairMap up m).op p‖
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun p _ => norm_nonneg _)
  set B := C * N * ∫ t in Icc L R, cutBound S m t
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC hN) (setIntegral_nonneg measurableSet_Icc fun t _ => hbound t)
  refine ⟨(∑ k ∈ Finset.range (m + 1), B ^ k) * ‖(1 : (M.pairMap up m).Operator)‖,
    fun x hx δ hδ a ha b hb hab => ?_⟩
  have hint := ((hM x hx).integrable_cutForm (hS x hx) hδ.1 up m).smul c
  refine (norm_picardSum_le hab hint.intervalIntegrable).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hI : ∫ v in a..b, ‖c • M.cutForm up m (G x) S δ v‖ ≤ B * δ ^ (-cutExponent m) := by
    have hIB : IntegrableOn (cutBound S m) (Icc L R) := integrableOn_cutBound S m L R
    calc ∫ v in a..b, ‖c • M.cutForm up m (G x) S δ v‖
        ≤ ∫ v in a..b, C * δ ^ (-cutExponent m) * N * cutBound S m v := by
          refine intervalIntegral.integral_mono_on hab hint.norm.intervalIntegrable
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
              (hIB.mono_set (Icc_subset_Icc ha.1 hb.2))).const_mul _)
            fun v _ => ?_
          rw [norm_smul, mul_right_comm _ N, mul_left_comm _ ‖c‖, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg c)
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa [min_eq_left hδ.2] using hbd x hx δ hδ.1 p v
      _ ≤ C * δ ^ (-cutExponent m) * N * ∫ v in Icc L R, cutBound S m v := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hC
            (Real.rpow_nonneg hδ.1.le _)) hN)
          exact setIntegral_mono_set hIB (Eventually.of_forall hbound)
            (Eventually.of_forall ((Ioc_subset_Icc_self).trans (Icc_subset_Icc ha.1 hb.2)))
      _ = _ := by ring
  refine (pow_le_pow_left₀ (intervalIntegral.integral_nonneg hab fun v _ => norm_nonneg _) hI
    k).trans ?_
  rw [mul_pow, ← Real.rpow_natCast (δ ^ (-cutExponent m)), ← Real.rpow_mul hδ.1.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 ?_) (pow_nonneg hB k)
  have : (k : ℝ) ≤ m := by exact_mod_cast Finset.mem_range_succ_iff.1 hk
  nlinarith

/-- As the cut shrinks the value of the cut transport at the empty word tends to the term of the
integral. -/
theorem IsCriticalMesh.tendsto_readOff_picardSum (h : IsCriticalMesh M γ)
    (hS : ∀ q, M.value γ q ∈ S) {a b : ℝ} (ha : ∀ v ∈ S, a < v) (hb : ∀ v ∈ S, v < b)
    {x : ChordSpace ℂ (Skeleton.circles n) m} (hx : HasTerm γ m x)
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    Tendsto (fun δ => prefactor m * φ ((M.pairMap (M.GoesUp γ) m).readOff
      (picardSum (m + 1) (M.cutForm (M.GoesUp γ) m γ S δ) a b))) (𝓝[>] 0) (𝓝 (φ x)) := by
  classical
  set σ := M.pairMap (M.GoesUp γ) m
  have hread : ∀ δ > 0, φ (σ.readOff (picardSum (m + 1) (M.cutForm (M.GoesUp γ) m γ S δ) a b)) =
      ∑ c : Fin m → M.Pair, (∫ t in simplex γ m, ∏ j, M.cutRate γ S δ (c j) (t j)) *
        φ (M.wordClass (M.GoesUp γ) c) := by
    intro δ hδ
    have hf := fun p => h.integrable_cutRate hS hδ p
    have hk : ∀ k, σ.readOff (picard (M.cutForm (M.GoesUp γ) m γ S δ) a k b) =
        ∑ c : Fin k → M.Pair, iterIntegral a (fun j => M.cutRate γ S δ (c j)) b •
          σ.toFun (List.ofFn c) := fun k => by
      rw [show M.cutForm (M.GoesUp γ) m γ S δ = fun u => ∑ l, M.cutRate γ S δ l u • σ.op l from rfl,
        picard_eq_sum_words hf σ.op a k b, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, ← σ.readOff_prod, List.map_ofFn]
      rfl
    rw [picardSum, map_sum, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun k hkm => ?_,
      zero_add, hk, map_sum]
    swap
    · rw [hk, Finset.sum_eq_zero fun c _ => ?_, map_zero]
      rw [show σ.toFun (List.ofFn c) = 0 from dif_neg (by
        simp; exact (Finset.mem_range.1 hkm).ne), smul_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, M.pairMap_ofFn]
    congr 1
    rw [← setIntegral_belowSimplex _ (fun j => hf _) (fun j s hs => ?_) b,
      ← integral_indicator (measurableSet_belowSimplex _ b),
      ← integral_indicator (measurableSet_simplex h.smooth h.periodic m)]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases hne : ∀ j, M.cutRate γ S δ (c j) (t j) ≠ 0
      swap
      · obtain ⟨j, hj⟩ := not_forall.1 hne
        have hz : ∏ j, M.cutRate γ S δ (c j) (t j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (not_not.1 hj)
        simp [indicator_apply, hz]
      have hcut : ∀ j, t j ∈ M.pairLevels γ (c j) ∧ ∀ v ∈ S, δ ≤ |t j - v| := fun j => by
        by_contra hcon
        refine hne j ?_
        rcases not_and_or.1 hcon with hc | hc
        · simp [Mesh.cutRate, Mesh.pairRate, indicator_of_notMem hc]
        · exact indicator_of_notMem (by exact hc) _
      have hlev : ∀ j, t j ∈ levels γ := fun j => by
        have hj := (hcut j).1
        simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hj
        refine h.mem_levels ⟨hj.1.1, hj.2.1⟩ fun q e => ?_
        have := (hcut j).2 _ (hS q)
        rw [e, sub_self, abs_zero] at this
        exact not_lt.2 this hδ
      have hlt : ∀ j, t j < b := fun j => by
        obtain ⟨q, hq⟩ := (h.exists_value_lt_of_mem (hcut j).1).2
        exact hq.trans (hb _ (hS q))
      have hiff : t ∈ belowSimplex m b ↔ t ∈ simplex γ m :=
        ⟨fun ht => ⟨ht.1, hlev⟩, fun ht => ⟨ht.1, hlt⟩⟩
      by_cases ht : t ∈ simplex γ m
      · rw [indicator_of_mem (hiff.2 ht), indicator_of_mem ht]
      · rw [indicator_of_notMem (mt hiff.1 ht), indicator_of_notMem ht]
    · refine indicator_apply_eq_zero.2 fun _ => indicator_of_notMem (fun hm => ?_) _
      obtain ⟨q, hq⟩ := (h.exists_value_lt_of_mem hm).1
      exact not_lt.2 hs ((ha _ (hS q)).trans hq)
  have hlim : ∀ c : Fin m → M.Pair,
      Tendsto (fun δ => (∫ t in simplex γ m, ∏ j, M.cutRate γ S δ (c j) (t j)) *
          φ (M.wordClass (M.GoesUp γ) c)) (𝓝[>] 0)
        (𝓝 ((∫ t in simplex γ m, ∏ j, M.pairRate γ (c j) (t j)) *
          φ (M.wordClass (M.GoesUp γ) c))) := by
    intro c
    by_cases hc : M.wordClass (M.GoesUp γ) c = 0
    · simp [hc]
    refine Tendsto.mul_const _ (tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖∏ j, M.pairRate γ (c j) (t j)‖) ?_ ?_ (h.integrableOn_prod_pairRate hc).norm ?_)
    · exact Eventually.of_forall fun δ => (Finset.measurable_prod _ fun j _ =>
        (h.measurable_cutRate S δ (c j)).comp (measurable_pi_apply j)).aestronglyMeasurable
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_
      rw [norm_prod, norm_prod]
      exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => norm_indicator_le_norm_self _
          _
    · have hnull : ∀ᵐ t : Fin m → ℝ, ∀ j, ∀ v ∈ S, t j ≠ v := by
        refine ae_all_iff.2 fun j => (eventually_all_finset S).2 fun v _ => ?_
        have h0 : (volume : Measure (Fin m → ℝ)) {t | t j = v} = 0 := by
          rw [volume_pi]
          exact Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) j v
        exact compl_mem_ae_iff.2 h0
      refine ae_restrict_of_ae (hnull.mono fun t ht => ?_)
      refine tendsto_const_nhds.congr' (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
      refine (eventually_all.2 fun j => (eventually_all_finset S).2 fun v hv =>
        eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 (ht j v hv)))).mono fun δ hδ => ?_
      exact Finset.prod_congr rfl fun j _ => (indicator_of_mem (by exact hδ j) _).symm
  have hval : φ x = prefactor m * ∑ c : Fin m → M.Pair,
      (∫ t in simplex γ m, ∏ j, M.pairRate γ (c j) (t j)) * φ (M.wordClass (M.GoesUp γ) c) := by
    rw [(hx φ).2, setIntegral_congr_fun (measurableSet_simplex h.smooth h.periodic m)
      (g := fun t => ∑ c : Fin m → M.Pair,
        (∏ j, M.pairRate γ (c j) (t j)) * φ (M.wordClass (M.GoesUp γ) c))
      (fun t ht => by simp [h.integrand_eq ht, map_sum]),
      integral_finsetSum _ fun c _ => ?_]
    · simp only [integral_mul_const]
    · by_cases hc : M.wordClass (M.GoesUp γ) c = 0
      · simp [hc]
      · exact (h.integrableOn_prod_pairRate hc).mul_const _
  rw [hval]
  refine Tendsto.congr' ?_ ((tendsto_finsetSum _ fun c _ => hlim c).const_mul (prefactor m))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [hread δ hδ]

end Canon.Kontsevich
