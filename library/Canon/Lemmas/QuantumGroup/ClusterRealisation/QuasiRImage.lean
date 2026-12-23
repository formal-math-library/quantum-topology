import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnFactorisation
import Canon.QuantumGroup.ClusterRealisation.RMatrix

/-!
# The arguments of the factors of the quasi R-matrix

The partial products along the paths of the punctured disc, ordered by their last index and for
equal indices by the path, form words of exponents; the argument of the factor of a root in the
image of the quasi R-matrix is that of the factor of two such words.

## Main results

* `rootArgument_eq`: this comparison.
* `flipCompletion_dilogSeries_e`: the flip of a factor.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuantumGroup.TypeAStraightening QuasiRFactorisation

section RootVectors

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {n : ℕ}

/-- The nodes of a part of the finite chain, as natural numbers. -/
theorem map_val_filter_finRange (p : Fin n → Bool) (a m : ℕ) (ha : a + m ≤ n)
    (h : ∀ l : Fin n, p l = true ↔ a ≤ l ∧ (l : ℕ) < a + m) :
    ((List.finRange n).filter p).map Fin.val = List.range' a m := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ List.pairwise_lt_range' fun x => ?_
  · exact List.pairwise_map.2 (((List.pairwise_lt_finRange n).filter _).imp fun h => h)
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.mem_range'_1]
    exact ⟨fun ⟨l, hl, e⟩ => e ▸ (h l).1 hl, fun hx => ⟨⟨x, by omega⟩, (h _).2 hx, rfl⟩⟩

/-- The root vectors `E_α` of a finite chain are multiples of the iterated q-commutators. -/
theorem intervalRootVectorE_eq_rootVec (q : kˣ) {E : Fin n → A} {G : ℕ → A} (hG : ∀ l : Fin n, G l = E l)
    (i j : Fin n) {d : ℕ} (hd : (i : ℕ) + d = j) :
    intervalRootVectorE q E i j = ((q : k) - (q⁻¹ : kˣ))⁻¹ ^ d • rootVec (q : k) G i d := by
  have aux : ∀ d, (List.range' ((i : ℕ) + 1) d).foldl
      (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * G x - (q : k) • (G x * r))) (G i) =
        ((q : k) - (q⁻¹ : kˣ))⁻¹ ^ d • rootVec (q : k) G i d := by
    intro d
    induction d with
    | zero => simp [rootVec]
    | succ d ih =>
      rw [List.range'_1_concat, List.foldl_append, ih,
        show (i : ℕ) + 1 + d = i + d + 1 by omega]
      simp only [List.foldl_cons, List.foldl_nil, rootVec, qComm, mul_smul_comm, smul_mul_assoc,
        smul_sub, smul_smul, pow_succ]
      match_scalars <;> ring
  rw [← aux, ← map_val_filter_finRange (fun l => decide (i < l ∧ l ≤ j)) ((i : ℕ) + 1) d
    (by omega) (fun l => by simp only [decide_eq_true_eq, Fin.lt_def, Fin.le_def]; omega),
    List.foldl_map, intervalRootVectorE, List.foldl_map]
  simp only [hG]

/-- The root vectors `F_α` of a finite chain are multiples of the iterated q-commutators. -/
theorem intervalRootVectorF_eq_rootVec (q : kˣ) {F : Fin n → A} {G : ℕ → A} (hG : ∀ l : Fin n, G l = F l)
    (i j : Fin n) {d : ℕ} (hd : (i : ℕ) + d = j) :
    intervalRootVectorF q F i j =
      (-((q : k)⁻¹) * ((q : k) - (q⁻¹ : kˣ))⁻¹) ^ d • rootVec (q : k) G i d := by
  have aux : ∀ d, (List.range' ((i : ℕ) + 1) d).foldl
      (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (G x * r - ((q⁻¹ : kˣ) : k) • (r * G x))) (G i) =
        (-((q : k)⁻¹) * ((q : k) - (q⁻¹ : kˣ))⁻¹) ^ d • rootVec (q : k) G i d := by
    intro d
    induction d with
    | zero => simp [rootVec]
    | succ d ih =>
      rw [List.range'_1_concat, List.foldl_append, ih,
        show (i : ℕ) + 1 + d = i + d + 1 by omega]
      simp only [List.foldl_cons, List.foldl_nil, rootVec, qComm,
        Units.val_inv_eq_inv_val, mul_smul_comm,
        smul_mul_assoc, smul_sub, smul_smul, pow_succ]
      match_scalars <;> field_simp
  rw [← aux, ← map_val_filter_finRange (fun l => decide (i < l ∧ l ≤ j)) ((i : ℕ) + 1) d
    (by omega) (fun l => by simp only [decide_eq_true_eq, Fin.lt_def, Fin.le_def]; omega),
    List.foldl_map, intervalRootVectorF, List.foldl_map]
  simp only [hG]

end RootVectors

variable {n : ℕ}

/-- The form of two punctured discs is skew symmetric. -/
theorem form_doubleMatrix_swap (a b : DiscVertex n ⊕ DiscVertex n → ℤ) :
    quiverForm (doubleMatrix n) b a = -quiverForm (doubleMatrix n) a b := by
  rw [← Sum.elim_comp_inl_inr a, ← Sum.elim_comp_inl_inr b, form_doubleMatrix, form_doubleMatrix,
    form_discMatrix_swap, form_discMatrix_swap (a ∘ Sum.inr)]
  ring

/-- The total degree of the first `j` vertices of a path is `j`. -/
theorem sum_pathExponent (s : Bool) (i : Fin n) {j : ℕ} (hj : j ≤ 2 * (i : ℕ) + 3) :
    ∑ x, pathExponent s i j x = j := by
  simp only [pathExponent, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Fin.card_filter_val_lt, hj]

/-- The partial product `p` may stand before `p'` in a word of partial products: both are on one
path and `p` is shorter, or they are on paths that are not neighbours, or on neighbouring paths
and the index of the upper one is below that of the lower one if and only if the upper one is
first. -/
def Precedes (p p' : Fin n × ℕ) : Prop :=
  (p.1 = p'.1 → p.2 < p'.2) ∧
    ((p.1 : ℕ) = p'.1 + 1 → p.2 ≤ p'.2 + 1 ∧ (p.2 < (p.1 : ℕ) + 2 → p.2 ≤ p'.2)) ∧
    ((p.1 : ℕ) + 1 = p'.1 → ¬ (p'.2 ≤ p.2 + 1 ∧ (p'.2 < (p'.1 : ℕ) + 2 → p'.2 ≤ p.2)))

/-- The form on two partial products in the order `Precedes` is the negated Cartan entry. -/
theorem form_of_precedes (s : Bool) {p p' : Fin n × ℕ} (h : Precedes p p')
    (hp : 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1 : ℕ) + 2) (hp' : 1 ≤ p'.2 ∧ p'.2 ≤ 2 * (p'.1 : ℕ) + 2) :
    quiverForm (discMatrix n) (pathExponent s p.1 p.2) (pathExponent s p'.1 p'.2) =
      negCartan p.1 p'.1 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  obtain ⟨h0, h1, h2⟩ := h
  dsimp only at *
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  obtain ⟨J', rfl⟩ : ∃ J', j' = J' + 1 := ⟨j' - 1, by omega⟩
  unfold negCartan
  rcases (show (i : ℕ) = i' ∨ (i : ℕ) = i' + 1 ∨ (i : ℕ) + 1 = i' ∨
      ((i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) by omega) with c | c | c | c
  · obtain rfl := Fin.ext c
    have := h0 rfl
    rw [form_pathExponent_self s i (show J < J' by omega) (by omega), if_pos rfl]
  · have := h1 c
    rw [form_pathExponent_succ s i' i c (by omega) (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega), if_pos (by omega)]
  · have := h2 c
    rw [form_discMatrix_swap, form_pathExponent_succ s i i' c.symm (by omega) (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    norm_num
  · rw [form_pathExponent_far s i i' c (by omega) (by omega), if_neg (by omega), if_neg (by omega)]

/-- The partial products of the paths of one system, as pairs of a path and a length, ordered by
the index `r = j - i - 2` of the last vertex and then upwards in the path for `r < 0` and
downwards for `r ≥ 0`. -/
def pathWord (n : ℕ) : List (Fin n × ℕ) :=
  ((List.range n).flatMap fun s => ((List.finRange n).filter fun i => n ≤ i.val + 1 + s).map
      fun i => (i, i.val + 2 + s - n)) ++
    (List.range n).flatMap fun r => ((List.finRange n).reverse.filter fun i => r ≤ i.val).map
      fun i => (i, r + i.val + 2)

/-- The members of `pathWord`. -/
theorem mem_pathWord {p : Fin n × ℕ} :
    p ∈ pathWord n ↔ 1 ≤ p.2 ∧ p.2 ≤ 2 * (p.1 : ℕ) + 2 := by
  obtain ⟨i, j⟩ := p
  have hi := i.isLt
  simp only [pathWord, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_finRange, List.mem_reverse, true_and, decide_eq_true_eq,
    Prod.ext_iff]
  constructor
  · rintro (⟨s, hs, i', h, rfl, rfl⟩ | ⟨r, hr, i', h, rfl, rfl⟩) <;> omega
  · intro h
    by_cases c : j ≤ i + 1
    · exact Or.inl ⟨j + n - i - 2, by omega, i, by omega, rfl, by omega⟩
    · exact Or.inr ⟨j - i - 2, by omega, i, by omega, rfl, by omega⟩

/-- `pathWord` is ordered by `Precedes`. -/
theorem pairwise_pathWord : (pathWord n).Pairwise Precedes := by
  rw [pathWord, List.pairwise_append, List.pairwise_flatMap, List.pairwise_flatMap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rw [List.mem_range] at hs
    rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange n).filter _).imp_of_mem fun {a b} ha hb h => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    have := b.isLt
    rw [Fin.lt_def] at h
    simp only [Precedes, Fin.ext_iff]
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {s s'} hs hs' h p hp p' hp' => ?_
    rw [List.mem_range] at hs hs'
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hp'
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hp'
    have := a.isLt
    have := b.isLt
    simp only [Precedes, Fin.ext_iff]
    omega
  · intro r hr
    rw [List.pairwise_map]
    refine ((List.pairwise_reverse.2 (List.pairwise_lt_finRange n)).filter _).imp_of_mem
      fun {a b} ha hb h => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    rw [Fin.lt_def] at h
    simp only [Precedes, Fin.ext_iff]
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {s s'} hs hs' h p hp p' hp' => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hp'
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hp'
    simp only [Precedes, Fin.ext_iff]
    omega
  · intro p hp p' hp'
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp hp'
    obtain ⟨s, hs, a, ⟨-, ha⟩, rfl⟩ := hp
    obtain ⟨r, hr, b, ⟨-, hb⟩, rfl⟩ := hp'
    have := a.isLt
    have := b.isLt
    simp only [Precedes, Fin.ext_iff]
    omega

/-- The lengths of the partial products of one path come in increasing order. -/
theorem filter_pathWord (i : Fin n) :
    (pathWord n).filter (fun p => p.1 = i) =
      (List.range' 1 (2 * (i : ℕ) + 2)).map fun j => (i, j) := by
  refine List.Pairwise.eq_of_mem_iff (r := fun p p' : Fin n × ℕ => p.2 < p'.2) ?_
    (List.pairwise_map.2 List.pairwise_lt_range') fun p => ?_
  · refine (pairwise_pathWord.filter _).imp_of_mem fun {a b} ha hb h => ?_
    simp only [List.mem_filter, decide_eq_true_eq, mem_pathWord] at ha hb
    exact h.1 (ha.2.trans hb.2.symm)
  · simp only [List.mem_filter, decide_eq_true_eq, mem_pathWord, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨p.2, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by dsimp only; omega, rfl⟩

/-- The word of the partial products of the `V`-paths in the first factor, by the nodes of
`E`. -/
def eWord (n : ℕ) : List (ℕ × (DiscVertex n ⊕ DiscVertex n → ℤ)) :=
  (pathWord n).map fun p => ((p.1 : ℕ), Sum.elim (pathExponent false p.1 p.2) 0)

/-- The word of the partial products of the `Λ`-paths in the second factor, by the nodes of
`F`. -/
def fWord (n : ℕ) : List (ℕ × (DiscVertex n ⊕ DiscVertex n → ℤ)) :=
  (pathWord n).map fun p => ((p.1.rev : ℕ), Sum.elim 0 (pathExponent true p.1 p.2))

/-- The exponents of the pairs of a `Λ`-partial product and a `V`-partial product of a common
node, in the order of the factorisation. -/
def pairExponents (n : ℕ) : List (DiscVertex n ⊕ DiscVertex n → ℤ) :=
  (pathWord n).flatMap fun p => (List.range' 1 (2 * (p.1.rev : ℕ) + 2)).map fun j =>
    Sum.elim (pathExponent false p.1.rev j) (pathExponent true p.1 p.2)

/-- The first word is a word of exponents for the total degree. -/
theorem isExponentWord_eWord :
    IsExponentWord (quiverForm (doubleMatrix n)) (totalDegree n) n (eWord n) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact x.1.isLt
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    rw [mem_pathWord] at hx
    show 0 < ∑ y, Sum.elim (pathExponent false x.1 x.2) 0 y
    simp [sum_pathExponent false x.1 (j := x.2) (by omega)]
    omega
  · refine List.pairwise_map.2 (pairwise_pathWord.imp_of_mem fun {a b} ha hb h => ?_)
    rw [mem_pathWord] at ha hb
    rw [form_doubleMatrix, form_of_precedes false h ha hb]
    simp

/-- The second word is a word of exponents for the total degree. -/
theorem isExponentWord_fWord :
    IsExponentWord (quiverForm (doubleMatrix n)) (totalDegree n) n (fWord n) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact x.1.rev.isLt
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    rw [mem_pathWord] at hx
    show 0 < ∑ y, Sum.elim 0 (pathExponent true x.1 x.2) y
    simp [sum_pathExponent true x.1 (j := x.2) (by omega)]
    omega
  · refine List.pairwise_map.2 (pairwise_pathWord.imp_of_mem fun {a b} ha hb h => ?_)
    rw [mem_pathWord] at ha hb
    rw [form_doubleMatrix, form_of_precedes true h ha hb]
    have := a.1.isLt
    have := b.1.isLt
    simp only [map_zero, zero_add, negCartan, Fin.val_rev]
    split_ifs <;> omega

/-- The two words are orthogonal. -/
theorem form_eWord_fWord : ∀ p ∈ eWord n, ∀ r ∈ fWord n,
    quiverForm (doubleMatrix n) p.2 r.2 = 0 := by
  intro p hp r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
  rw [form_doubleMatrix]
  simp

variable {k : Type*} [Field k] {v : kˣ}

/-- The completion map is the map placing monomials at their degree. -/
theorem toCompletion_eq_torusToHahn :
    toCompletion v = torusToHahn v (quiverForm (doubleMatrix n)) (totalDegree n) := rfl

/-- The coefficients of the quantum dilogarithm agree with the recursively defined ones. -/
theorem dilogCoeff_eq (q : k) (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (j : ℕ) :
    dilogCoeff q j = NoncommutativeDilog.dilogCoeff q j := by
  induction j with
  | zero => simp [dilogCoeff]
  | succ j ih =>
    rw [NoncommutativeDilog.dilogCoeff, ← ih, dilogCoeff, dilogCoeff, Finset.prod_range_succ,
      pow_succ]
    have h : 1 - q ^ (2 * (j + 1)) ≠ 0 := sub_ne_zero.2 (hq _ j.succ_pos).symm
    have h' : q ^ (2 * (j + 1)) - 1 ≠ 0 := sub_ne_zero.2 (hq _ j.succ_pos)
    have h'' : ∏ l ∈ Finset.range j, (1 - q ^ (2 * (l + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => sub_ne_zero.2 (hq _ l.succ_pos).symm
    field_simp
    ring

/-- The quantum dilogarithm of a power series without constant term. -/
theorem dilogSeries_ofPowerSeries (hq : IsGeneric ((v : k) ^ 2))
    {x : PowerSeries (DoubleTorus k v n)} (hx : PowerSeries.constantCoeff x = 0) :
    dilogSeries v (v ^ 2) (HahnSeries.ofPowerSeries ℤ _ x) =
      HahnSeries.ofPowerSeries ℤ _ (NoncommutativeDilog.dilog ((v : k) ^ 2) x) := by
  refine HahnSeries.ext ?_
  funext d
  show (if (0 : ℤ) ≤ d then _ else 0) = _
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_ofPowerSeries_dilog _ hx (lt_add_one m), HahnSeries.coeff_sum]
    simp [dilogCoeff_eq _ hq.pow_ne_one]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    simp only [Set.mem_range, not_exists]
    intro m hm
    exact h (hm ▸ Int.natCast_nonneg m)

/-- The quantum dilogarithm of a monomial of positive degree. -/
theorem dilogSeries_toCompletion_e (hq : IsGeneric ((v : k) ^ 2))
    {c : DiscVertex n ⊕ DiscVertex n → ℤ} (hc : 0 < totalDegree n c) :
    dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c)) =
      hahnDilog v (quiverForm (doubleMatrix n)) (totalDegree n) c := by
  rw [toCompletion_eq_torusToHahn, torusToHahn_e, ← ofPowerSeries_gradedMonomial hc.le,
    dilogSeries_ofPowerSeries hq (constantCoeff_gradedMonomial hc)]
  rfl

/-- The members of the first word at one node. -/
theorem filter_eWord (i : Fin n) :
    (eWord n).filter (fun p => p.1 = (i : ℕ)) =
      (List.range' 1 (2 * (i : ℕ) + 2)).map fun j =>
        ((i : ℕ), Sum.elim (pathExponent false i j) 0) := by
  rw [eWord, List.filter_map, show ((fun p => decide (p.1 = (i : ℕ))) ∘ fun p : Fin n × ℕ =>
    ((p.1 : ℕ), Sum.elim (pathExponent false p.1 p.2) (0 : DiscVertex n → ℤ))) =
    fun p => decide (p.1 = i) by funext p; simp [Fin.ext_iff], filter_pathWord, List.map_map]
  rfl

/-- The members of the second word at one node. -/
theorem filter_fWord (i : Fin n) :
    (fWord n).filter (fun p => p.1 = (i : ℕ)) =
      (List.range' 1 (2 * (i.rev : ℕ) + 2)).map fun j =>
        ((i : ℕ), Sum.elim (0 : DiscVertex n → ℤ) (pathExponent true i.rev j)) := by
  rw [fWord, List.filter_map, show ((fun p => decide (p.1 = (i : ℕ))) ∘ fun p : Fin n × ℕ =>
    ((p.1.rev : ℕ), Sum.elim (0 : DiscVertex n → ℤ) (pathExponent true p.1 p.2))) =
    fun p => decide (p.1 = i.rev) by
      funext p
      simp only [Function.comp_apply, ← Fin.ext_iff, Fin.rev_eq_iff],
    filter_pathWord, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, Fin.rev_rev]

/-- There are no path sums beyond the last node. -/
theorem torusFamily_eq_zero {φ : (DiscVertex n ⊕ DiscVertex n → ℤ) →+ ℤ}
    {l : List (ℕ × (DiscVertex n ⊕ DiscVertex n → ℤ))}
    (hl : IsExponentWord (quiverForm (doubleMatrix n)) φ n l) {i : ℕ} (hi : n ≤ i) :
    torusFamily v (quiverForm (doubleMatrix n)) l i = 0 := by
  rw [torusFamily, List.filter_eq_nil_iff.2 fun p hp => by have := hl.lt p hp; simp; omega]
  simp

/-- The path sums of the word of `V`-paths are those of the images of the `E i`. -/
theorem torusFamily_eWord (i : Fin n) :
    torusFamily v (quiverForm (doubleMatrix n)) (eWord n) i = firstFactor v (pathImage v false i) := by
  rw [torusFamily, filter_eWord, pathImage, map_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range']
  refine Finset.sum_congr (Finset.ext fun j => by simp; omega) fun j _ => ?_
  simp only [Function.comp_apply, firstFactor, QuantumTorus.map_e]
  rfl

/-- The path sums of the word of `Λ`-paths are those of the images of the `F i`. -/
theorem torusFamily_fWord (i : Fin n) :
    -torusFamily v (quiverForm (doubleMatrix n)) (fWord n) i = secondFactor v (-pathImage v true i.rev) := by
  rw [torusFamily, filter_fWord, pathImage, map_neg, map_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range']
  refine congrArg Neg.neg (Finset.sum_congr (Finset.ext fun j => by simp; omega) fun j _ => ?_)
  simp only [Function.comp_apply, secondFactor, QuantumTorus.map_e]
  rfl

/-- The argument of a factor of the quasi R-matrix is that of the factor of the two words. -/
theorem rootArgument_eq (hq : IsGeneric ((v : k) ^ 2)) (i j : Fin n) {d : ℕ}
    (hd : (i : ℕ) + d = j) :
    toCompletion v (-(firstFactor v (intervalRootVectorE (v ^ 2) (pathImage v false) i j) *
      secondFactor v (intervalRootVectorF (v ^ 2) (fun l => -pathImage v true l.rev) i j))) =
      HahnSeries.ofPowerSeries ℤ _
        (-(rootVec ((v : k) ^ 2) (exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (eWord n)) i d *
          lowerRootVector ((v : k) ^ 2)
            (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (fWord n) l) i d)) := by
  set δ := (v : k) ^ 2 - ((v : k) ^ 2)⁻¹ with hδ
  set GE : ℕ → DiscTorus k v n := fun l => if h : l < n then pathImage v false ⟨l, h⟩ else 0 with hGE
  set GF : ℕ → DiscTorus k v n := fun l => if h : l < n then -pathImage v true (Fin.rev ⟨l, h⟩) else 0 with hGF
  have hW : torusFamily v (quiverForm (doubleMatrix n)) (eWord n) =
      fun l => firstFactor v (GE l) := by
    funext l
    by_cases h : l < n
    · simp only [hGE, dif_pos h]
      exact torusFamily_eWord ⟨l, h⟩
    · simp [hGE, h, torusFamily_eq_zero isExponentWord_eWord (not_lt.1 h)]
  have hM : (fun l => -torusFamily v (quiverForm (doubleMatrix n)) (fWord n) l) =
      fun l => secondFactor v (GF l) := by
    funext l
    by_cases h : l < n
    · simp only [hGF, dif_pos h]
      exact torusFamily_fWord ⟨l, h⟩
    · simp [hGF, h, torusFamily_eq_zero isExponentWord_fWord (not_lt.1 h)]
  rw [ofPowerSeries_rootArg (isExponentWord_eWord.pos) (isExponentWord_fWord.pos), hW, hM,
    ← map_rootVec, ← map_rootVec,
    intervalRootVectorE_eq_rootVec (v ^ 2) (G := GE) (fun l => by simp [hGE]) i j hd,
    intervalRootVectorF_eq_rootVec (v ^ 2) (G := GF) (fun l => by simp [hGF]) i j hd,
    toCompletion_eq_torusToHahn, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← hδ,
    map_smul, map_smul, smul_mul_smul_comm]
  congr 2
  rw [rootScalar, ← hδ]
  have := hq.sub_inv_ne_zero
  rw [← hδ] at this
  congr 1
  field_simp
  ring

/-- The argument of a factor of the two words has no constant term. -/
theorem constantCoeff_rootArgument (a d : ℕ) :
    PowerSeries.constantCoeff
      (-(rootVec ((v : k) ^ 2) (exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (eWord n)) a d *
        lowerRootVector ((v : k) ^ 2)
          (fun l => -exponentFamily v (quiverForm (doubleMatrix n)) (totalDegree n) (fWord n) l) a d)) = 0 := by
  rw [map_neg, map_mul, constantCoeff_rootVector (fun i => ?_) a d, zero_mul, neg_zero]
  rw [exponentFamily, wordFamily_apply, map_list_sum, List.sum_eq_zero]
  intro x hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨-, ⟨-, ⟨⟨p, hp, rfl⟩, -⟩, rfl⟩, rfl⟩ := hx
  exact constantCoeff_gradedMonomial (isExponentWord_eWord.pos p hp)

/-- A product over the normal ordering as a product over left ends and lengths. -/
theorem map_normalOrdering {β : Type*} (f : Fin n × Fin n → β) (g : ℕ → ℕ → β)
    (h : ∀ (i j : Fin n) (d : ℕ), (i : ℕ) + d = j → f (i, j) = g i d) :
    (normalOrdering n).map f =
      (List.range n).flatMap fun a => (List.range (n - a)).map fun d => g a d := by
  rw [normalOrdering, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have hi := i.isLt
  rw [List.map_map,
    show ((List.range (n - i)).map fun d => g i d) =
      (((List.finRange n).filter fun l => decide (i ≤ l)).map Fin.val).map
        fun x => g i (x - i) by
      rw [map_val_filter_finRange (fun l => decide (i ≤ l)) i (n - i) (by omega) (fun l => by
        have := l.isLt
        simp only [decide_eq_true_eq, Fin.le_def]; omega),
        List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun d _ => by simp,
    List.map_map]
  refine List.map_congr_left fun l hl => h i l _ ?_
  have : i ≤ l := by simpa using List.of_mem_filter hl
  rw [Fin.le_def] at this
  omega

omit [Field k] in
/-- An algebra map carries the root vectors to those of the images, both families. -/
theorem map_intervalRootVector {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (q : kˣ) (φ : A →ₐ[k] B) (x : Fin n → A) (i j : Fin n) :
    φ (intervalRootVectorE q x i j) = intervalRootVectorE q (fun l => φ (x l)) i j ∧
      φ (intervalRootVectorF q x i j) = intervalRootVectorF q (fun l => φ (x l)) i j := by
  simp only [intervalRootVectorE, intervalRootVectorF, List.foldl_map]
  generalize ((List.finRange n).filter fun l => i < l ∧ l ≤ j) = L
  generalize x i = a
  induction L generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b L ih => simp only [List.foldl_cons, (ih _).1, (ih _).2, map_smul, map_sub, map_mul,
      and_self]

/-- The flip of the completion is multiplicative on products of lists. -/
theorem flipCompletion_list_prod (l : List (Completion k v n)) :
    flipCompletion v l.prod = (l.map (flipCompletion v)).prod := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, flipCompletion]
    ext d
    by_cases h : d = 0 <;> simp [h]
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    exact HahnSeries.map_mul
      ((flip v : DoubleTorus k v n →ₐ[k] DoubleTorus k v n) : DoubleTorus k v n →ₙ+* DoubleTorus k v n)

/-- The total degree is invariant under the exchange of the tensor factors. -/
theorem totalDegree_swapExponent (c : DiscVertex n ⊕ DiscVertex n → ℤ) :
    totalDegree n (swapExponent n c) = totalDegree n c :=
  Equiv.sum_comp (Equiv.sumComm (DiscVertex n) (DiscVertex n)) c

/-- The flip of the quantum dilogarithm of a monomial of positive degree. -/
theorem flipCompletion_dilogSeries_e (hq : IsGeneric ((v : k) ^ 2))
    {c : DiscVertex n ⊕ DiscVertex n → ℤ} (hc : 0 < totalDegree n c) :
    flipCompletion v (dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))) =
      dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ (swapExponent n c))) := by
  have hc' : 0 < totalDegree n (swapExponent n c) := by rwa [totalDegree_swapExponent]
  rw [dilogSeries_toCompletion_e hq hc, dilogSeries_toCompletion_e hq hc', flipCompletion]
  refine HahnSeries.ext ?_
  funext d
  rw [HahnSeries.map_coeff]
  rcases lt_or_ge d 0 with h | h
  · have key : ∀ x : PowerSeries (DoubleTorus k v n),
        (HahnSeries.ofPowerSeries ℤ _ x).coeff d = 0 := fun x => by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      simp only [Set.mem_range, not_exists]
      intro m hm
      exact absurd (hm ▸ Int.natCast_nonneg m) (not_le.2 h)
    rw [hahnDilog, hahnDilog, key, key, map_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_hahnDilog hc, coeff_hahnDilog hc', totalDegree_swapExponent]
    split_ifs
    · simp [flip, QuantumTorus.map_e]
    · exact map_zero _

/-- The exponents of the pairs with the two tensor factors exchanged. -/
def flippedPairExponents (n : ℕ) : List (DiscVertex n ⊕ DiscVertex n → ℤ) :=
  (pathWord n).flatMap fun p => (List.range' 1 (2 * (p.1.rev : ℕ) + 2)).map fun j =>
    Sum.elim (pathExponent true p.1 p.2) (pathExponent false p.1.rev j)

/-- The exchange of the factors on the exponents of the pairs. -/
theorem map_swapExponent_pairExponents :
    (pairExponents n).map (swapExponent n) = flippedPairExponents n := by
  rw [pairExponents, flippedPairExponents, List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  ext (x | x) <;> rfl

/-- The exponents of the pairs have positive degree. -/
theorem totalDegree_pairExponents_pos {c : DiscVertex n ⊕ DiscVertex n → ℤ}
    (hc : c ∈ pairExponents n) : 0 < totalDegree n c := by
  simp only [pairExponents, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hc
  obtain ⟨p, hp, j, hj, rfl⟩ := hc
  rw [mem_pathWord] at hp
  show 0 < ∑ x, Sum.elim (pathExponent false p.1.rev j) (pathExponent true p.1 p.2) x
  simp [Fintype.sum_sum_type, sum_pathExponent false p.1.rev (j := j) (by omega),
    sum_pathExponent true p.1 (j := p.2) (by omega)]
  omega

/-- A parameter that is no root of unity is generic. -/
theorem isGeneric_sq (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) : IsGeneric ((v : k) ^ 2) :=
  ⟨pow_ne_zero 2 v.ne_zero, fun m hm h => hv (2 * (2 * m)) (by omega) (by rwa [pow_mul])⟩

end QuantumGroup.ClusterRealisation
