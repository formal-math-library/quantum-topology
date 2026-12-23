import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Index
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The two extended Haagerup graphs as string graphs

The first graph has as initial vertices the eight at even distance from the base, the second those
at odd distance, below which the connection puts them. The eigenvalue is `√l` for the index `l`,
and the eigenvectors are integral quadratic polynomials in `l`, divided by `√l` at the odd
vertices.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.polyValue`: the value of an integral quadratic at `l`.
* `SmallIndexSubfactors.ExtendedHaagerup.graph`, `dualGraph`: the two string graphs.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The value at the index of `x.1 + x.2.1 l + x.2.2 l²`. -/
noncomputable def polyValue : ℤ × ℤ × ℤ →+ ℝ where
  toFun x := x.1 + x.2.1 * indexValue + x.2.2 * indexValue ^ 2
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- Multiplication by `l` on the coefficients. -/
def mulIndex (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (5 * x.2.2, x.1 - 17 * x.2.2, x.2.1 + 8 * x.2.2)

/-- `mulIndex` multiplies the value by the index. -/
theorem polyValue_mulIndex (x : ℤ × ℤ × ℤ) :
    polyValue (mulIndex x) = indexValue * polyValue x := by
  simp only [polyValue, mulIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.2.2 : ℝ) * indexValue_root

/-- The eigenvalue `√l`. -/
noncomputable def β : ℝ :=
  Real.sqrt indexValue

/-- The square of `β`. -/
theorem β_mul_self : β * β = indexValue :=
  Real.mul_self_sqrt (by linarith [lt_indexValue])

/-- `β` is greater than one. -/
theorem one_lt_β : 1 < β := by
  rw [β, Real.lt_sqrt (by norm_num)]
  linarith [lt_indexValue]

/-- `β` is positive. -/
theorem β_pos : 0 < β :=
  zero_lt_one.trans one_lt_β

/-- The lower rational approximation of `l`, times `10 ^ 60`. -/
def lowerIndex : ℤ :=
  4377202853972957711721750493160120413614347423362179148553222

/-- The rational bounds of the index. -/
theorem indexValue_mem : (lowerIndex : ℝ) / 10 ^ 60 < indexValue ∧
    indexValue ≤ ((lowerIndex : ℝ) + 1) / 10 ^ 60 := by
  refine ⟨(lt_indexValue_iff (by norm_num [lowerIndex])).2 (by norm_num [lowerIndex]),
    not_lt.1 fun h => ?_⟩
  have := (lt_indexValue_iff (by norm_num [lowerIndex])).1 h
  norm_num [lowerIndex] at this

/-- The quadratic is positive at both rational bounds of `l` and of `l²`, taken termwise. -/
def IsPosValue (x : ℤ × ℤ × ℤ) : Prop :=
  0 < x.1 * 10 ^ 120 + min (x.2.1 * lowerIndex) (x.2.1 * (lowerIndex + 1)) * 10 ^ 60 +
    min (x.2.2 * lowerIndex ^ 2) (x.2.2 * (lowerIndex + 1) ^ 2)

/-- The criterion is decidable. -/
instance : DecidablePred IsPosValue := fun x => by
  unfold IsPosValue
  infer_instance

/-- A linear form on an interval is at least the smaller value at the ends. -/
private theorem min_le_mul {c a b t : ℝ} (h₁ : a ≤ t) (h₂ : t ≤ b) :
    min (c * a) (c * b) ≤ c * t := by
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ hc)

/-- A quadratic with the criterion has positive value. -/
theorem polyValue_pos {x : ℤ × ℤ × ℤ} (h : IsPosValue x) : 0 < polyValue x := by
  obtain ⟨h₁, h₂⟩ := indexValue_mem
  rw [div_lt_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  have hc : (0 : ℝ) < (x.1 : ℝ) * 10 ^ 120 +
      min ((x.2.1 : ℝ) * lowerIndex) (x.2.1 * ((lowerIndex : ℝ) + 1)) * 10 ^ 60 +
      min ((x.2.2 : ℝ) * (lowerIndex : ℝ) ^ 2) (x.2.2 * ((lowerIndex : ℝ) + 1) ^ 2) := by
    unfold IsPosValue at h
    exact_mod_cast h
  have hpos : (0 : ℝ) ≤ lowerIndex := by norm_num [lowerIndex]
  have e₁ := min_le_mul (c := (x.2.1 : ℝ)) h₁.le h₂
  have e₂ := min_le_mul (c := (x.2.2 : ℝ)) (pow_le_pow_left₀ hpos h₁.le 2)
    (pow_le_pow_left₀ (hpos.trans h₁.le) h₂ 2)
  refine pos_of_mul_pos_left (b := (10 : ℝ) ^ 120) ?_ (by positivity)
  calc (0 : ℝ) < _ := hc
    _ ≤ (x.1 : ℝ) * 10 ^ 120 + x.2.1 * (indexValue * 10 ^ 60) * 10 ^ 60 +
        x.2.2 * (indexValue * 10 ^ 60) ^ 2 := by gcongr
    _ = polyValue x * 10 ^ 120 := by
        simp only [polyValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        ring

/-- The weight with coefficient table `T` and even vertices `e`: the value of the entry, divided
by `β` at the other vertices. -/
noncomputable def weightOf {n : ℕ} (T : Fin n → ℤ × ℤ × ℤ) (e : Fin n → Bool) (a : Fin n) : ℝ :=
  if e a = true then polyValue (T a) else polyValue (T a) / β

/-- Such weights are positive if the entries have the criterion. -/
theorem weightOf_pos {n : ℕ} {T : Fin n → ℤ × ℤ × ℤ} (hT : ∀ a, IsPosValue (T a))
    (e : Fin n → Bool) (a : Fin n) : 0 < weightOf T e a := by
  unfold weightOf
  split_ifs
  · exact polyValue_pos (hT a)
  · exact div_pos (polyValue_pos (hT a)) β_pos

/-- The eigenvector equation between vertices of one parity and a vertex of the other: the
entries add up to `l` times its entry if it is even, to its entry if it is odd. -/
theorem sum_weightOf {m n : ℕ} {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (T : Fin n → ℤ × ℤ × ℤ) (e : Fin n → Bool) (U : Fin m → ℤ × ℤ × ℤ) (u : Fin m → Bool)
    (f : ι → Fin n) (a : Fin m) (hb : ∀ i, p i → e (f i) = !u a)
    (h : ∑ i, (if p i then T (f i) else 0) = if u a = true then mulIndex (U a) else U a) :
    ∑ i, (if p i then weightOf T e (f i) else 0) = β * weightOf U u a := by
  have e1 : ∀ i, (if p i then weightOf T e (f i) else 0) =
      (if u a = true then β⁻¹ else 1) * polyValue (if p i then T (f i) else 0) := fun i => by
    by_cases hi : p i
    · rw [if_pos hi, if_pos hi, weightOf, hb i hi]
      cases u a
      · simp
      · simp [div_eq_inv_mul]
    · rw [if_neg hi, if_neg hi, map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← map_sum, h, weightOf]
  have hβ := β_pos.ne'
  cases u a
  · simp only [Bool.false_eq_true, if_false, one_mul]
    field_simp
  · simp only [if_true, polyValue_mulIndex, ← β_mul_self]
    field_simp

/-- The entries of the eigenvector of the first graph. -/
def weightTable : Fin 14 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (-1, 1, 0), (0, -2, 1), (1, -3, 1), (5, -14, 4), (4, -11, 3),
    (10, -33, 9), (3, -11, 3), (5, -15, 4), (2, -4, 1), (3, -11, 3), (5, -15, 4),
    (2, -4, 1)]

/-- The entries of the eigenvector of the second graph. -/
def dualWeightTable : Fin 12 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (-1, 1, 0), (0, -2, 1), (1, -3, 1), (5, -14, 4), (4, -11, 3),
    (10, -33, 9), (5, -15, 4), (1, -7, 2), (5, -15, 4), (5, -15, 4)]

/-- The vertices at even distance from the base of the first graph. -/
def isEvenVertex : Fin 14 → Bool :=
  ![true, false, true, false, true, false, true, false, true, false, true, true, false, true]

/-- The vertices at even distance from the base of the second graph. -/
def isDualEvenVertex : Fin 12 → Bool :=
  ![true, false, true, false, true, false, true, false, true, true, false, false]

/-- The edges of the first graph. -/
def adjTable (a b : Fin 14) : Bool :=
  decide (PointedGraph.extendedHaagerup.adj a b = 1)

/-- The edges of the second graph. -/
def dualAdjTable (a b : Fin 12) : Bool :=
  decide (PointedGraph.extendedHaagerupDual.adj a b = 1)

/-- The first extended Haagerup graph, initial at the even vertices. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin 14
  adj a b := adjTable a b = true
  adj_symm {a b} := by
    revert a b
    decide +kernel
  start a := isEvenVertex a = true
  start_iff_not {a b} := by
    revert a b
    decide +kernel
  μ := weightOf weightTable isEvenVertex
  μ_pos := weightOf_pos (by decide +kernel) _
  β := β
  β_pos := β_pos
  sum_μ a := sum_weightOf (fun b => adjTable a b = true) weightTable isEvenVertex weightTable
    isEvenVertex (fun b => b) a (by revert a; decide +kernel) (by revert a; decide +kernel)

/-- The second extended Haagerup graph, initial at the odd vertices. -/
@[reducible] noncomputable def dualGraph : StringGraph where
  V := Fin 12
  adj a b := dualAdjTable a b = true
  adj_symm {a b} := by
    revert a b
    decide +kernel
  start a := isDualEvenVertex a = false
  start_iff_not {a b} := by
    revert a b
    decide +kernel
  μ := weightOf dualWeightTable isDualEvenVertex
  μ_pos := weightOf_pos (by decide +kernel) _
  β := β
  β_pos := β_pos
  sum_μ a := sum_weightOf (fun b => dualAdjTable a b = true) dualWeightTable isDualEvenVertex
    dualWeightTable isDualEvenVertex (fun b => b) a (by revert a; decide +kernel)
    (by revert a; decide +kernel)

/-- The first graph is connected. -/
theorem isConnected_graph : graph.IsConnected :=
  AsaedaHaagerup.isConnected_of_rank graph (0 : Fin 14)
    (![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 7, 11, 12] : Fin 14 → Fin 14)
    (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 9, 10] : Fin 14 → ℕ) (by decide +kernel)

/-- The first graph has an initial vertex. -/
instance : Nonempty {v // graph.start v} :=
  ⟨⟨(0 : Fin 14), rfl⟩⟩

end ExtendedHaagerup

end SmallIndexSubfactors
