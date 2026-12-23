import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Graphs
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Residue

/-!
# Scaled data from integral tables

A table of vertical edges gives, with sparse rows of cells in `ℤ[l][s]`, scales in `ℤ[l]` and
gauge weights proportional to the Perron–Frobenius weights on each parity class, complex scaled
data as soon as the sparse tests succeed.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.TableChecks`: the tests on the tables.
* `SmallIndexSubfactors.ExtendedHaagerup.Gauge`: gauge weights for a string graph.
* `SmallIndexSubfactors.ExtendedHaagerup.tableData`: the scaled data.
* `SmallIndexSubfactors.ExtendedHaagerup.upperGauge`, `lowerGauge`: the gauge weights of the two
  extended Haagerup graphs.
-/

open Subfactor
open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The element of `ℤ[l]` with the given coefficients. -/
def toIndexInt (x : ℤ × ℤ × ℤ) : IndexInt :=
  ⟨x.1, x.2.1, x.2.2⟩

/-- Its value. -/
theorem value_toIndexInt (x : ℤ × ℤ × ℤ) : (toIndexInt x).value = polyValue x :=
  rfl

/-- The coefficients of an element of `ℤ[l]`. -/
def toTriple (x : IndexInt) : ℤ × ℤ × ℤ :=
  (x.c₀, x.c₁, x.c₂)

/-- Gauge weights of a string graph in `ℤ[l]`: on each parity class a multiple of the
Perron–Frobenius weight. -/
structure Gauge (K : StringGraph) where
  /-- The number of a vertex. -/
  num : K.V → ℕ
  /-- Different vertices have different numbers. -/
  num_inj : Function.Injective num
  /-- The neighbours by number. -/
  nb : ℕ → List ℕ
  /-- The list gives the adjacency. -/
  mem_nb : ∀ a b, num b ∈ nb (num a) ↔ K.adj a b
  /-- The weight of a number. -/
  wt : ℕ → IndexInt
  /-- The weights are positive. -/
  wt_pos : ∀ a, (wt (num a)).IsPos
  /-- The factor at the initial vertices. -/
  cStart : ℝ
  /-- The factor at the other vertices. -/
  cOther : ℝ
  /-- The weights are these multiples of `μ`. -/
  value_wt : ∀ a, (K.start a → (wt (num a)).value = cStart * K.μ a) ∧
    (¬ K.start a → (wt (num a)).value = cOther * K.μ a)

/-- The tests on the tables of `n` vertical edges between graphs with gauges `G` and `H`. -/
structure TableChecks {K L : StringGraph} (G : Gauge K) (H : Gauge L) (n : ℕ)
    (s : Fin n → K.V) (t : Fin n → L.V) (ends : ℕ → ℕ × ℕ) (S : ℕ → List (ℕ × CellInt))
    (Δ : ℕ → IndexInt) (k : IndexInt) : Prop where
  /-- The two ends of an edge are in the same class. -/
  start_iff : ∀ e, K.start (s e) ↔ L.start (t e)
  /-- The numbers of the ends. -/
  ends_eq : ∀ e, ends e.1 = (G.num (s e), H.num (t e))
  /-- The numbers of the lower vertices are below `14`. -/
  num_lt : ∀ b, H.num b < 14
  /-- The numbers of the upper vertices are below `14`. -/
  num_lt' : ∀ a, G.num a < 14
  /-- The scales are positive. -/
  Δ_pos : ∀ e : Fin n, (Δ e.1).IsPos
  /-- The constant is positive. -/
  k_pos : k.IsPos
  /-- The cells are Hermitian and supported. -/
  cells : SparseRow.cellCheck cellConj n G.nb H.nb ends S = true
  /-- Unitarity, rows. -/
  left : residueUnitaryCheck n 14 (fun e => (ends e).1) (fun e => (ends e).2) H.nb S Δ G.wt H.wt
    (ofIndexInt (⟨-1, 0, 0⟩ * (k * k))) = true
  /-- Unitarity, columns. -/
  right : residueUnitaryCheck n 14 (fun e => (ends e).2) (fun e => (ends e).1) G.nb S Δ H.wt G.wt
    (ofIndexInt (⟨-1, 0, 0⟩ * (k * k))) = true

/-- The square of a constant and its negative add up to zero. -/
theorem ofIndexInt_mul_self_add_neg (k : IndexInt) :
    ofIndexInt k * ofIndexInt k + ofIndexInt (⟨-1, 0, 0⟩ * (k * k)) = 0 := by
  obtain ⟨a, b, c⟩ := k
  have h0 : (0 : IndexInt) = ⟨0, 0, 0⟩ := rfl
  have h0' : (0 : CellInt) = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ := rfl
  have hadd : ∀ x y : IndexInt, x + y = ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩ := fun _ _ => rfl
  have hadd' : ∀ x y : CellInt, x + y = ⟨x.re + y.re, x.im + y.im⟩ := fun _ _ => rfl
  have hmul : ∀ x y : IndexInt, x * y =
      ⟨x.c₀ * y.c₀ + 5 * (x.c₁ * y.c₂ + x.c₂ * y.c₁) + 40 * (x.c₂ * y.c₂),
        x.c₀ * y.c₁ + x.c₁ * y.c₀ - 17 * (x.c₁ * y.c₂ + x.c₂ * y.c₁) - 131 * (x.c₂ * y.c₂),
        x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀ + 8 * (x.c₁ * y.c₂ + x.c₂ * y.c₁) +
          47 * (x.c₂ * y.c₂)⟩ := fun _ _ => rfl
  have hmul' : ∀ x y : CellInt, x * y =
      ⟨x.re * y.re + ⟨2, -1, 0⟩ * (x.im * y.im), x.re * y.im + x.im * y.re⟩ := fun _ _ => rfl
  simp only [ofIndexInt, h0, h0', hadd', hmul', hadd, hmul, CellInt.mk.injEq, IndexInt.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

/-- **The scaled data of tables that pass the tests**, with the two sums of weights. -/
@[reducible] noncomputable def tableData {K L : StringGraph} (G : Gauge K) (H : Gauge L) {n : ℕ}
    {s : Fin n → K.V} {t : Fin n → L.V} {ends : ℕ → ℕ × ℕ} {S : ℕ → List (ℕ × CellInt)}
    {Δ : ℕ → IndexInt} {k : IndexInt} (h : TableChecks G H n s t ends S Δ k)
    (hc : G.cStart * H.cOther = G.cOther * H.cStart) (hβ : K.β = L.β) (dim : ℝ)
    (hdim : 0 < dim) (ht : ∀ a, ∑ e, (if s e = a then L.μ (t e) else 0) = dim * K.μ a)
    (hs : ∀ b, ∑ e, (if t e = b then K.μ (s e) else 0) = dim * L.μ b) :
    ComplexScaledData (RingHom.id ℂ) K L where
  E := Fin n
  s := s
  t := t
  start_iff := h.start_iff
  S e e' := SparseRow.entry cellValue (S e.1) e'.1
  Δ e := cellValue (ofIndexInt (Δ e.1))
  νK a := cellValue (ofIndexInt (G.wt (G.num a)))
  νL b := cellValue (ofIndexInt (H.wt (H.num b)))
  k := cellValue (ofIndexInt k)
  Δ_pos e := cellValue_pos (h.Δ_pos e)
  νK_pos a := cellValue_pos (G.wt_pos a)
  νL_pos b := cellValue_pos (H.wt_pos b)
  k_pos := cellValue_pos h.k_pos
  herm e e' := SparseRow.entry_conj_of_cellCheck conj_cellValue h.cells e.2 e'.2
  supp e e' hee := SparseRow.entry_eq_zero_of_cellCheck h.cells e.2 fun hh => hee <| by
    rw [h.ends_eq, h.ends_eq] at hh
    exact ⟨(G.mem_nb _ _).1 hh.1, (H.mem_nb _ _).1 hh.2⟩
  hν e e' hK hL := by
    have hse := h.start_iff e
    have hsK := K.start_iff_not hK
    have hsL := L.start_iff_not hL
    simp only [RingHom.id_apply, cellValue_ofIndexInt, Complex.ofReal_re]
    by_cases hst : K.start (s e)
    · rw [(G.value_wt _).1 hst, (G.value_wt _).2 (hsK.1 hst), (H.value_wt _).1 (hse.1 hst),
        (H.value_wt _).2 (hsL.1 (hse.1 hst))]
      linear_combination (K.μ (s e) * K.μ (s e') * L.μ (t e) * L.μ (t e')) * hc
    · have h1 : K.start (s e') := not_not.1 fun hn => hst (hsK.2 hn)
      have h2 : L.start (t e') := not_not.1 fun hn => hst (hse.2 (hsL.2 hn))
      rw [(G.value_wt _).2 hst, (G.value_wt _).1 h1, (H.value_wt _).2 fun hh => hst (hse.2 hh),
        (H.value_wt _).1 h2]
      linear_combination -(K.μ (s e) * K.μ (s e') * L.μ (t e) * L.μ (t e')) * hc
  left e₁ e₂ d he h₁ _ := by
    have key := unitary_of_residueCheck
      (key := fun e : Fin n => e.1) Fin.val_injective
      (fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.2⟩)
      (ofIndexInt_mul_self_add_neg k)
      (fun i hi p hp => ((SparseRow.of_cellCheck h.cells hi).2 p hp).1) h.left e₁ e₂
      (d := H.num d) (h.num_lt d) (by simp only [h.ends_eq, he])
      (by simp only [h.ends_eq]; exact (H.mem_nb _ _).2 h₁)
    simp only [edgeWeight, h.ends_eq, H.num_inj.eq_iff, isValuation_cellValue.map_mul] at key
    exact key
  right e₁ e₂ a he h₁ _ := by
    have key := unitary_of_residueCheck
      (key := fun e : Fin n => e.1) Fin.val_injective
      (fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.2⟩)
      (ofIndexInt_mul_self_add_neg k)
      (fun i hi p hp => ((SparseRow.of_cellCheck h.cells hi).2 p hp).1) h.right e₁ e₂
      (d := G.num a) (h.num_lt' a) (by simp only [h.ends_eq, he])
      (by simp only [h.ends_eq]; exact (G.mem_nb _ _).2 (K.adj_symm h₁))
    simp only [edgeWeight, h.ends_eq, G.num_inj.eq_iff, isValuation_cellValue.map_mul] at key
    exact key
  dim := dim
  dim_pos := hdim
  sum_μ_t := ht
  sum_μ_s := hs
  β_eq := hβ

/-- The weights of the first graph, times `l` at the even vertices. -/
def gaugeTable (a : ℕ) : IndexInt :=
  toIndexInt (if isEvenVertex (Fin.ofNat 14 a) = true then mulIndex (weightTable (Fin.ofNat 14 a))
    else weightTable (Fin.ofNat 14 a))

/-- The neighbours of a vertex of the first graph. -/
def neighbours : ℕ → List ℕ
  | 0 => [1] | 1 => [0, 2] | 2 => [1, 3] | 3 => [2, 4] | 4 => [3, 5] | 5 => [4, 6] | 6 => [5, 7]
  | 7 => [6, 8, 11] | 8 => [7, 9] | 9 => [8, 10] | 10 => [9] | 11 => [7, 12] | 12 => [11, 13]
  | 13 => [12] | _ => []

/-- The neighbours of a vertex of the second graph. -/
def dualNeighbours : ℕ → List ℕ
  | 0 => [1] | 1 => [0, 2] | 2 => [1, 3] | 3 => [2, 4] | 4 => [3, 5] | 5 => [4, 6] | 6 => [5, 7]
  | 7 => [6, 8, 9] | 8 => [7, 10, 11] | 9 => [7] | 10 => [8] | 11 => [8] | _ => []

/-- The gauge weights of the first graph. -/
noncomputable def upperGauge : Gauge graph where
  num a := a.1
  num_inj := Fin.val_injective
  nb := neighbours
  mem_nb := by decide +kernel
  wt := gaugeTable
  wt_pos := by decide +kernel
  cStart := indexValue
  cOther := β
  value_wt a := by
    change (_ → _ = _ * weightOf weightTable isEvenVertex a) ∧
      (_ → _ = _ * weightOf weightTable isEvenVertex a)
    rw [gaugeTable, value_toIndexInt, weightOf, Fin.ofNat_val_eq_self]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [if_pos h, if_pos h, polyValue_mulIndex]
    · rw [if_neg h, if_neg h, mul_div_cancel₀ _ β_pos.ne']

/-- The gauge weights of the second graph. -/
noncomputable def lowerGauge : Gauge dualGraph where
  num a := a.1
  num_inj := Fin.val_injective
  nb := dualNeighbours
  mem_nb := by decide +kernel
  wt a := toIndexInt (dualWeightTable (Fin.ofNat 12 a))
  wt_pos := by decide +kernel
  cStart := β
  cOther := 1
  value_wt a := by
    change (_ → _ = _ * weightOf dualWeightTable isDualEvenVertex a) ∧
      (_ → _ = _ * weightOf dualWeightTable isDualEvenVertex a)
    rw [value_toIndexInt, weightOf, Fin.ofNat_val_eq_self, one_mul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [if_neg (by simpa using h), mul_div_cancel₀ _ β_pos.ne']
    · rw [if_pos (by simpa using h)]

/-- Sums of the weights of the first graph over vertices of one parity: if the tabulated entries
add up to `U` times that of `a`, the weights add up to the value of `U` times that of `a`. -/
theorem sum_weightOf_eq_mul {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → Fin 14) (U : IndexInt) (a : Fin 14)
    (hb : ∀ i, p i → isEvenVertex (f i) = isEvenVertex a)
    (h : ∑ i, (if p i then weightTable (f i) else 0) =
      toTriple (U * toIndexInt (weightTable a))) :
    ∑ i, (if p i then weightOf weightTable isEvenVertex (f i) else 0) =
      U.value * weightOf weightTable isEvenVertex a := by
  have e1 : ∀ i, (if p i then weightOf weightTable isEvenVertex (f i) else 0) =
      (if isEvenVertex a = true then 1 else β⁻¹) *
        polyValue (if p i then weightTable (f i) else 0) := fun i => by
    by_cases hi : p i
    · rw [if_pos hi, if_pos hi, weightOf, hb i hi]
      split_ifs <;> ring
    · rw [if_neg hi, if_neg hi, map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← map_sum, h,
    show polyValue (toTriple (U * toIndexInt (weightTable a))) =
      (U * toIndexInt (weightTable a)).value from rfl, IndexInt.value_mul, value_toIndexInt,
    weightOf]
  split_ifs <;> ring

end ExtendedHaagerup

end SmallIndexSubfactors
