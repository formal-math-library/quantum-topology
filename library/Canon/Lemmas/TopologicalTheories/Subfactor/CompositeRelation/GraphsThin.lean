import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Closed
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Closed graphs with a weight strictly between `1` and `√2`, or below `1`

A closed graph of squared modulus `3 + √5` with a given positive eigenvector has it as its
weights. With the weights in `ℤ[φ] / 2` at even and in `d ℤ[φ] / 2` at odd depths the eigen
equations are checked in integers, and a weight other than `1` of square below `2` is impossible
in a standard lattice.

## Main definitions

* `FarTopology.Subfactor.thinCert`: the test of a closed graph against such a vector.

## Main results

* `FarTopology.Subfactor.thinCert_eq_false`: a standard lattice passes it for no vector.
-/

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration
open Real (goldenRatio)

/-- The weight that `q = (a, b)` stands for at depth `n`, at modulus `d`. -/
noncomputable def thinWeight (d : ℝ) (n : ℕ) (q : ℤ × ℤ) : ℝ :=
  (if n % 2 = 0 then 1 else d) * (q.1 + q.2 * goldenRatio) / 2

/-- A sufficient test that `a + b φ` is positive. -/
def thinPos (q : ℤ × ℤ) : Bool :=
  decide (0 < 1000 * q.1 + 1618 * q.2 ∧ 0 < 1000 * q.1 + 1619 * q.2)

/-- The test that the vector `y` on the labels of the closed graph `T` is a positive eigenvector,
`1` at the base, with a value other than `1` of square below `2`. -/
def thinCert (T : List (List (List ℕ))) (y : List (ℤ × ℤ)) : Bool :=
  let P := pieceLabels T
  endsEmpty T &&
    ((List.range P.length).all fun i =>
      let a := P.getD i (0, 0)
      let q := y.getD i 0
      let S := ((List.range P.length).map fun j =>
        (pieceEntry T a (P.getD j (0, 0)) : ℤ) • y.getD j 0).sum
      thinPos q && (a.1 != 0 || q == (2, 0)) &&
        S == if a.1 % 2 = 0 then q else (2 * q.1 + 2 * q.2, 2 * q.1 + 4 * q.2)) &&
    (List.range P.length).any fun i =>
      ((P.getD i (0, 0)).1 % 2, y.getD i 0) ∈
        [(0, ((0 : ℤ), (1 : ℤ))), (0, (1, 1)), (1, (1, 0)), (1, (-1, 1))]

/-- A pair that passes the test of positivity stands for a positive weight. -/
theorem thinWeight_pos {d : ℝ} (hd : 0 < d) (n : ℕ) {q : ℤ × ℤ} (hq : thinPos q = true) :
    0 < thinWeight d n q := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true hq
  have h1' : (0 : ℝ) < 1000 * q.1 + 1618 * q.2 := by exact_mod_cast h1
  have h2' : (0 : ℝ) < 1000 * q.1 + 1619 * q.2 := by exact_mod_cast h2
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hg1 : 1618 / 1000 < goldenRatio := by
    rw [goldenRatio]
    nlinarith [Real.sqrt_nonneg 5]
  have hg2 : goldenRatio < 1619 / 1000 := by
    rw [goldenRatio]
    nlinarith [Real.sqrt_nonneg 5]
  have key : 0 < (q.1 : ℝ) + q.2 * goldenRatio := by
    rcases le_total 0 (q.2 : ℝ) with h | h <;> nlinarith
  rw [thinWeight]
  split <;> positivity

/-- The value singled out by the test is not `1` and has square below `2`. -/
theorem thinWeight_of_mem {d : ℝ} (hd : d ^ 2 = 3 + √5) (hd0 : 0 < d) {n : ℕ} {q : ℤ × ℤ}
    (h : (n % 2, q) ∈ [(0, ((0 : ℤ), (1 : ℤ))), (0, (1, 1)), (1, (1, 0)), (1, (-1, 1))]) :
    thinWeight d n q ≠ 1 ∧ thinWeight d n q ^ 2 < 2 := by
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : 2 < √5 ∧ √5 < 9 / 4 :=
    ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩
  have hd2 : 223 / 100 < d ∧ d < 230 / 100 := ⟨by nlinarith, by nlinarith⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;>
    simp only [thinWeight, goldenRatio, hn, if_pos, one_ne_zero, if_false] <;> push_cast <;>
    refine ⟨fun e => ?_, ?_⟩ <;> nlinarith

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **No thin eigenvector.** The closed principal graph of a standard lattice of squared modulus
`3 + √5` passes the test for no vector. -/
theorem thinCert_eq_false (hst : L.IsStandard) (hd : L.modulus ^ 2 = 3 + √5)
    {T : List (List (List ℕ))} (lv : ℕ → List L.PrincipalVertex) (h0 : (lv 0).length = 1)
    (hlv : ∀ i, i ≤ T.length → IsLevelList L.wgraph i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow L.wgraph (lv i)))
    (y : List (ℤ × ℤ)) : thinCert T y = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  simp only [thinCert, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hT, hall⟩, i₀, hi₀, hthin⟩ := h
  have hG := L.isGraded_wgraph hst
  obtain ⟨f, hf, hadj⟩ := exists_equiv_pieceLabels hG lv h0 hlv hrows
    (depth_le_of_endsEmpty hG lv hlv hrows hT)
  let x : Fin (pieceLabels T).length → ℝ := fun i =>
    thinWeight L.modulus (pieceLabels T)[(i : ℕ)].1 (y.getD i 0)
  have hget : ∀ i : Fin (pieceLabels T).length,
      (pieceLabels T).getD i (0, 0) = (pieceLabels T)[(i : ℕ)] := fun i =>
    List.getD_eq_getElem _ _ i.isLt
  have hx : ∀ i, 0 < x i := fun i => thinWeight_pos L.modulus_pos _ (hall i i.isLt).1.1
  have hbase : x (f.symm L.wgraph.base) = 1 := by
    set i := f.symm L.wgraph.base with hi
    have hdep : ((pieceLabels T)[(i : ℕ)]).1 = 0 := by
      rw [← (hf i).2, hi, f.apply_symm_apply, hG.depth_base]
    have hq := (hall i i.isLt).1.2.resolve_left (not_not.2 (by rw [hget i]; exact hdep))
    simp only [x, hdep, hq, thinWeight]
    norm_num
  have heig : ∀ i, ∑ j, (nearAdj L.wgraph (f i) (f j) : ℝ) * x j = L.modulus * x i := by
    intro i
    have e := (hall i i.isLt).2
    simp only [hget i] at e
    have e' : ∀ g : ℤ × ℤ →+ ℝ, ∑ j : Fin (pieceLabels T).length,
        (pieceEntry T (pieceLabels T)[(i : ℕ)] (pieceLabels T)[(j : ℕ)] : ℝ) * g (y.getD j 0) =
          g (if (pieceLabels T)[(i : ℕ)].1 % 2 = 0 then y.getD i 0
            else (2 * (y.getD i 0).1 + 2 * (y.getD i 0).2,
              2 * (y.getD i 0).1 + 4 * (y.getD i 0).2)) := by
      intro g
      rw [← e, map_list_sum, List.map_map]
      change _ = ∑ j ∈ Finset.range _, _
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.comp_apply, hget j, map_zsmul, zsmul_eq_mul, Int.cast_natCast]
    let g : ℤ × ℤ →+ ℝ :=
      { toFun := fun q => (q.1 + q.2 * goldenRatio) / 2
        map_zero' := by simp
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring }
    have hg : ∀ q : ℤ × ℤ, g q = (q.1 + q.2 * goldenRatio) / 2 := fun _ => rfl
    set a := (pieceLabels T)[(i : ℕ)] with ha
    have hterm : ∀ j, (nearAdj L.wgraph (f i) (f j) : ℝ) * x j =
        (if a.1 % 2 = 0 then L.modulus else 1) * ((pieceEntry T a
          (pieceLabels T)[(j : ℕ)] : ℝ) * g (y.getD j 0)) := fun j => by
      rw [hadj, ← ha]
      simp only [x, thinWeight, hg]
      by_cases hb : pieceEntry T a (pieceLabels T)[(j : ℕ)] = 0
      · simp [hb]
      have hne : a.1 % 2 ≠ ((pieceLabels T)[(j : ℕ)]).1 % 2 := by
        simp only [pieceEntry] at hb
        split at hb
        · omega
        split at hb
        · omega
        exact absurd rfl hb
      split <;> split <;> first | omega | ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, e' g]
    simp only [x, thinWeight, hg, ← ha]
    by_cases hev : a.1 % 2 = 0
    · rw [if_pos hev, if_pos hev, if_pos hev]
      ring
    · rw [if_neg hev, if_neg hev, if_neg hev]
      push_cast
      have hgr : goldenRatio * goldenRatio = goldenRatio + 1 := by
        rw [← sq, Real.goldenRatio_sq]
      have hd' : L.modulus * L.modulus = 2 + 2 * goldenRatio := by
        rw [← sq, hd, goldenRatio]
        ring
      linear_combination (-(((y.getD i 0).1 : ℝ) + (y.getD i 0).2 * goldenRatio) / 2) * hd'
        + (-((y.getD i 0).2 : ℝ)) * hgr
  obtain ⟨-, hwt⟩ := eq_and_wt_eq_of_eigen hG f hx hbase heig
  obtain ⟨h1, h2⟩ := thinWeight_of_mem hd L.modulus_pos hthin
  rw [List.getD_eq_getElem _ _ hi₀] at h1 h2
  have e : L.wgraph.wt (f ⟨i₀, hi₀⟩) =
      thinWeight L.modulus (pieceLabels T)[i₀].1 (y.getD i₀ 0) := hwt _
  rw [← e] at h1 h2
  exact h1 (wt_eq_one_of_sq_lt_two hst _ h2)

end FarTopology.Subfactor
