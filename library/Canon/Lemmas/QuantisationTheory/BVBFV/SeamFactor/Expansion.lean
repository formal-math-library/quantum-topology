/-
The expansion of the sums with marked variables at one variable.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.LeafPairs
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The expansion at one variable

A sum over graphs with marked variables vanishes unless the degrees of all its variables add up
to zero.  A variable standing anywhere in it is single, or forms a component with one of the
others, whose value is a number times `ħ ^ (-1)`; so each coefficient expands in coefficients of
sums with shorter lists.

## Main definitions

* `QuantisationTheory.BVBFV.signParity`: the sign of an integer parity, a complex number.
* `QuantisationTheory.BVBFV.leafValue`: the number of a component of two variables.

## Main results

* `QuantisationTheory.BVBFV.markedSum_eq_zero_of_listDegree_ne`
* `QuantisationTheory.BVBFV.coeff_markedSum_expand`
* `QuantisationTheory.BVBFV.coeff_markedSum_ofFn_expand`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Parity

/-- The sign of the parity of an integer, as a complex number. -/
def signParity (a : ℤ) : ℂ :=
  ((a.negOnePow : ℤˣ) : ℤ)

/-- Signs multiply. -/
theorem signParity_add (a b : ℤ) : signParity (a + b) = signParity a * signParity b := by
  simp [signParity, Int.negOnePow_add]

/-- A sign sees the parity alone. -/
theorem signParity_congr {a b : ℤ} (h : (a : ZMod 2) = b) : signParity a = signParity b := by
  rw [signParity, signParity, negOnePow_congr_cast h]

/-- The sign of zero. -/
@[simp]
theorem signParity_zero : signParity 0 = 1 := by
  simp [signParity]

/-- A sign squares to one. -/
theorem signParity_mul_self (a : ℤ) : signParity a * signParity a = 1 := by
  rw [signParity, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The sign of a natural number is a power of minus one. -/
theorem signParity_natCast (m : ℕ) : signParity m = (-1) ^ m := by
  rw [signParity, Int.coe_negOnePow_natCast]
  simp

/-- The coefficients of a Koszul multiple. -/
theorem coeff_koszulSign_mul_stateRing (a b : ℤ) (F : StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (koszulSign StateRing a b * F)).coeff e =
      signParity (a * b) * (PowerSeries.coeff K F).coeff e := by
  rw [FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul, coeff_smul_stateRing]
  simp [signParity]

/-- The coefficients of a multiple by a power of `ħ`. -/
theorem coeff_constantCoefficient_mul_stateRing (z : ℂ) (d : ℤ) (F : StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (constantCoefficient z d * F)).coeff e =
      z * (PowerSeries.coeff K F).coeff (e - d) := by
  rw [coeff_constantCoefficient_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - d) fun a _ =>
      ⟨fun h => by omega, fun h => by omega⟩]

end Parity

section Lists

/-- A sum over the positions of two lists in a row. -/
theorem sum_positions_append {α A : Type*} [AddCommMonoid A] (l a : List α)
    (F : List α → α → List α → A) :
    ∑ j : Fin (l ++ a).length, F ((l ++ a).take j) ((l ++ a).get j) ((l ++ a).eraseIdx j) =
      (∑ j : Fin l.length, F (l.take j) (l.get j) (l.eraseIdx j ++ a)) +
        ∑ j : Fin a.length, F (l ++ a.take j) (a.get j) (l ++ a.eraseIdx j) := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    show ∑ j : Fin ((l ++ a).length + 1), _ = (∑ j : Fin (l.length + 1), _) + _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc]
    refine congrArg₂ (· + ·) (by simp) ?_
    simpa using ih fun p z e => F (x :: p) z (x :: e)

/-- The list of a family without one entry. -/
theorem eraseIdx_ofFn {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (r : Fin (k + 1)) :
    (List.ofFn f).eraseIdx r = List.ofFn (f ∘ r.succAbove) := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Fin.ext (by omega)
    simp
  | succ k ih =>
    induction r using Fin.cases with
    | zero => simp [List.ofFn_succ, comp_def]
    | succ r =>
      rw [List.ofFn_succ, Fin.val_succ, List.eraseIdx_cons_succ, ih (fun i => f i.succ) r,
        List.ofFn_succ (f := f ∘ r.succ.succAbove)]
      simp [comp_def]

end Lists

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {G : GaugeData n M N} {V : Interaction n M ι}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The degree of a prefix of a family. -/
theorem listDegree_take_ofFn {k : ℕ} (f : Fin k → (G.variables ι).Point) (r : Fin k) :
    (G.variables ι).listDegree ((List.ofFn f).take r) =
      ∑ j, if j < r then (G.variables ι).degree (f j).1 else 0 := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    induction r using Fin.cases with
    | zero => simp [GradedSpace.listDegree]
    | succ r =>
      rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, Fin.sum_univ_succ]
      simp [GradedSpace.listDegree, Fin.succ_lt_succ_iff,
        ← ih (fun i => f i.succ) r]

/-- A graph contributes only if the degrees of the variables add up to zero. -/
theorem graphWeight_eq_zero_of_listDegree_ne (hdeg : ∀ r, G.deg r ≤ n + 1) {K : ℕ}
    {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (hl : (G.variables ι).listDegree l ≠ 0) : graphWeight V G oM oN τ l P = 0 := by
  have hzero : graphIntegrand V G τ l P = fun _ _ _ => (0 : ℂ) * 0 :=
    funext fun x => funext fun y => funext fun w => by
      rw [graphIntegrand_eq_graphSign P hP, wedgeValue_of_degreeSum_ne, Complex.ofReal_zero,
        mul_zero, mul_zero]
      intro hsum
      have h := sum_graphSlots_degree hP hdeg
      have hs : ∀ L : List (GraphSlot V G τ l),
          degreeSum (L.map (slotHom P x y)) = slotDegreeSum P L := fun L => by
        induction L with
        | nil => rfl
        | cons a L ih =>
          simp only [degreeSum, slotDegreeSum, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          rfl
      rw [hs] at hsum
      rw [hsum] at h
      exact hl (by omega)
  rw [graphWeight_eq, hzero, configurationIntegral_mul_left, zero_mul, mul_zero]
  simp [hbarMonomial]

/-- **A sum with marked variables has degree zero.** -/
theorem markedSum_eq_zero_of_listDegree_ne (hdeg : ∀ r, G.deg r ≤ n + 1)
    {ys l : List (G.variables ι).Point}
    (h : (G.variables ι).listDegree ys + (G.variables ι).listDegree l ≠ 0) :
    markedSum oM oN V ys l = 0 := by
  classical
  ext1 K
  rw [markedSum, seamMarked, markedState, PowerSeries.coeff_mk, map_zero]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP =>
    graphWeight_eq_zero_of_listDegree_ne hdeg (Finset.mem_filter.1 hP).2.1 ?_)
  simpa [GradedSpace.listDegree, Function.comp_def] using h

variable (oN) in
/-- The number of the component of two variables. -/
def leafValue (x z : (G.variables ι).Point) : ℂ :=
  (PowerSeries.coeff 0 (leafPairing oN x z)).coeff (-1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The value of a component is its number times `ħ ^ (-1)`. -/
theorem leafPairing_eq_constantCoefficient (x z : (G.variables ι).Point) :
    leafPairing oN x z = constantCoefficient (leafValue oN x z) (-1) := by
  have hf : ∀ x z : (G.variables ι).Point, ∃ c, frontPairing oN x z = constantCoefficient c (-1) := by
    intro x z
    unfold frontPairing
    split
    · split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨0, by simp [constantCoefficient, hbarMonomial]⟩
    · exact ⟨0, by simp [constantCoefficient, hbarMonomial]⟩
  obtain ⟨a, ha⟩ := hf x z
  obtain ⟨b, hb⟩ := hf z x
  obtain ⟨c, hc⟩ : ∃ c, leafPairing oN x z = constantCoefficient c (-1) := by
    refine ⟨a + ((((G.variables ι).degree x.1 * (G.variables ι).degree z.1).negOnePow : ℤˣ) : ℤ) * b,
      ?_⟩
    rw [leafPairing, ha, hb, FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul]
    rcases Int.units_eq_one_or
        ((G.variables ι).degree x.1 * (G.variables ι).degree z.1).negOnePow with h | h <;>
      simp [h, constantCoefficient, hbarMonomial, sub_mul, map_sub, ← sub_eq_add_neg, add_mul]
  rw [hc]
  congr 1
  rw [leafValue, hc, constantCoefficient, PowerSeries.coeff_zero_C, coeff_hbarMonomial, if_pos rfl]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The two parameters of a nonzero number have even total degree. -/
theorem signParity_mul_leafValue (hdeg : ∀ r, G.deg r ≤ n + 1) (b : ℤ)
    (x z : (G.variables ι).Point) :
    signParity (b * ((G.variables ι).degree x.1 + (G.variables ι).degree z.1)) * leafValue oN x z =
      leafValue oN x z := by
  conv_rhs => rw [leafValue, ← leafPairing_parity oN hdeg b x z]
  rw [coeff_koszulSign_mul_stateRing]
  rfl

variable (hn : n ≠ 0) (hdeg : ∀ r, G.deg r ≤ n + 1) (hconv : FeynmanStateConverges V G oM oN)
include hn hdeg hconv

/-- **Expansion at a variable inside the list.** -/
theorem coeff_markedSum_expand (ys l a : List (G.variables ι).Point) (x : (G.variables ι).Point)
    (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (markedSum oM oN V ys (l ++ x :: a))).coeff e =
      signParity ((G.variables ι).listDegree l * (G.variables ι).degree x.1) *
        ((PowerSeries.coeff K (markedSum oM oN V (ys ++ [x]) (l ++ a))).coeff e +
          (∑ j : Fin l.length,
            signParity ((G.variables ι).listDegree (l.take j) *
                (G.variables ι).degree (l.get j).1) *
              (leafValue oN x (l.get j) *
                (PowerSeries.coeff K (markedSum oM oN V ys (l.eraseIdx j ++ a))).coeff (e + 1))) +
          ∑ j : Fin a.length,
            signParity (((G.variables ι).listDegree l + (G.variables ι).listDegree (a.take j)) *
                (G.variables ι).degree (a.get j).1) *
              (leafValue oN x (a.get j) *
                (PowerSeries.coeff K (markedSum oM oN V ys (l ++ a.eraseIdx j))).coeff (e + 1))) := by
  have hmove : markedSum oM oN V ys (l ++ x :: a) =
      koszulSign StateRing ((G.variables ι).listDegree l) ((G.variables ι).degree x.1) *
        markedSum oM oN V ys (x :: (l ++ a)) := by
    have h := seamMarked_move_front (V := V) (oM := oM) (oN := oN) hdeg (ys.map (·, PairMark.single))
      (l.map (·, PairMark.free)) (a.map (·, PairMark.free)) (x, PairMark.free)
    simp only [markedSum, List.map_append, List.map_cons, ← List.append_assoc]
    rw [h, List.map_map, show Prod.fst ∘ (fun y : (G.variables ι).Point => (y, PairMark.free)) = id
      from rfl, List.map_id]
  rw [hmove, coeff_koszulSign_mul_stateRing, markedSum_cons hn hdeg hconv,
    sum_positions_append l a fun p z r => koszulSign StateRing ((G.variables ι).listDegree p)
      ((G.variables ι).degree z.1) * (leafPairing oN x z * markedSum oM oN V ys r)]
  simp only [map_add, map_sum, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_koszulSign_mul_stateRing,
    leafPairing_eq_constantCoefficient, coeff_constantCoefficient_mul_stateRing, sub_neg_eq_add,
    ← add_assoc]
  simp [GradedSpace.listDegree, List.sum_append]

/-- **Expansion at a variable behind a family**: without the components with the family's
variables, with them, and with the variables behind. -/
theorem coeff_markedSum_ofFn_expand {k : ℕ} (ys a : List (G.variables ι).Point)
    (f : Fin (k + 1) → (G.variables ι).Point) (x : (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (markedSum oM oN V ys (List.ofFn f ++ x :: a))).coeff e =
      signParity ((G.variables ι).listDegree (List.ofFn f) * (G.variables ι).degree x.1) *
        ((PowerSeries.coeff K (markedSum oM oN V (ys ++ [x]) (List.ofFn f ++ a))).coeff e +
          (∑ r : Fin (k + 1),
            signParity ((∑ j, if j < r then (G.variables ι).degree (f j).1 else 0) *
                (G.variables ι).degree (f r).1) *
              (leafValue oN x (f r) * (PowerSeries.coeff K
                (markedSum oM oN V ys (List.ofFn (f ∘ r.succAbove) ++ a))).coeff (e + 1))) +
          ∑ j : Fin a.length,
            signParity (((G.variables ι).listDegree (List.ofFn f) +
                  (G.variables ι).listDegree (a.take j)) * (G.variables ι).degree (a.get j).1) *
              (leafValue oN x (a.get j) * (PowerSeries.coeff K
                (markedSum oM oN V ys (List.ofFn f ++ a.eraseIdx j))).coeff (e + 1))) := by
  rw [coeff_markedSum_expand hn hdeg hconv]
  congr 3
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
  simp only [finCongr_apply, List.get_eq_getElem, List.getElem_ofFn]
  rw [← listDegree_take_ofFn f, ← eraseIdx_ofFn]
  rfl

end QuantisationTheory.BVBFV

end
