/-
Existence of the Hopf structure maps of `U_h(sl₂)`.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic.HopfStructure
import Canon.Lemmas.QuantumSl2.CartanSeries
import Canon.Lemmas.QuantumSl2.TensorPowerLift
import Canon.Lemmas.Hadic.ModuleAction

/-!
# The Hopf structure maps of `U_h(sl₂)` exist

We build the iterated coproducts, the antipode and the bimodule action of `U_h(sl₂)` by the
universal property of the completed tensor powers: the required values of the generators satisfy
the defining relations. For the iterated coproduct the relation `[E, F] = (K - K⁻¹)/(v - v⁻¹)`
comes down to the addition rule of the difference quotient of the exponential.

## Main statements

* `QuantumSl2.HopfStructure.nonempty`: the type `QuantumSl2.HopfStructure` is inhabited.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2

namespace StructureMaps

open CartanSeries

variable {n : ℕ}

/-! ### The relations in a complete algebra -/

section Relations

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- The scalar in front of the difference quotient in `cartanQuotient`. -/
def cartanScale : ℚ⟦X⟧ := (mk fun k => coeff (k + 1) vDiff)⁻¹

/-- The value of `exp (s h H_i)`. -/
theorem evalSeries_wordExpH (b : Fin n × Generator → B) (i : Fin n) (s : ℚ) :
    TensorPower.evalSeries b (wordExpH i s) = expElt s (b (i, .H)) := by
  rw [wordExpH, TensorPower.evalSeries, Hadic.seriesEval_mk, expElt]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [Algebra.smul_def, map_mul, map_pow, TensorPower.wordHom_algebraMap,
    TensorPower.wordHom_ι, ← Algebra.smul_def]

/-- The value of the Cartan quotient. -/
theorem evalSeries_cartanQuotient (b : Fin n × Generator → B) (i : Fin n) :
    TensorPower.evalSeries b (cartanQuotient i) = cartanScale • sinhQuot (b (i, .H)) := by
  rw [cartanQuotient, Algebra.smul_def, map_mul, TensorPower.evalSeries_algebraMap,
    ← Algebra.smul_def]
  congr 1
  rw [TensorPower.evalSeries, Hadic.seriesEval_mk, sinhQuot]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [map_sub, wordExpH, wordExpH, coeff_mk, coeff_mk, ← sub_smul, ← sub_div, Algebra.smul_def,
    map_mul, map_pow, TensorPower.wordHom_algebraMap, TensorPower.wordHom_ι, ← Algebra.smul_def]

/-- Values on the generators that satisfy the three relations in each factor and commute between
different factors annihilate every defining relation. -/
theorem evalSeries_relations_eq_zero (b : Fin n × Generator → B)
    (hE : ∀ i, b (i, .H) * b (i, .E) = b (i, .E) * b (i, .H) + 2 * b (i, .E))
    (hF : ∀ i, b (i, .H) * b (i, .F) = b (i, .F) * b (i, .H) - 2 * b (i, .F))
    (hEF : ∀ i, b (i, .E) * b (i, .F) =
      b (i, .F) * b (i, .E) + cartanScale • sinhQuot (b (i, .H)))
    (hcomm : ∀ i j, i ≠ j → ∀ g g', Commute (b (i, g)) (b (j, g'))) :
    ∀ r ∈ relations n, TensorPower.evalSeries b r = 0 := by
  rintro r (⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩)
  · simp only [map_sub, map_mul, map_ofNat, TensorPower.evalSeries_wordGen, hE]
    abel
  · simp only [map_add, map_sub, map_mul, map_ofNat, TensorPower.evalSeries_wordGen, hF]
    abel
  · simp only [map_sub, map_mul, TensorPower.evalSeries_wordGen, evalSeries_cartanQuotient, hEF]
    abel
  · simp only [map_sub, map_mul, TensorPower.evalSeries_wordGen, (hcomm i j hij g g').eq, sub_self]

end Relations

/-! ### The relations in the tensor power -/

section TensorPower

/-- An element of the tensor power is the evaluation at the generators of a series mapping to
it. -/
theorem mk_eq_evalSeries (p : (Words n)⟦X⟧) :
    TensorPower.mk n p = TensorPower.evalSeries (fun x => gen x.1 x.2) p :=
  TensorPower.algHom_mk (AlgHom.id ℚ⟦X⟧ (TensorPower n)) p

/-- `K_i = exp (h H_i / 2)`. -/
theorem K_eq_expElt (i : Fin n) : (K i : TensorPower n) = expElt (1 / 2) (gen i .H) :=
  (mk_eq_evalSeries _).trans (evalSeries_wordExpH _ i _)

/-- `K_i⁻¹ = exp (-h H_i / 2)`. -/
theorem Kinv_eq_expElt (i : Fin n) : (Kinv i : TensorPower n) = expElt (-1 / 2) (gen i .H) :=
  (mk_eq_evalSeries _).trans (evalSeries_wordExpH _ i _)

/-- The generators satisfy every defining relation. -/
theorem evalSeries_gen_eq_zero {r : (Words n)⟦X⟧} (hr : r ∈ relations n) :
    TensorPower.evalSeries (fun x : Fin n × Generator => (gen x.1 x.2 : TensorPower n)) r = 0 :=
  TensorPower.evalSeries_algHom_eq_zero (AlgHom.id ℚ⟦X⟧ (TensorPower n)) r hr

/-- `H_i E_i = E_i H_i + 2 E_i`. -/
theorem gen_H_mul_gen_E (i : Fin n) :
    (gen i .H * gen i .E : TensorPower n) = gen i .E * gen i .H + 2 * gen i .E := by
  have h := evalSeries_gen_eq_zero (n := n) (Or.inl ⟨i, Or.inl rfl⟩)
  simp only [map_sub, map_mul, map_ofNat, TensorPower.evalSeries_wordGen] at h
  rw [← sub_eq_zero, ← sub_sub]
  exact h

/-- `H_i F_i = F_i H_i - 2 F_i`. -/
theorem gen_H_mul_gen_F (i : Fin n) :
    (gen i .H * gen i .F : TensorPower n) = gen i .F * gen i .H - 2 * gen i .F := by
  have h := evalSeries_gen_eq_zero (n := n) (Or.inl ⟨i, Or.inr (Or.inl rfl)⟩)
  simp only [map_add, map_sub, map_mul, map_ofNat, TensorPower.evalSeries_wordGen] at h
  rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
  exact h

/-- `E_i F_i = F_i E_i + (K_i - K_i⁻¹)/(v - v⁻¹)`. -/
theorem gen_E_mul_gen_F (i : Fin n) :
    (gen i .E * gen i .F : TensorPower n) =
      gen i .F * gen i .E + cartanScale • sinhQuot (gen i .H) := by
  have h := evalSeries_gen_eq_zero (n := n) (Or.inl ⟨i, Or.inr (Or.inr rfl)⟩)
  simp only [map_sub, map_mul, TensorPower.evalSeries_wordGen, evalSeries_cartanQuotient] at h
  rw [← sub_eq_zero, ← sub_sub]
  exact h

/-- Generators of different factors commute. -/
theorem commute_gen {i j : Fin n} (hij : i ≠ j) (g g' : Generator) :
    Commute (gen i g : TensorPower n) (gen j g') := by
  have h := evalSeries_gen_eq_zero (n := n) (Or.inr ⟨i, j, g, g', hij, rfl⟩)
  simp only [map_sub, map_mul, TensorPower.evalSeries_wordGen] at h
  exact sub_eq_zero.1 h

/-- The Cartan generators commute with each other. -/
theorem commute_gen_H (i j : Fin n) : Commute (gen i .H : TensorPower n) (gen j .H) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · exact commute_gen hij _ _

end TensorPower

/-! ### The iterated coproduct -/

section Coproduct

/-- The sum of the `H_j` over the factors with `p j`. -/
def sumH (p : Fin n → Prop) [DecidablePred p] : TensorPower n :=
  ∑ j, if p j then gen j .H else 0

variable (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]

/-- Sums of `H`s commute with each other. -/
theorem commute_sumH : Commute (sumH p) (sumH q) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => by
    split_ifs <;>
      first
      | exact commute_gen_H i j
      | exact Commute.zero_left _
      | exact Commute.zero_right _

/-- A sum of `H`s that leaves out the factor `i` commutes with the generators of that factor. -/
theorem commute_sumH_gen {i : Fin n} (hi : ¬ p i) (g : Generator) :
    Commute (sumH p) (gen i g) :=
  Commute.sum_left _ _ _ fun j _ => by
    split_ifs with hj
    · exact commute_gen (fun h : j = i => hi (h ▸ hj)) _ _
    · exact Commute.zero_left _

/-- A sum of `H`s that contains the factor `i` raises the degree of `E_i` by two. -/
theorem semiconjBy_gen_E_sumH {i : Fin n} (hi : p i) :
    SemiconjBy (gen i .E) (sumH p + 2) (sumH p) := by
  have hs : sumH p = gen i .H + sumH fun j => p j ∧ j ≠ i := by
    have e : (gen i .H : TensorPower n) = ∑ j, if j = i then gen j .H else 0 := by simp
    rw [sumH, sumH, e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  have hc : Commute (sumH fun j => p j ∧ j ≠ i) (gen i .E) :=
    commute_sumH_gen _ (fun h => h.2 rfl) _
  rw [SemiconjBy, hs, mul_add, mul_add, add_mul, hc.eq, gen_H_mul_gen_E, two_mul, mul_two]
  abel

/-- A sum of `H`s that contains the factor `i` lowers the degree of `F_i` by two. -/
theorem semiconjBy_gen_F_sumH {i : Fin n} (hi : p i) :
    SemiconjBy (gen i .F) (sumH p) (sumH p + 2) := by
  have hs : sumH p = gen i .H + sumH fun j => p j ∧ j ≠ i := by
    have e : (gen i .H : TensorPower n) = ∑ j, if j = i then gen j .H else 0 := by simp
    rw [sumH, sumH, e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  have hc : Commute (sumH fun j => p j ∧ j ≠ i) (gen i .F) :=
    commute_sumH_gen _ (fun h => h.2 rfl) _
  rw [SemiconjBy, hs, mul_add, add_mul, add_mul, hc.eq, gen_H_mul_gen_F]
  abel

/-- A product of exponentials of pairwise commuting elements, taken in any order, is the
exponential of their sum. -/
theorem prod_ofFn_expElt {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] (s : ℚ) :
    ∀ {m : ℕ} (a : Fin m → B), (∀ i j, Commute (a i) (a j)) →
      (List.ofFn fun i => expElt s (a i)).prod = expElt s (∑ i, a i)
  | 0, a, _ => by simp [expElt_apply_zero]
  | m + 1, a, ha => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_expElt s (fun i => a i.succ)
      (fun i j => ha _ _), Fin.sum_univ_succ,
      expElt_add s (Commute.sum_right _ _ _ fun i _ => ha _ _)]

/-- A product of the `exp (s h H_j)` over the factors with `p j` is `exp (s h ∑ H_j)`. -/
theorem prod_ofFn_ite_expElt (s : ℚ) :
    (List.ofFn fun j : Fin n => if p j then expElt s (gen j .H : TensorPower n) else 1).prod =
      expElt s (sumH p) := by
  rw [sumH, ← prod_ofFn_expElt s _ fun i j => ?_]
  · refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    split_ifs
    · rfl
    · rw [expElt_apply_zero]
  · split_ifs <;>
      first
      | exact commute_gen_H i j
      | exact Commute.zero_left _
      | exact Commute.zero_right _

/-- The telescoping form of the addition rule of `sinhQuot`. -/
theorem sum_expElt_mul_sinhQuot_mul_expElt {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] :
    ∀ {m : ℕ} (a : Fin m → B), (∀ i j, Commute (a i) (a j)) →
      ∑ i, expElt (1 / 2) (∑ j, if j < i then a j else 0) * sinhQuot (a i) *
        expElt (-1 / 2) (∑ j, if i < j then a j else 0) = sinhQuot (∑ i, a i)
  | 0, a, _ => by simp [sinhQuot_zero]
  | m + 1, a, ha => by
    have hS : Commute (a 0) (∑ i : Fin m, a i.succ) := Commute.sum_right _ _ _ fun i _ => ha _ _
    have ih := sum_expElt_mul_sinhQuot_mul_expElt (fun i => a i.succ) fun i j => ha _ _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ a, sinhQuot_add hS]
    have h0 : (∑ j, if j < (0 : Fin (m + 1)) then a j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (Fin.not_lt_zero j)
    have h1 : (∑ j, if (0 : Fin (m + 1)) < j then a j else 0) = ∑ i : Fin m, a i.succ := by
      rw [Fin.sum_univ_succ]
      simp
    have h2 : ∀ i : Fin m, (∑ j, if j < i.succ then a j else 0) =
        a 0 + ∑ j : Fin m, if j < i then a j.succ else 0 := fun i => by
      rw [Fin.sum_univ_succ]
      simp
    have h3 : ∀ i : Fin m, (∑ j, if i.succ < j then a j else 0) =
        ∑ j : Fin m, if i < j then a j.succ else 0 := fun i => by
      rw [Fin.sum_univ_succ]
      simp
    have h4 : ∀ i : Fin m, Commute (a 0) (∑ j : Fin m, if j < i then a j.succ else 0) :=
      fun i => Commute.sum_right _ _ _ fun j _ => by
        split_ifs
        · exact ha _ _
        · exact Commute.zero_right _
    simp only [h0, h1, h2, h3, expElt_apply_zero, one_mul, fun i => expElt_add (1 / 2 : ℚ) (h4 i),
      mul_assoc, ← Finset.mul_sum]
    simp only [mul_assoc] at ih
    rw [ih, add_comm]

/-- The value of `E` under the iterated coproduct. -/
def comulE (n : ℕ) (i : Fin n) : TensorPower n :=
  (List.ofFn fun j : Fin n => if j < i then K j else 1).prod * gen i .E

/-- The value of `F` under the iterated coproduct. -/
def comulF (n : ℕ) (i : Fin n) : TensorPower n :=
  gen i .F * (List.ofFn fun j : Fin n => if i < j then Kinv j else 1).prod

/-- The `i`-th term of the coproduct of `E`, as an exponential times `E_i`. -/
theorem comulE_eq (i : Fin n) :
    comulE n i = expElt (1 / 2) (sumH (· < i)) * gen i .E := by
  rw [comulE, ← prod_ofFn_ite_expElt]
  simp only [K_eq_expElt]

/-- The `i`-th term of the coproduct of `F`, as `F_i` times an exponential. -/
theorem comulF_eq (i : Fin n) :
    comulF n i = gen i .F * expElt (-1 / 2) (sumH (i < ·)) := by
  rw [comulF, ← prod_ofFn_ite_expElt]
  simp only [Kinv_eq_expElt]

/-- The sum of all the `H_j` is the value of `sumH` at the full predicate. -/
theorem sum_gen_H : ∑ j, (gen j .H : TensorPower n) = sumH fun _ => True := by
  simp [sumH]

/-- The coproduct of `E` has weight two. -/
theorem sum_gen_H_mul_comulE (i : Fin n) :
    (∑ j, gen j .H) * comulE n i = comulE n i * (∑ j, gen j .H) + 2 * comulE n i := by
  have hA : Commute (sumH fun _ : Fin n => True) (expElt (1 / 2) (sumH (· < i))) :=
    commute_expElt (commute_sumH _ _) _
  have hE : SemiconjBy (gen i .E) (sumH (fun _ : Fin n => True) + 2) (sumH fun _ => True) :=
    semiconjBy_gen_E_sumH _ trivial
  rw [sum_gen_H, comulE_eq, ← mul_assoc, hA.eq, mul_assoc, ← hE.eq, mul_add, mul_add,
    ← mul_assoc, mul_two, two_mul, mul_add]

/-- The coproduct of `F` has weight minus two. -/
theorem sum_gen_H_mul_comulF (i : Fin n) :
    (∑ j, gen j .H) * comulF n i = comulF n i * (∑ j, gen j .H) - 2 * comulF n i := by
  have hB : Commute (sumH fun _ : Fin n => True) (expElt (-1 / 2) (sumH (i < ·))) :=
    commute_expElt (commute_sumH _ _) _
  have hF : gen i .F * sumH (fun _ : Fin n => True) =
      sumH (fun _ => True) * gen i .F + 2 * gen i .F := by
    rw [(semiconjBy_gen_F_sumH (fun _ : Fin n => True) trivial).eq, add_mul]
  rw [sum_gen_H, comulF_eq, mul_assoc (gen i .F) _ (sumH _), ← hB.eq, ← mul_assoc (gen i .F),
    hF, add_mul, ← mul_assoc, ← mul_assoc, add_sub_cancel_right]

/-- If moving `A` past `F` and `E` past `B` costs scalars with product `1`, then `A E` commutes
with `F B`. -/
theorem commute_mul_mul_of_scalars {M : Type*} [Monoid M] {A B E F c c' : M} (hEF : Commute E F)
    (hAB : Commute A B) (hFA : F * A = A * c * F) (hBE : E * (B * c') = B * E)
    (hc : ∀ x, Commute c x) (hcc : c * c' = 1) : Commute (A * E) (F * B) := by
  symm
  calc F * B * (A * E) = (F * A) * (B * E) := by
        rw [mul_assoc F B, ← mul_assoc B A, ← hAB.eq, mul_assoc A B, ← mul_assoc F]
    _ = A * c * F * (E * (B * c')) := by rw [hFA, hBE]
    _ = A * (F * (E * (B * (c * c')))) := by
        simp only [mul_assoc, (hc F).left_comm, (hc E).left_comm, (hc B).left_comm]
    _ = A * E * (F * B) := by
        rw [hcc, mul_one, mul_assoc A E, ← mul_assoc E F, hEF.eq, mul_assoc F E]

/-- Terms of the coproducts of `E` and `F` in different factors commute. -/
theorem commute_comulE_comulF {i j : Fin n} (hij : i ≠ j) :
    Commute (comulE n i) (comulF n j) := by
  rw [comulE_eq, comulF_eq]
  have hEF : Commute (gen i .E : TensorPower n) (gen j .F) := commute_gen hij _ _
  have hAB : Commute (expElt (1 / 2) (sumH fun k : Fin n => k < i))
      (expElt (-1 / 2) (sumH fun k : Fin n => j < k)) :=
    commute_expElt
      (commute_expElt (commute_sumH (fun k : Fin n => j < k) (fun k => k < i)) (1 / 2)).symm _
  rcases lt_or_gt_of_ne hij with h | h
  · have hAE : Commute (expElt (1 / 2) (sumH fun k : Fin n => k < i)) (gen i .E) :=
      (commute_expElt
        (commute_sumH_gen (fun k : Fin n => k < i) (lt_irrefl i) .E).symm (1 / 2)).symm
    have hFB : Commute (gen j .F) (expElt (-1 / 2) (sumH fun k : Fin n => j < k)) :=
      commute_expElt
        (commute_sumH_gen (fun k : Fin n => j < k) (lt_irrefl j) .F).symm (-1 / 2)
    have hAF : Commute (expElt (1 / 2) (sumH fun k : Fin n => k < i)) (gen j .F) :=
      (commute_expElt (commute_sumH_gen (fun k : Fin n => k < i)
        (fun hji => lt_asymm h hji) .F).symm (1 / 2)).symm
    have hEB : Commute (gen i .E) (expElt (-1 / 2) (sumH fun k : Fin n => j < k)) :=
      commute_expElt (commute_sumH_gen (fun k : Fin n => j < k)
        (fun hji => lt_asymm h hji) .E).symm (-1 / 2)
    exact (hAF.mul_right hAB).mul_left (hEF.mul_right hEB)
  · refine commute_mul_mul_of_scalars (c := expElt (1 / 2) (2 : TensorPower n))
      (c' := expElt (-1 / 2) (2 : TensorPower n)) hEF hAB ?_ ?_ ?_ ?_
    · rw [← expElt_add _ (Commute.ofNat_right _ 2)]
      exact (semiconjBy_expElt
        (semiconjBy_gen_F_sumH (fun k : Fin n => k < i) h) (1 / 2)).eq
    · rw [← expElt_add _ (Commute.ofNat_right _ 2)]
      exact (semiconjBy_expElt
        (semiconjBy_gen_E_sumH (fun k : Fin n => j < k) h) (-1 / 2)).eq
    · exact fun x => (commute_expElt (Commute.ofNat_right x 2) _).symm
    · rw [expElt_mul_expElt, show (1 / 2 : ℚ) + -1 / 2 = 0 by norm_num, expElt_zero]

/-- The terms of the coproducts of `E` and `F` in the same factor. -/
theorem comulE_mul_comulF_self (i : Fin n) :
    comulE n i * comulF n i = comulF n i * comulE n i + cartanScale •
      (expElt (1 / 2) (sumH (· < i)) * sinhQuot (gen i .H) * expElt (-1 / 2) (sumH (i < ·))) := by
  rw [comulE_eq, comulF_eq]
  have hAB : Commute (expElt (1 / 2) (sumH fun k : Fin n => k < i))
      (expElt (-1 / 2) (sumH fun k : Fin n => i < k)) :=
    commute_expElt
      (commute_expElt (commute_sumH (fun k : Fin n => i < k) (fun k => k < i)) (1 / 2)).symm _
  have hA : ∀ g, Commute (gen i g) (expElt (1 / 2) (sumH fun k : Fin n => k < i)) := fun g =>
    commute_expElt (commute_sumH_gen (fun k : Fin n => k < i) (lt_irrefl i) g).symm _
  have hB : ∀ g, Commute (gen i g) (expElt (-1 / 2) (sumH fun k : Fin n => i < k)) := fun g =>
    commute_expElt (commute_sumH_gen (fun k : Fin n => i < k) (lt_irrefl i) g).symm _
  set A := expElt (1 / 2) (sumH fun k : Fin n => k < i)
  set B := expElt (-1 / 2) (sumH fun k : Fin n => i < k)
  rw [← mul_assoc (A * gen i .E), mul_assoc A, gen_E_mul_gen_F, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc]
  congr 1
  rw [← mul_assoc A, ← (hA .F).eq, mul_assoc _ A (gen i .E), ← (hA .E).eq, mul_assoc (gen i .F),
    mul_assoc (gen i .F) B, mul_assoc (gen i .E) A, hAB.eq, ← mul_assoc (gen i .E) B, (hB .E).eq,
    mul_assoc B, (hA .E).eq]

/-- The value of a generator under the iterated coproduct. -/
def comulGen (n : ℕ) : Fin 1 × Generator → TensorPower n
  | (_, .H) => ∑ i, gen i .H
  | (_, .E) => ∑ i, comulE n i
  | (_, .F) => ∑ i, comulF n i

/-- The values of the iterated coproduct satisfy the relations. -/
theorem evalSeries_comulGen (n : ℕ) :
    ∀ r ∈ relations 1, TensorPower.evalSeries (comulGen n) r = 0 := by
  refine evalSeries_relations_eq_zero _ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  · simp only [comulGen, Finset.mul_sum (s := Finset.univ) (f := comulE n),
      Finset.sum_mul (s := Finset.univ) (f := comulE n), sum_gen_H_mul_comulE,
      Finset.sum_add_distrib]
  · simp only [comulGen, Finset.mul_sum (s := Finset.univ) (f := comulF n),
      Finset.sum_mul (s := Finset.univ) (f := comulF n), sum_gen_H_mul_comulF,
      Finset.sum_sub_distrib]
  · simp only [comulGen]
    rw [← sum_expElt_mul_sinhQuot_mul_expElt _ commute_gen_H, Finset.smul_sum, Finset.sum_mul_sum,
      Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => comulF n i * comulE n j),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => comulF n j * comulE n i) (Finset.mem_univ i),
      comulE_mul_comulF_self, add_right_comm]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      (commute_comulE_comulF (Finset.ne_of_mem_erase hj).symm).eq

end Coproduct

/-! ### The antipode -/

/-- The product of two negatives in `U_h`, in the form of the instances of the quotient. -/
theorem neg_mul_neg_uh (a b : Uh) : -a * -b = a * b := neg_mul_neg a b

/-- The value of a generator under the antipode. -/
def antipodeGen : Fin 1 × Generator → Uhᵐᵒᵖ
  | (_, .H) => .op (-gen 0 .H)
  | (_, .E) => .op (-(Kinv 0 * gen 0 .E))
  | (_, .F) => .op (-(gen 0 .F * K 0))

/-- The values of the antipode satisfy the relations. -/
theorem evalSeries_antipodeGen :
    ∀ r ∈ relations 1, TensorPower.evalSeries antipodeGen r = 0 := by
  have hK : ∀ g, Commute (gen (0 : Fin 1) g : Uh) (gen 0 .H) →
      Commute (gen (0 : Fin 1) g : Uh) (K 0) ∧ Commute (gen (0 : Fin 1) g : Uh) (Kinv 0) :=
    fun g hg => ⟨by rw [K_eq_expElt]; exact commute_expElt hg _,
      by rw [Kinv_eq_expElt]; exact commute_expElt hg _⟩
  obtain ⟨hHK, hHKi⟩ := hK .H (Commute.refl _)
  have hEF : Commute (gen 0 .E * gen 0 .F : Uh) (gen 0 .H) := by
    rw [Commute, SemiconjBy, ← mul_assoc (gen 0 .H), gen_H_mul_gen_E, add_mul, mul_assoc, mul_assoc (gen 0 .E) (gen 0 .H),
      gen_H_mul_gen_F, mul_sub, two_mul, two_mul, mul_add, add_mul]
    abel
  have hEFK : Commute (gen 0 .E * gen 0 .F : Uh) (K 0) := by
    rw [K_eq_expElt]
    exact commute_expElt hEF _
  have hKK : (Kinv 0 * K 0 : Uh) = 1 := by
    rw [K_eq_expElt, Kinv_eq_expElt, expElt_mul_expElt,
      show (-1 / 2 : ℚ) + 1 / 2 = 0 by norm_num, expElt_zero]
  have hKK' : (K 0 * Kinv 0 : Uh) = 1 := by
    rw [K_eq_expElt, Kinv_eq_expElt, expElt_mul_expElt,
      show (1 / 2 : ℚ) + -1 / 2 = 0 by norm_num, expElt_zero]
  refine evalSeries_relations_eq_zero _ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  · refine MulOpposite.unop_injective ?_
    simp only [antipodeGen, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_op,
      two_mul]
    rw [neg_mul_neg_uh, neg_mul_neg_uh, ← mul_assoc (gen 0 .H), hHKi.eq, mul_assoc (Kinv 0) (gen 0 .H), gen_H_mul_gen_E,
      mul_assoc (Kinv 0), two_mul, mul_add, mul_add]
    abel
  · refine MulOpposite.unop_injective ?_
    simp only [antipodeGen, MulOpposite.unop_mul, MulOpposite.unop_sub, MulOpposite.unop_op,
      two_mul, MulOpposite.unop_add]
    rw [neg_mul_neg_uh, neg_mul_neg_uh, mul_assoc (gen 0 .F), ← hHK.eq, ← mul_assoc (gen 0 .F), ← mul_assoc (gen 0 .H),
      gen_H_mul_gen_F, two_mul, sub_mul, add_mul]
    abel
  · refine MulOpposite.unop_injective ?_
    simp only [antipodeGen, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_smul,
      MulOpposite.unop_op, sinhQuot_op, sinhQuot_neg, smul_neg]
    rw [neg_mul_neg_uh, neg_mul_neg_uh, mul_assoc (Kinv 0), ← mul_assoc (gen 0 .E), hEFK.eq, ← mul_assoc (Kinv 0), hKK, one_mul,
      mul_assoc (gen 0 .F) (K 0), ← mul_assoc (K 0), hKK', one_mul, gen_E_mul_gen_F]
    abel

/-- The antipode of `U_h(sl₂)`. -/
def antipodeHom : Uh →ₐ[ℚ⟦X⟧] Uhᵐᵒᵖ :=
  TensorPower.lift antipodeGen evalSeries_antipodeGen

/-! ### The bimodule action -/

/-- Right multiplication as a homomorphism from the opposite algebra. -/
def mulRightHom : Uhᵐᵒᵖ →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ Uh where
  toFun x := LinearMap.mulRight ℚ⟦X⟧ x.unop
  map_one' := by ext y; simp
  map_mul' x y := by ext z; simp [mul_assoc]
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp [mul_add]
  commutes' c := by ext y; simp [Algebra.smul_def, Algebra.commutes]

/-- The action of one factor: on the left, or on the right through the antipode. -/
def sideHom (i : Fin 2) : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ Uh :=
  if i = 0 then Algebra.lmul ℚ⟦X⟧ Uh else mulRightHom.comp antipodeHom

/-- The linear endomorphisms of `U_h` form a complete algebra. -/
instance : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) (Module.End ℚ⟦X⟧ Uh) :=
  Hadic.isAdicComplete_linearMap (X : ℚ⟦X⟧)

/-- The values of the bimodule action satisfy the relations. -/
theorem evalSeries_bimodGen :
    ∀ r ∈ relations 2,
      TensorPower.evalSeries (fun x : Fin 2 × Generator => sideHom x.1 (gen 0 x.2)) r = 0 := by
  refine evalSeries_relations_eq_zero _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij g g' => ?_
  · simp only [← map_mul, ← map_ofNat (sideHom i) 2, ← map_add, gen_H_mul_gen_E]
  · simp only [← map_mul, ← map_ofNat (sideHom i) 2, gen_H_mul_gen_F]
    exact map_sub (sideHom i) _ _
  · simp only [← map_mul, ← map_sinhQuot, ← map_smul, ← map_add, gen_E_mul_gen_F]
  · have h0 : ∀ a b : Uh, Commute (sideHom 0 a) (sideHom 1 b) := fun a b => by
      refine LinearMap.ext fun y => ?_
      simp [sideHom, mulRightHom, mul_assoc]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h0 _ _
      | exact (h0 _ _).symm

/-- The bimodule action of `U_h ⊗̂ U_h` on `U_h`. -/
def bimodHom : TensorPower 2 →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ Uh :=
  TensorPower.lift _ evalSeries_bimodGen

end StructureMaps

namespace HopfStructure

open StructureMaps

/-- The Hopf structure maps of `U_h(sl₂)`. -/
def standard : HopfStructure where
  iterComul n := TensorPower.lift (comulGen n) (evalSeries_comulGen n)
  antipode := antipodeHom
  bimod := bimodHom
  iterComul_H n := TensorPower.lift_gen _ _ _ _
  iterComul_E n := TensorPower.lift_gen _ _ _ _
  iterComul_F n := TensorPower.lift_gen _ _ _ _
  antipode_H := TensorPower.lift_gen _ _ _ _
  antipode_E := TensorPower.lift_gen _ _ _ _
  antipode_F := TensorPower.lift_gen _ _ _ _
  bimod_left g := by
    rw [bimodHom, TensorPower.lift_gen]
    rfl
  bimod_right g := by
    rw [bimodHom, TensorPower.lift_gen]
    rfl

/-- The structure maps exist. -/
theorem nonempty : Nonempty HopfStructure := ⟨standard⟩

end HopfStructure

end QuantumSl2

end
