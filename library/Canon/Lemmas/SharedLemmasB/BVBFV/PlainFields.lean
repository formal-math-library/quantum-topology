/-
The fields of abelian BF theory among the variables of a BF-like theory with one component.
-/
import Canon.Lemmas.SharedLemmasB.AbelianMaster

/-!
# Plain variables of a theory with one component

The states of BF-like theories depend on coordinates of the residual fields and on composite
boundary fields, those of abelian BF theory on residual classes and on plain boundary fields.  For
one component the coordinates and the composite fields of one letter are fields of abelian BF
theory, of the same degrees; no field belongs to a longer word.

## Main definitions

* `SharedLemmasB.IsPlain j`: the index `j` is a residual coordinate or a field of one letter.
* `SharedLemmasB.plainField c x`: the field of abelian BF theory for the variable `x`.
* `SharedLemmasB.IsValueAt hħ F f`: the function `f` of the fields is the value at `ħ` of `F`.

## Main results

* `SharedLemmasB.apply_abelianVariables`: the field is the image of the variable.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {c : ResidualBases gf}

/-- The variable is a residual coordinate or a composite field of one letter. -/
def IsPlain {ρ : Type} (j : CompositeIndex Unit ρ) : Prop :=
  ∀ b, j.block? = some b → b.2.length = 1

variable (c) in
/-- The field of abelian BF theory for a variable of a theory with one component: a multiple of a
class of the dual bases for a residual coordinate, the form itself for a composite field. -/
def plainField : (c.gaugeData.variables Unit).Point → (stateFields P).Point
  | ⟨Sum.inl (true, _, r), t⟩ =>
      ⟨Sum.inl ⟨1 - (r.1 : ℕ)⟩, (show ℝ from t) • residualA P r.1 (c.basisA r.1 r.2)⟩
  | ⟨Sum.inl (false, _, r), t⟩ =>
      ⟨Sum.inl ⟨(n : ℤ) - 1 - (n + 1 - r.1 : ℕ)⟩,
        (show ℝ from t) • residualB P (n + 1 - r.1) (c.basisB r.1 r.2)⟩
  | ⟨Sum.inr (true, _, q), α⟩ => ⟨Sum.inr (Sum.inl q), α⟩
  | ⟨Sum.inr (false, _, q), β⟩ => ⟨Sum.inr (Sum.inr q), β⟩

/-- It is the image of the variable among the fields. -/
theorem apply_abelianVariables {x : (c.gaugeData.variables Unit).Point} (hx : IsPlain x.1) :
    (abelianVariables c).apply x = [plainField c x] := by
  obtain ⟨⟨inA, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · cases inA <;> rfl
  · have hI : I.1.length = 1 := hx _ rfl
    cases inA <;> simp only [GradedMap.apply, abelianVariables, hI, if_true, List.map_cons,
      List.map_nil] <;> rfl

/-- The degrees of a variable and of its field agree. -/
theorem degree_plainField {x : (c.gaugeData.variables Unit).Point} (hx : IsPlain x.1) :
    (stateFields P).degree (plainField c x).1 = (c.gaugeData.variables Unit).degree x.1 := by
  rw [(abelianVariables c).degree_of_mem_apply (x := x) (y := plainField c x) (by
    rw [apply_abelianVariables hx]; exact List.mem_singleton_self _), add_zero]

/-- The degrees of a list of variables and of their fields agree. -/
theorem listDegree_map_plainField {l : List (c.gaugeData.variables Unit).Point}
    (hl : ∀ x ∈ l, IsPlain x.1) : (stateFields P).listDegree (l.map (plainField c)) =
      (c.gaugeData.variables Unit).listDegree l := by
  rw [GradedSpace.listDegree, GradedSpace.listDegree, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx => degree_plainField (hl x hx))

variable {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The function `f` of the fields is the value at `ħ` of the functional `F` of the variables. -/
def IsValueAt (F : List (c.gaugeData.variables Unit).Point → StateRing)
    (f : List (stateFields P).Point → ℂ) : Prop :=
  ∀ l : List (c.gaugeData.variables Unit).Point, (∀ x ∈ l, IsPlain x.1) →
    hbarValue hħ (F l) = f (l.map (plainField c))

/-- The value at `ħ` as a sum over the powers that occur. -/
theorem hbarValue_eq_sum {s : StateRing} {S : Finset ℤ}
    (hS : ∀ e ∉ S, (PowerSeries.coeff 0 s).coeff e = 0) :
    hbarValue hħ s = ∑ e ∈ S, (ħ : ℂ) ^ e * (PowerSeries.coeff 0 s).coeff e := by
  have h : PowerSeries.coeff 0 s = ∑ e ∈ S, LaurentPolynomial.C ((PowerSeries.coeff 0 s).coeff e) *
      LaurentPolynomial.T e := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with he
    exacts [rfl, hS e he]
  rw [hbarValue, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, mul_comm, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

end SharedLemmasB
