/-
The sign of the parameters when fields stand in front of factors of residual variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceForm

/-!
# The sign of fields among factors with other parameters

Fields whose parameters stand in the order of their positions, after all other parameters, and
factors without parameters in front of them, change the sign of the parameters by an exponent
linear in the totals of their degrees and by the exponent of the fields among themselves.

## Main results

* `QuantisationTheory.BVBFV.dataSign_eq_mul`: the dimension of the integral.
* `QuantisationTheory.BVBFV.dataSign_fields_append`: the fields.
* `QuantisationTheory.BVBFV.dataSign_blocks`: all three blocks.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- The dimension of the integral enters through the total of the parameters. -/
theorem dataSign_eq_mul (dim : ℤ) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim ds = (dim * degreeTotal (dataItems ds)).negOnePow * dataSign 0 ds := by
  induction ds with
  | nil => simp [dataSign, dataItems, degreeTotal]
  | cons d ds ih =>
    rw [dataSign, dataSign, ih, dataItems_cons, ← mul_assoc, ← mul_assoc, ← Int.negOnePow_add,
      ← Int.negOnePow_add, degreeTotal_append]
    congr 2
    ring

/-- Fields in the order of their positions in front of factors whose parameters come before. -/
theorem dataSign_fields_append {L : List (ℕ × (ℤ × ℕ))}
    (h : L.Pairwise fun a b => a.2.2 ≤ b.2.2) (R : List (ℤ × Option (ℤ × ℕ)))
    (hR : ∀ p ∈ dataItems R, ∀ a ∈ L, p.2 < a.2.2) :
    dataSign 0 (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ R) =
        (((L.map fun a => (a.1 : ℤ)).sum + (L.map fun a => a.2.1).sum) *
            degreeTotal (dataItems R) +
          fieldExponent (L.map fun a => (a.1, a.2.1))).negOnePow * dataSign 0 R ∧
      dataItems (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ R) =
        L.map (fun a => a.2) ++ dataItems R := by
  induction L with
  | nil => simp [fieldExponent]
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2 fun p hp b hb => hR p hp b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.cons_append]
    rw [dataSign, dataItems_cons, h2, h1, Option.toList_some, ← mul_assoc, ← Int.negOnePow_add]
    refine ⟨?_, rfl⟩
    have hcross : crossParity [a.2] (L.map (fun a => a.2) ++ dataItems R) =
        a.2.1 * degreeTotal (dataItems R) := by
      rw [crossParity_append_right, crossParity_eq_zero fun x hx y hy => ?_, zero_add]
      · have hall : (dataItems R).filter (fun p => p.2 < a.2.2) = dataItems R :=
          List.filter_eq_self.2 fun p hp => decide_eq_true (hR p hp a List.mem_cons_self)
        simp [crossParity, degreeTotal, hall]
      · obtain rfl := List.mem_singleton.1 hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact h.1 b hb
    rw [hcross]
    congr 2
    simp only [degreeTotal, List.map_append, List.map_map, List.sum_append, List.sum_cons,
      fieldExponent, Function.comp_def]
    ring

/-- **Factors without parameters, fields, and factors whose parameters come before**: the sign of
the parameters through an integral of dimension `dim`. -/
theorem dataSign_blocks {k : ℕ} (dim : ℤ) (C R : List (ℤ × Option (ℤ × ℕ)))
    (hC : ∀ d ∈ C, d.2 = none) (q : Fin k → ℕ) (t : Fin k → ℤ) (pos : Fin k → ℕ)
    (hpos : Monotone pos) (hR : ∀ p ∈ dataItems R, ∀ b, p.2 < pos b) :
    dataSign dim (C ++ (List.ofFn (fun b => ((q b : ℤ), some (t b, pos b))) ++ R)) =
      ((dim + (C.map Prod.fst).sum) * ((∑ b, t b) + degreeTotal (dataItems R)) +
          ((∑ b, (q b : ℤ)) + ∑ b, t b) * degreeTotal (dataItems R) +
          ∑ x, ∑ y, if x < y then (q x : ℤ) * t y else 0).negOnePow * dataSign 0 R := by
  let L : List (ℕ × (ℤ × ℕ)) := List.ofFn fun b => (q b, t b, pos b)
  have hL : L.Pairwise fun a b => a.2.2 ≤ b.2.2 :=
    List.pairwise_ofFn.2 fun i j hij => hpos hij.le
  obtain ⟨h1, h2⟩ := dataSign_fields_append hL R fun p hp a ha => by
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
    exact hR p hp b
  simp only [L, List.map_ofFn, Function.comp_def, fieldExponent_ofFn, List.sum_ofFn] at h1 h2
  obtain ⟨h3, h4⟩ := dataSign_none_append C
    (List.ofFn (fun b => ((q b : ℤ), some (t b, pos b))) ++ R) hC
  rw [dataSign_eq_mul, h3, h4, h2, h1, ← mul_assoc, ← mul_assoc, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  congr 2
  simp only [degreeTotal, List.map_append, List.map_ofFn, Function.comp_def, List.sum_append,
    List.sum_ofFn]
  ring

end QuantisationTheory.BVBFV

end
