import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.TauTuple

/-!
# The vertex equations and the Kashiwara–Vergne equations

In a homomorphic expansion of w-tangled foams the vertex has the value `V = e^b e^{uD}` and the
cap the value `e^{c(x)}`; the R4 equation and the cap equation become `e^D (x + y) = ch(y, x)` and
`b = c(x) + c(y) - c(ch(y, x))` in `TAut_2` and `tr_2`, and unitarity makes `j(e^D)` a fixed
multiple `r b` of `b` (Bar-Natan–Dancso II, Section 4.5). This file shows that these say that
`F = e^L`, with `D = L^{21}`, solves the generalized Kashiwara–Vergne problem with the Duflo
function `a = r c`.

## Main results

* `WFoamB.tanExp_swap_apply_add_eq_ch_iff`: the R4 equation is the first equation for `F`.
* `WFoamB.jac_swap_eq_iff`: the cocycle equation for `D` is that for `F`.
* `WFoamB.tr_mk_eq_of_sub_eq_low`: classes of series that start in degree two agree when they
  differ by terms of degree at most one.
* `WFoamB.isSolution_of_vertex_equations`, `WFoamB.vertex_equations_of_isDufloFunction`: the
  two directions of the correspondence.
-/

open GradedCompletion FreeAlgebra

namespace WFoamB

open KV KV.Ass

variable {K : Type*} [Field K]

/-- The sums of the classes of the rotations do not see a difference of degree at most one, so
two classes of series that start in degree two and differ by such terms are equal. -/
theorem tr_mk_eq_of_sub_eq_low [CharZero K] {n : ℕ} {f g h : Ass K (Fin n)}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) 2) (hg : g ∈ degreeGE (gradedPart K (Fin n)) 2)
    (hh : ∀ w : List (Fin n), 2 ≤ w.length → coeff w h = 0)
    (he : tr.mk f - tr.mk g = tr.mk h) : tr.mk f = tr.mk g := by
  rw [← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  rcases lt_or_ge w.length 2 with hl | hl
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sub, mem_degreeGE_iff_coeff.mp hf _ (by rwa [List.length_rotate]),
      mem_degreeGE_iff_coeff.mp hg _ (by rwa [List.length_rotate]), sub_zero]
  · have h0 : tr.mk (f - g - h) = 0 := by rw [map_sub, map_sub, he, sub_self]
    rw [← tr.mk_eq_zero_iff_sum_coeff_rotate.mp h0 w hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub (coeff (w.rotate i)) (f - g), hh _ (by rwa [List.length_rotate]), sub_zero]

variable [CharZero K]

/-- Exchanging the two variables exchanges the arguments of the Campbell–Hausdorff series. -/
theorem subst_swap_ch :
    subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (ch (gen 0) (gen 1)) =
      ch (gen 1) (gen 0) := by
  rw [(isFilteredAlgHom_subst _).map_ch (by simp [coeff_gen]) (by simp [coeff_gen]),
    subst_gen_of_coeff_nil (by simp [coeff_gen]), subst_gen_of_coeff_nil (by simp [coeff_gen])]
  rfl

/-- The R4 equation for `D = L^{21}` is the first Kashiwara–Vergne equation for `L`. -/
theorem tanExp_swap_apply_add_eq_ch_iff (L : Fin 2 → Ass K (Fin 2)) :
    tanExp (ins ![some 1, some 0] L) (gen 0 + gen 1) = ch (gen 1) (gen 0) ↔
      tanExp L (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  have hs : subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) =
      gen 0 + gen 1 := by
    rw [map_add, subst_gen_of_coeff_nil (by simp [coeff_gen]),
      subst_gen_of_coeff_nil (by simp [coeff_gen]), Matrix.cons_val_zero, Matrix.cons_val_one,
      add_comm]
    rfl
  rw [tanExp_ins_swap, Module.End.mul_apply, Module.End.mul_apply, hs, ← subst_swap_ch]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h2 := congrArg (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) h
  rwa [subst_swap_subst_swap, subst_swap_subst_swap] at h2

/-- Exchanging the variables carries the class of `a(x) + a(y) - a(ch(x, y))` to that of
`a(x) + a(y) - a(ch(y, x))`. -/
theorem subst_swap_duflo (a : PowerSeries K) :
    subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
        (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))) =
      evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 1) (gen 0)) := by
  have hT := isFilteredAlgHom_subst (K := K) (X := Fin 2)
    (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  rw [map_sub, map_add, map_evalSeries_of_isFilteredAlgHom hT a (by simp [coeff_gen]),
    map_evalSeries_of_isFilteredAlgHom hT a (by simp [coeff_gen]),
    map_evalSeries_of_isFilteredAlgHom hT a (coeff_nil_ch _ _), subst_swap_ch,
    subst_gen_of_coeff_nil (by simp [coeff_gen]), subst_gen_of_coeff_nil (by simp [coeff_gen]),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm (evalSeries a (gen 1))]
  rfl

/-- The cocycle equation for `D = L^{21}` is the cocycle equation for `L`. -/
theorem jac_swap_eq_iff (L : Fin 2 → Ass K (Fin 2)) (a : PowerSeries K) :
    jac (ins ![some 1, some 0] L) = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
        evalSeries a (ch (gen 1) (gen 0))) ↔
      jac L = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
        evalSeries a (ch (gen 0) (gen 1))) := by
  have hT := isFilteredAlgHom_subst (K := K) (X := Fin 2)
    (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  rw [jac_ins, strandSum_one_zero, ← subst_swap_duflo, ← tr.map_mk_of_isFilteredAlgHom hT]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h2 := congrArg (tr.map (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))) h
  have hinv : ∀ t : tr K (Fin 2), tr.map (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))
      (tr.map (subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) t) = t := fun t => by
    obtain ⟨f, rfl⟩ := tr.mk_surjective t
    rw [tr.map_mk_of_isFilteredAlgHom hT, tr.map_mk_of_isFilteredAlgHom hT, subst_swap_subst_swap]
  rwa [hinv, hinv] at h2

/-- **From the vertex equations to the Kashiwara–Vergne equations.** If `D` satisfies the R4
equation, `j(e^D) = r b` and `b` is the class of `c(x) + c(y) - c(ch(y, x))`, then `L = D^{21}`
is a solution with the Duflo function `r c`, for `c` without terms of degree `0` and `1`. -/
theorem isSolution_of_vertex_equations {L D : tder K 2}
    (hD : (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2)))
    {b : tr K (Fin 2)} {c : PowerSeries K} (hc : PowerSeries.X ^ 2 ∣ c) {r : K}
    (h4 : tanExp (D : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 1) (gen 0))
    (hU : jac (D : Fin 2 → Ass K (Fin 2)) = r • b)
    (hC : b = tr.mk (evalSeries c (gen 0) + evalSeries c (gen 1) -
      evalSeries c (ch (gen 1) (gen 0)))) :
    IsSolution L ∧ IsDufloFunction L (r • c) := by
  have hj : jac (L : Fin 2 → Ass K (Fin 2)) =
      tr.mk (evalSeries (r • c) (gen 0) + evalSeries (r • c) (gen 1) -
        evalSeries (r • c) (ch (gen 0) (gen 1))) := by
    refine (jac_swap_eq_iff _ _).1 ?_
    rw [← hD, Ass.evalSeries_smul, Ass.evalSeries_smul, Ass.evalSeries_smul, ← smul_add,
      ← smul_sub, map_smul, ← hC, hU]
  have hd : IsDufloFunction L (r • c) :=
    ⟨PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      rw [map_smul, PowerSeries.X_pow_dvd_iff.mp hc m hm, smul_zero], hj⟩
  exact ⟨⟨(tanExp_swap_apply_add_eq_ch_iff _).1 (hD ▸ h4), _, hd⟩, hd⟩

/-- **From the Kashiwara–Vergne equations to the vertex equations.** For a solution `L` with
Duflo function `a` and `r ≠ 0`, the derivation `D = L^{21}`, the combination `b = j(e^D) / r`
and `c = a / r` satisfy the three vertex equations. -/
theorem vertex_equations_of_isDufloFunction {L : tder K 2} (hL : IsSolution L)
    {a : PowerSeries K} (ha : IsDufloFunction L a) {r : K} (hr : r ≠ 0) :
    ∃ (D : tder K 2) (b : tr K (Fin 2)),
      (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2)) ∧
        PowerSeries.X ^ 2 ∣ r⁻¹ • a ∧
        tanExp (D : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 1) (gen 0) ∧
        jac (D : Fin 2 → Ass K (Fin 2)) = r • b ∧
        b = tr.mk (evalSeries (r⁻¹ • a) (gen 0) + evalSeries (r⁻¹ • a) (gen 1) -
          evalSeries (r⁻¹ • a) (ch (gen 1) (gen 0))) := by
  have hj := (jac_swap_eq_iff _ a).2 ha.2
  refine ⟨⟨_, ins_mem_tder ![some 1, some 0] L.2⟩,
    r⁻¹ • jac (ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2))), rfl,
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      rw [map_smul, PowerSeries.X_pow_dvd_iff.mp ha.1 m hm, smul_zero],
    (tanExp_swap_apply_add_eq_ch_iff _).2 hL.1, (smul_inv_smul₀ hr _).symm, ?_⟩
  rw [hj, Ass.evalSeries_smul, Ass.evalSeries_smul, Ass.evalSeries_smul, ← smul_add, ← smul_sub,
    map_smul]

end WFoamB
