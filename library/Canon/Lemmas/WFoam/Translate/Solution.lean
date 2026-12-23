import Canon.Lemmas.KashiwaraVergne.MapCoeff
import Canon.Lemmas.WFoam.Structure.NormalFormUnique
import Canon.Lemmas.WFoam.Translate.Cap
import Canon.Lemmas.WFoam.Translate.Equations

/-!
# Vertex and cap values and Kashiwara–Vergne solutions

The pairs of a v-small series `V = exp (ι b + u(D, 0))` of a vertex and a series `C = exp ι(c)`
of a cap that satisfy R4, unitarity and the cap equation are the solutions `(L, a)` of the
generalized Kashiwara–Vergne problem, `D = L^{21}` and `a = 2 c` (Bar-Natan–Dancso II,
Section 4.5).

## Main results

* `WFoamB.ArrowAlgebra.exists_isVertexSeries_of_isDufloFunction`: from solutions to series.
* `WFoamB.ArrowAlgebra.exists_isSolution_of_isVertexSeries`: from series to solutions.
* `WFoamB.ArrowAlgebra.eq_of_isVertexSeries`: the derivation determines the series of a vertex.
* `WFoamB.ArrowAlgebra.component_eq_of_exp_wheelSum_sub_mem_capKilled`: the cap value determines
  `c` in the degrees `≥ 2`.
-/

open GradedCompletion (component degreeGE exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace ArrowAlgebra

open StrandWords

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Classes of series that start in degree two are seen by their wheels. -/
theorem tr_mk_eq_of_wheelSum_eq {f g : Ass K (Fin n)}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) 2) (hg : g ∈ degreeGE (gradedPart K (Fin n)) 2)
    (h : wheelsOfTr (tr.mk f) = (wheelsOfTr (tr.mk g) : Series K n)) : tr.mk f = tr.mk g := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, wheelSum_mk_eq_zero_iff] at h
  rw [← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  rcases lt_or_ge w.length 2 with hl | hl
  · refine Finset.sum_eq_zero fun i _ => ?_
    exact mem_degreeGE_iff_coeff.mp (Submodule.sub_mem _ hf hg) _ (by rwa [List.length_rotate])
  · exact h w hl

omit [CharZero K] in
/-- The representative of the divergence of a tangential derivation starts in degree two. -/
theorem divRep_mem_degreeGE_two {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) :
    divRep a ∈ degreeGE (gradedPart K (Fin n)) 2 := by
  rw [divRep_apply]
  refine Submodule.sum_mem _ fun k _ => mem_degreeGE_iff_coeff.mpr fun w hw => ?_
  rw [coeff_gen_mul]
  split_ifs with h
  · obtain rfl : w = [k] := by
      rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
      · simp at h
      · simpa using h
      · simp at hw
    rw [coeff_partialDeriv]
    simpa using (KV.mem_tder_iff.1 ha k).2
  · rfl

/-- The representative of `j` of a tangential derivation starts in degree two. -/
theorem jacRep_mem_degreeGE_two {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) :
    jacRep a ∈ degreeGE (gradedPart K (Fin n)) 2 := by
  refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
  rw [jacRep, component_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul, GradedCompletion.mem_degreeGE.1
    ((raisesDegree_tupleDer_completion a).pow_apply_mem m (divRep_mem_degreeGE_two ha)) d
      (by omega), smul_zero]

omit [CharZero K] in
/-- A power series without terms of degree `0` and `1`, at any series, starts
in degree two. -/
theorem evalSeries_mem_degreeGE_two {c : PowerSeries K} (hc : PowerSeries.X ^ 2 ∣ c)
    (f : Ass K (Fin n)) :
    evalSeries c f ∈ degreeGE (gradedPart K (Fin n)) 2 := by
  refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
  rw [evalSeries, component_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [PowerSeries.X_pow_dvd_iff.mp hc m (by simp only [Finset.mem_range] at hm; omega),
    zero_smul, map_zero]

omit [CharZero K] in
/-- The terms of a series in one letter given by a power series. -/
theorem component_evalSeries_gen (c : PowerSeries K) (k : ℕ) :
    component (gradedPart K (Fin 1)) k (evalSeries c (Ass.gen 0)) =
      PowerSeries.coeff k c • FreeAlgebra.ι K (0 : Fin 1) ^ k := by
  have hmem : ∀ m, FreeAlgebra.ι K (0 : Fin 1) ^ m ∈ gradedPart K (Fin 1) m := fun m => by
    simpa using SetLike.pow_mem_graded m (FreeAlgebra.ι_mem_gradedPart_one (0 : Fin 1))
  have hg : ∀ m, (Ass.gen 0 : Ass K (Fin 1)) ^ m =
      FreeAlgebra.lift K Ass.gen (FreeAlgebra.ι K (0 : Fin 1) ^ m) := fun m => by
    rw [map_pow, FreeAlgebra.lift_ι_apply]
  rw [evalSeries, component_sum, Finset.sum_eq_single k]
  · rw [map_smul, hg, component_lift_gen_of_mem (hmem k), if_pos rfl]
  · intro m _ hm
    rw [map_smul, hg, component_lift_gen_of_mem (hmem m), if_neg (Ne.symm hm), smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 k.lt_succ_self) h

omit [CharZero K] in
/-- In one letter every term is a multiple of the power of the letter. -/
theorem exists_component_eq_smul_pow (g : Ass K (Fin 1)) (k : ℕ) :
    ∃ s : K, component (gradedPart K (Fin 1)) k g = s • FreeAlgebra.ι K (0 : Fin 1) ^ k := by
  have h := component_mem k g
  rw [FreeAlgebra.gradedPart_eq_span_basis] at h
  generalize component (gradedPart K (Fin 1)) k g = p at h ⊢
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, (zero_smul K _).symm⟩
  | add p q _ _ hp hq =>
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨s + t, (add_smul s t _).symm⟩
  | smul r p _ hp =>
    obtain ⟨s, rfl⟩ := hp
    exact ⟨r * s, smul_smul r s _⟩
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨l, rfl⟩ := FreeMonoid.ofList.surjective w
    have hl : l = List.replicate k 0 :=
      List.eq_replicate_iff.2 ⟨hw, fun i _ => Subsingleton.elim _ _⟩
    exact ⟨1, by simp [hl, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
      List.map_replicate, List.prod_replicate]⟩

/-- The wheels only depend on the terms of degree `≥ 2`. -/
theorem wheelSum_mk_congr {f g : Ass K (Fin n)}
    (h : ∀ k, 2 ≤ k →
      component (gradedPart K (Fin n)) k f = component (gradedPart K (Fin n)) k g) :
    wheelsOfTr (tr.mk f) = (wheelsOfTr (tr.mk g) : Series K n) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, wheelSum_mk_eq_zero_iff]
  intro w hw
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [coeff_eq_repr_component, map_sub, List.length_rotate, h _ hw, sub_self, map_zero,
    Finsupp.zero_apply]

/-- The series `e^b e^{uD}` is v-small: it is `exp (ι b' + u(D, 0))`. -/
theorem exists_exp_wheelSum_add_upper (D : tder K n) (b : tr K (Fin n)) :
    ∃ b', exp (wheelsOfTr b' + upper D 0) =
      (exp (wheelsOfTr b) * exp (upper D 0) : Series K n) := by
  obtain ⟨D', α', b', e⟩ := (isGroupLike_iff_exists_upper_wheelSum (by
      rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_exp,
        GradedCompletion.component_zero_exp, one_mul])).1
    ((isGroupLike_exp_wheelSum b).mul (isGroupLike_exp_upper D 0))
  obtain ⟨f, rfl⟩ := tr.mk_surjective b'
  have e' := e
  rw [← treeSeries_eq_upper D' α', exp_treeSeries_add_wheelSum (upper_series_mem_lie D' α'),
    treeSeries_eq_upper] at e'
  refine ⟨tr.mk f, ?_⟩
  rw [e, (exp_wheelSum_mul_exp_upper_inj e').1, add_comm (wheelsOfTr (tr.mk f))]

/-- A v-small series in the form `e^b e^{uD}`. -/
theorem exists_exp_wheelSum_mul_exp_treeSeries (D : tder K n) (b : tr K (Fin n)) :
    ∃ b', exp (wheelsOfTr b + upper D 0) =
      (exp (wheelsOfTr b') * exp (treeSeries (D : Fin n → Ass K (Fin n))) : Series K n) := by
  obtain ⟨f, rfl⟩ := tr.mk_surjective b
  rw [add_comm, ← treeSeries_coe,
    exp_treeSeries_add_wheelSum (fun k => (KV.mem_tder_iff.1 D.2 k).1)]
  exact ⟨_, rfl⟩

/-- The derivation determines the v-small series of a vertex. -/
theorem eq_of_isVertexSeries {D : tder K 2} {b b' : tr K (Fin 2)}
    (h : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
    (h' : IsVertexSeries (exp (wheelsOfTr b' + upper D 0))) :
    exp (wheelsOfTr b + upper D 0) = exp (wheelsOfTr b' + upper D 0) := by
  have ha : ∀ k, (D : Fin 2 → Ass K (Fin 2)) k ∈ lie K (Fin 2) := fun k =>
    (KV.mem_tder_iff.1 D.2 k).1
  obtain ⟨c, hc⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  obtain ⟨c', hc'⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b'
  rw [hc] at h ⊢
  rw [hc'] at h' ⊢
  have e := ((isVertexSeries_iff ha c).1 h).2
  have e' := ((isVertexSeries_iff ha c').1 h').2
  rw [map_sub, map_smul, sub_eq_zero] at e e'
  have : (wheelsOfTr c : Series K 2) = wheelsOfTr c' :=
    smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) (e.trans e'.symm)
  rw [this]

/-- The derivation `D` with `e^D (x + y) = ch(y, x)` applied to `c(x + y)` gives `c(ch(y, x))`. -/
theorem tanExp_subst_evalSeries {a : Fin 2 → Ass K (Fin 2)}
    (h4 : tanExp a (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 1) (Ass.gen 0)) (c : PowerSeries K) :
    tanExp a (subst (fun _ => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)))
        (evalSeries c (Ass.gen (0 : Fin 1)))) =
      evalSeries c (ch (Ass.gen 1) (Ass.gen 0)) := by
  have h01 : coeff [] (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  rw [map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst _) c (by simp [coeff_gen]),
    subst_gen_of_coeff_nil (b := fun _ : Fin 1 => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2))) h01,
    map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_tanExp a) c h01, h4]

omit [CharZero K] in
theorem subst_evalSeries_gen (c : PowerSeries K) (k : Fin 2) :
    subst (fun _ => (Ass.gen k : Ass K (Fin 2))) (evalSeries c (Ass.gen (0 : Fin 1))) =
      evalSeries c (Ass.gen k) := by
  rw [map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst _) c (by simp [coeff_gen]),
    subst_gen_of_coeff_nil (by simp [coeff_gen])]

/-- The cap equation for a vertex with `e^D (x + y) = ch(y, x)` and a power series `c`. -/
theorem isCapSeries_evalSeries_iff {a : Fin 2 → Ass K (Fin 2)} (ha : ∀ k, a k ∈ lie K (Fin 2))
    (h4 : tanExp a (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 1) (Ass.gen 0)) (b : tr K (Fin 2))
    (c : PowerSeries K) :
    IsCapSeries (exp (wheelsOfTr b) * exp (treeSeries a))
        (exp (wheelsOfTr (tr.mk (evalSeries c (Ass.gen (0 : Fin 1)))))) ↔
      (wheelsOfTr b : Series K 2) = wheelsOfTr (tr.mk (evalSeries c (Ass.gen 0) +
        evalSeries c (Ass.gen 1) - evalSeries c (ch (Ass.gen 1) (Ass.gen 0)))) := by
  rw [isCapSeries_exp_wheelSum_iff ha, tanExp_subst_evalSeries h4, subst_evalSeries_gen,
    subst_evalSeries_gen]
  simp only [map_sub, map_add]
  rw [sub_eq_zero, eq_sub_iff_add_eq]

/-- **From solutions to series.** A solution `L` with Duflo function `a` gives a v-small series of
a vertex with derivation `D = L^{21}` and a series of a cap with `c = a / 2`. -/
theorem exists_isVertexSeries_of_isDufloFunction {L : tder K 2} (hL : IsSolution L)
    {a : PowerSeries K} (ha : IsDufloFunction L a) :
    ∃ (D : tder K 2) (b : tr K (Fin 2)),
      (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2)) ∧
      IsVertexSeries (exp (wheelsOfTr b + upper D 0)) ∧
      IsCapSeries (exp (wheelsOfTr b + upper D 0))
        (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))))) := by
  obtain ⟨D, b, hD, -, h4, hj, hb⟩ := vertex_equations_of_isDufloFunction hL ha (two_ne_zero' K)
  have hl : ∀ k, (D : Fin 2 → Ass K (Fin 2)) k ∈ lie K (Fin 2) := fun k =>
    (KV.mem_tder_iff.1 D.2 k).1
  obtain ⟨b', e⟩ := exists_exp_wheelSum_add_upper D b
  rw [← treeSeries_coe] at e
  refine ⟨D, b', hD, ?_⟩
  rw [← treeSeries_coe, e]
  exact ⟨(isVertexSeries_iff hl b).2 ⟨h4, by rw [hj, sub_self, map_zero]⟩,
    (isCapSeries_evalSeries_iff hl h4 b _).2 (congrArg wheelsOfTr hb)⟩

/-- **From series to solutions.** The derivation `D` of a v-small series of a vertex and the
series `g` of a cap give the solution `L = D^{21}` whose Duflo function is `2 g` in the degrees
`≥ 2`. -/
theorem exists_isSolution_of_isVertexSeries {D : tder K 2} {b : tr K (Fin 2)}
    {g : Ass K (Fin 1)} (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
    (hC : IsCapSeries (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr (tr.mk g)))) :
    ∃ (L : tder K 2) (a : PowerSeries K),
      (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2)) ∧
      IsSolution L ∧ IsDufloFunction L a ∧
      ∀ k, 2 ≤ k → PowerSeries.coeff k a • FreeAlgebra.ι K (0 : Fin 1) ^ k =
        (2 : K) • component (gradedPart K (Fin 1)) k g := by
  have hl : ∀ k, (D : Fin 2 → Ass K (Fin 2)) k ∈ lie K (Fin 2) := fun k =>
    (KV.mem_tder_iff.1 D.2 k).1
  obtain ⟨b₁, e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [e] at hV hC
  obtain ⟨h4, hU⟩ := (isVertexSeries_iff hl b₁).1 hV
  choose s hs using exists_component_eq_smul_pow g
  set c : PowerSeries K := PowerSeries.mk fun k => if k < 2 then 0 else s k with hc
  have hc2 : PowerSeries.X ^ 2 ∣ c :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by rw [hc, PowerSeries.coeff_mk, if_pos hm]
  have hcs : ∀ k, 2 ≤ k → component (gradedPart K (Fin 1)) k (evalSeries c (Ass.gen 0)) =
      component (gradedPart K (Fin 1)) k g := fun k hk => by
    rw [component_evalSeries_gen, hc, PowerSeries.coeff_mk, if_neg (Nat.not_lt.2 hk), ← hs k]
  rw [← wheelSum_mk_congr hcs] at hC
  have hb := (isCapSeries_evalSeries_iff hl h4 b₁ c).1 hC
  rw [map_sub, map_smul, sub_eq_zero, hb, ← map_smul, ← map_smul, jac_eq_mk_jacRep] at hU
  have hj : jac (D : Fin 2 → Ass K (Fin 2)) = (2 : K) • tr.mk (evalSeries c (Ass.gen 0) +
      evalSeries c (Ass.gen 1) - evalSeries c (ch (Ass.gen 1) (Ass.gen 0))) := by
    rw [jac_eq_mk_jacRep, ← map_smul]
    refine (tr_mk_eq_of_wheelSum_eq ?_ (jacRep_mem_degreeGE_two D.2) hU).symm
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
      (evalSeries_mem_degreeGE_two hc2 _) (evalSeries_mem_degreeGE_two hc2 _))
        (evalSeries_mem_degreeGE_two hc2 _))
  let L : tder K 2 := ⟨_, ins_mem_tder ![some 1, some 0] D.2⟩
  have hD : (D : Fin 2 → Ass K (Fin 2)) =
      ins ![some 1, some 0] (L : Fin 2 → Ass K (Fin 2)) := by
    funext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [ins_apply_of_eq_some (s := ![some 1, some 0]) _ (l := (1 : Fin 2)) rfl]
      change _ = subst _ (ins ![some 1, some 0] (D : Fin 2 → Ass K (Fin 2)) 1)
      rw [ins_apply_of_eq_some (s := ![some 1, some 0]) _ (l := (0 : Fin 2)) rfl,
        strandSum_one_zero, subst_swap_subst_swap]
    · rw [ins_apply_of_eq_some (s := ![some 1, some 0]) _ (l := (0 : Fin 2)) rfl]
      change _ = subst _ (ins ![some 1, some 0] (D : Fin 2 → Ass K (Fin 2)) 0)
      rw [ins_apply_of_eq_some (s := ![some 1, some 0]) _ (l := (1 : Fin 2)) rfl,
        strandSum_one_zero, subst_swap_subst_swap]
  obtain ⟨hs', hd⟩ := isSolution_of_vertex_equations hD hc2 h4 hj rfl
  exact ⟨L, _, hD, hs', hd, fun k hk => by
    rw [map_smul, smul_eq_mul, mul_smul, ← component_evalSeries_gen, hcs k hk]⟩

/-- The series of a cap, on a capped strand, determines the terms of degree `≥ 2` of its
exponent. -/
theorem component_eq_of_exp_wheelSum_sub_mem_capKilled {g g' : Ass K (Fin 1)}
    (h : ∀ d, component (degreePart K 1) d
      (exp (wheelsOfTr (tr.mk g)) - exp (wheelsOfTr (tr.mk g'))) ∈ capKilled K 1) {k : ℕ}
    (hk : 2 ≤ k) :
    component (gradedPart K (Fin 1)) k g = component (gradedPart K (Fin 1)) k g' := by
  have h0 : wheelsOfTr (tr.mk g - tr.mk g') = (0 : Series K 1) := by
    refine wheelSum_eq_zero_of_exp_sub_one_mem_capKilled _ fun d => ?_
    have h1 := component_mul_mem_capKilled (exp (wheelsOfTr (-tr.mk g'))) h d
    rwa [mul_sub, ← exp_wheelSum_add, ← exp_wheelSum_add, neg_add_eq_sub, neg_add_cancel,
      map_zero, GradedCompletion.exp_zero] at h1
  rw [← map_sub, wheelSum_mk_eq_zero_iff] at h0
  have hrot : ∀ r, (List.replicate k (0 : Fin 1)).rotate r = List.replicate k 0 := fun r =>
    List.rotate_replicate _ _ _
  have h2 := h0 (List.replicate k 0) (by simpa using hk)
  simp only [hrot, List.length_replicate, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_eq_zero, Nat.cast_eq_zero, show k ≠ 0 by omega, false_or] at h2
  obtain ⟨s, hs⟩ := exists_component_eq_smul_pow (g - g') k
  rw [coeff_eq_repr_component, List.length_replicate, hs] at h2
  have hp : FreeAlgebra.ι K (0 : Fin 1) ^ k = FreeAlgebra.basisFreeMonoid K (Fin 1)
      (FreeMonoid.ofList (List.replicate k 0)) := by
    simp [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, List.map_replicate,
      List.prod_replicate]
  rw [hp, map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul, map_sub, sub_eq_zero] at hs
  exact hs

end ArrowAlgebra

end WFoamB
