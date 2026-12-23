import Canon.Lemmas.WFoam.Translate.Vertex

/-!
# The cap equation

On strands that end in caps the diagrams with a head at the top of a strand vanish, so the trees
disappear and the wheels survive. For `V = e^b e^{uD}` and a cap `C = e^{c(x)}` the cap equation
therefore says that the wheels of `b + e^D (c(x + y)) - c(x) - c(y)` vanish (Bar-Natan–Dancso II,
Section 4.5).

## Main results

* `WFoamB.ArrowAlgebra.component_exp_treeSeries_sub_one_mem_capKilled`: trees die at caps.
* `WFoamB.ArrowAlgebra.wheelSum_eq_zero_of_exp_sub_one_mem_capKilled`: wheels survive.
* `WFoamB.ArrowAlgebra.isCapSeries_exp_wheelSum_iff`: the cap equation.
-/

open GradedCompletion (component degreeGE exp expOp adLeft)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace ArrowAlgebra

open StrandWords

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- What caps kill is a left ideal. -/
theorem mul_mem_capKilled (y : ArrowAlgebra K n) {x : ArrowAlgebra K n} (hx : x ∈ capKilled K n) :
    y * x ∈ capKilled K n := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, j, u, a, hD, rfl⟩ := hx
    induction y using induction_of with
    | h0 => rw [zero_mul]; exact zero_mem _
    | hadd p q hp hq => rw [add_mul]; exact add_mem hp hq
    | hof c E =>
      rw [smul_mul_assoc, ← of_mul]
      refine Submodule.smul_mem _ c (Submodule.subset_span
        ⟨E * D, j, E.1 j ++ u.map (Sum.map (· + E.degree) (· + E.degree)), a + E.degree, ?_,
          rfl⟩)
      change (StrandDiagram.stack E D).1 j = _
      rw [StrandDiagram.stack_val]
      simp [hD, List.map_append, List.append_assoc]

omit [CharZero K] in
/-- The trees of polynomials without constant term are killed by caps. -/
theorem treeMap_mem_capKilled (j : Fin n) {p : FreeAlgebra K (Fin n)}
    (hp : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr p 1 = 0) :
    treeMap K j p ∈ capKilled K n := by
  rw [← (FreeAlgebra.basisFreeMonoid K (Fin n)).linearCombination_repr p,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
  rw [map_smul, treeMap_basis]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hv : v ≠ [] := by
    rintro rfl
    exact Finsupp.mem_support_iff.1 hw hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.eq_nil_of_length_eq_zero hv)
  refine ⟨_, j, StrandDiagram.tailWords v v.length j ++ (List.range k).map Sum.inr, k, ?_, rfl⟩
  rw [(StrandDiagram.tree_val j v).1]
  simp [StrandDiagram.wordsOn, hk, List.range_succ]

omit [CharZero K] in
/-- A left multiple of what caps kill is killed, for series. -/
theorem component_mul_mem_capKilled (Y : Series K n) {X : Series K n}
    (h : ∀ d, component (degreePart K n) d X ∈ capKilled K n) (d : ℕ) :
    component (degreePart K n) d (Y * X) ∈ capKilled K n := by
  rw [GradedCompletion.component_mul]
  exact Submodule.sum_mem _ fun p _ => mul_mem_capKilled _ (h _)

omit [CharZero K] in
theorem component_treeSeries_mem_capKilled {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (d : ℕ) :
    component (degreePart K n) d (treeSeries a) ∈ capKilled K n := by
  rw [component_treeSeries]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [(component_zero_eq_zero_iff (f := a j)).2 (coeff_nil_of_mem_lie (ha j)), map_zero]
    exact zero_mem _
  · exact treeMap_mem_capKilled j (FreeAlgebra.repr_eq_zero_of_mem_gradedPart
      (component_mem d (a j)) (by simpa using hd.ne))

/-- The exponential of trees is one on capped strands. -/
theorem component_exp_treeSeries_sub_one_mem_capKilled {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (d : ℕ) :
    component (degreePart K n) d (exp (treeSeries a) - 1) ∈ capKilled K n := by
  rw [map_sub, GradedCompletion.component_exp, Finset.sum_range_succ', pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
  rw [pow_succ]
  exact component_mul_mem_capKilled _ (component_treeSeries_mem_capKilled ha) d

/-- The exponential of wheels is one on capped strands only if the wheels vanish. -/
theorem wheelSum_eq_zero_of_exp_sub_one_mem_capKilled (t : tr K (Fin n))
    (h : ∀ d, component (degreePart K n) d (exp (wheelsOfTr t) - 1) ∈ capKilled K n) :
    wheelsOfTr t = (0 : Series K n) := by
  obtain ⟨f, rfl⟩ := tr.mk_surjective t
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  refine component_wheelSum_mk_eq_zero f d fun hd w => ?_
  set W : Series K n := wheelsOfTr (tr.mk f)
  have hW : W ∈ degreeGE (degreePart K n) d := GradedCompletion.mem_degreeGE.2 ih
  have hpow : ∀ m, component (degreePart K n) d (W ^ (m + 2)) = 0 := fun m => by
    rw [pow_succ, pow_succ, mul_assoc]
    refine GradedCompletion.mem_degreeGE.1 (GradedCompletion.mul_mem_degreeGE
      (show W ^ m ∈ degreeGE (degreePart K n) 0 by
        rw [GradedCompletion.degreeGE_zero]; exact Submodule.mem_top)
      (GradedCompletion.mul_mem_degreeGE hW hW)) d (by omega)
  have hc : component (degreePart K n) d (exp W - 1) =
      wheelMap K (component (gradedPart K (Fin n)) d f) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [map_sub, GradedCompletion.component_exp, show 2 + k + 1 = k + 1 + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ',
      GradedCompletion.component_one, if_neg (by omega), sub_zero, pow_zero,
      GradedCompletion.component_one, if_neg (by omega), smul_zero, add_zero,
      Finset.sum_eq_zero fun m _ => by rw [show m + 1 + 1 = m + 2 from rfl, hpow, smul_zero],
      zero_add, pow_one, component_wheelSum]
    simp
  have hk := h d
  rw [hc] at hk
  have := sum_rotate_eq_zero_of_wheelMap_killed hd (component_mem d f) (fun L hL => by
    have hle : capKilled K n ≤ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨D, j, u, a, hD, rfl⟩
      exact hL D j u a hD)
    exact hle hk) w
  refine (Finset.sum_congr rfl fun r _ => ?_).trans this
  rw [coeff_eq_repr_component, List.length_rotate, List.length_ofFn]

/-- Conjugation by the exponential of trees, on the exponentials of wheels. -/
theorem exp_treeSeries_mul_exp_wheelSum {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (f : Ass K (Fin n)) :
    exp (treeSeries a) * exp (wheelsOfTr (tr.mk f)) =
      exp (wheelsOfTr (tr.mk (tanExp a f))) * exp (treeSeries a) := by
  rw [GradedCompletion.exp_mul_eq_expOp_adLeft_mul_exp (treeSeries_mem_degreeGE_one ha),
    GradedCompletion.expOp_exp (GradedCompletion.adLeft_mul _)
      (GradedCompletion.raisesDegree_adLeft (treeSeries_mem_degreeGE_one ha))
      (GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one _) 0 Nat.one_pos),
    tanExp_eq_expOp]
  congr 2
  exact (GradedCompletion.map_expOp (T := wheelsOfTr ∘ₗ tr.mk)
    (fun _ _ h => wheelSum_mk_mem_degreeGE h) (raisesDegree_tupleDer_completion a)
    (fun g => wheelSum_tupleDer ha g) f).symm

/-- The exponentials of wheels multiply. -/
theorem exp_wheelSum_add (s t : tr K (Fin n)) :
    exp (wheelsOfTr (s + t) : Series K n) = exp (wheelsOfTr s) * exp (wheelsOfTr t) := by
  rw [map_add, GradedCompletion.exp_add
    (GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one s) 0 Nat.one_pos)
    (GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one t) 0 Nat.one_pos)
    (sub_eq_zero.1 (lie_wheelSum_wheelSum s t))]

omit [CharZero K] in
/-- The substitution of letters for the letter of a series in one letter, degree by degree. -/
theorem component_subst_const_gen (k : Fin n) (g : Ass K (Fin 1)) (d : ℕ) :
    component (gradedPart K (Fin n)) d (subst (fun _ => Ass.gen k) g) =
      renameLetters K (fun _ => k) (component (gradedPart K (Fin 1)) d g) := by
  have h : (fun _ : Fin 1 => (Ass.gen k : Ass K (Fin n))) = fun _ : Fin 1 =>
      FreeAlgebra.lift K (Ass.gen : Fin n → Ass K (Fin n)) (FreeAlgebra.ι K k) :=
    funext fun _ => (FreeAlgebra.lift_ι_apply _ _).symm
  rw [h]
  exact Ass.component_subst_lift_gen (fun _ => FreeAlgebra.ι_mem_gradedPart_one _) g d

omit [CharZero K] in
/-- The derivation of the arrow from the first to the second strand brackets the series in the
second letter with the first. -/
theorem tupleDer_single_subst (g : Ass K (Fin 1)) :
    tupleDer (Pi.single 1 (Ass.gen 0)) (subst (fun _ => (Ass.gen 1 : Ass K (Fin 2))) g) =
      subst (fun _ => Ass.gen 1) g * Ass.gen 0 - Ass.gen 0 * subst (fun _ => Ass.gen 1) g := by
  set a : Fin 2 → Ass K (Fin 2) := Pi.single 1 (Ass.gen 0)
  set S := subst (fun _ : Fin 1 => (Ass.gen 1 : Ass K (Fin 2))) with hS
  refine LinearMap.congr_fun (linearMap_ext_of_lift_gen (T := tupleDer a ∘ₗ S)
    (T' := (LinearMap.mulRight K (Ass.gen 0) - LinearMap.mulLeft K (Ass.gen 0)) ∘ₗ S)
    (fun m f hf => tupleDer_mem_degreeGE _ (subst_mem_degreeGE _ hf))
    (fun m f hf => ?_) fun p => ?_) g
  · have h1 := subst_mem_degreeGE (fun _ : Fin 1 => (Ass.gen 1 : Ass K (Fin 2))) hf
    have h0 : (Ass.gen 0 : Ass K (Fin 2)) ∈ degreeGE (gradedPart K (Fin 2)) 0 := by
      rw [GradedCompletion.degreeGE_zero]; exact Submodule.mem_top
    have l := GradedCompletion.mul_mem_degreeGE h0 h1
    have r := GradedCompletion.mul_mem_degreeGE h1 h0
    rw [zero_add] at l
    rw [add_zero] at r
    exact Submodule.sub_mem _ r l
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, hS]
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, subst_one,
      tupleDer_one, smul_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
  | grade1 l =>
    rw [FreeAlgebra.lift_ι_apply, subst_gen_of_coeff_nil (by simp [coeff_gen]), tupleDer_gen]
    simp [a]
  | mul p q hp hq =>
    rw [map_mul, subst_mul, tupleDer_mul, hp, hq]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, add_mul, mul_add]
    abel

omit [CharZero K] in
/-- The arrow from the first to the second strand as a series of trees. -/
theorem arrowSeries_eq_treeSeries :
    arrowSeries K = treeSeries (Pi.single 1 (Ass.gen 0) : Fin 2 → Ass K (Fin 2)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [arrowSeries, GradedCompletion.component_ofHomogeneous, component_treeSeries,
    Finset.sum_eq_single (1 : Fin 2) (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, map_zero, map_zero]) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same, GradedCompletion.component_apply, Ass.coe_gen, PowerSeries.coeff_monomial]
  split_ifs
  · rw [coe_homogeneous (by decide), treeMap_ι]
  · rw [map_zero]

/-- **Cap pull-out.** A strand passing over a capped strand commutes with the wheels on it. -/
theorem commute_crossingSeries_placeSeries_exp_wheelSum (g : Ass K (Fin 1)) :
    Commute (crossingSeries K true)
      (placeSeries K (![1] : Fin 1 → Fin 2) (by decide) (exp (wheelsOfTr (tr.mk g)))) := by
  set a : Fin 2 → Ass K (Fin 2) := Pi.single 1 (Ass.gen 0)
  have ha : ∀ k, a k ∈ lie K (Fin 2) := fun k => by
    by_cases h : k = 1
    · subst h; simp only [a, Pi.single_eq_same]; exact gen_mem_lie _
    · simp only [a, Pi.single_eq_of_ne h]; exact LieSubalgebra.zero_mem _
  have hc : crossingSeries K true = exp (treeSeries a) := by
    rw [crossingSeries, if_pos rfl, arrowSeries_eq_treeSeries]
  have hp : placeSeries K (![1] : Fin 1 → Fin 2) (by decide) (exp (wheelsOfTr (tr.mk g))) =
      exp (wheelsOfTr (tr.mk (subst (fun _ => (Ass.gen 1 : Ass K (Fin 2))) g))) := by
    refine (GradedCompletion.map_exp _ _ _).trans (congrArg exp ?_)
    exact placeSeries_wheelSum (f := (![1] : Fin 1 → Fin 2)) (by decide) fun d => by
      rw [component_subst_const_gen]
      congr 2
      funext i
      fin_cases i; rfl
  have h0 : adLeft (treeSeries a)
      (wheelsOfTr (tr.mk (subst (fun _ => (Ass.gen 1 : Ass K (Fin 2))) g))) = 0 := by
    rw [← wheelSum_tupleDer ha, tupleDer_single_subst, map_sub, tr.mk_mul_comm, sub_self,
      map_zero]
  rw [hc, hp]
  refine GradedCompletion.commute_exp_left
    (GradedCompletion.mem_degreeGE.1 (treeSeries_mem_degreeGE_one ha) 0 Nat.one_pos) ?_
  refine (GradedCompletion.commute_exp_left
    (GradedCompletion.mem_degreeGE.1 (wheelSum_mem_degreeGE_one _) 0 Nat.one_pos) ?_).symm
  rw [GradedCompletion.adLeft_apply, sub_eq_zero] at h0
  exact h0.symm

/-- Doubling the capped strand substitutes the sum of the two letters. -/
theorem cableSeries_exp_wheelSum (g : Ass K (Fin 1)) :
    cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) (exp (wheelsOfTr (tr.mk g))) =
      exp (wheelsOfTr (tr.mk (subst (fun _ => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2))) g))) := by
  refine (GradedCompletion.map_exp _ _ _).trans (congrArg exp ?_)
  refine (cableSeries_wheelSum _ g).trans ?_
  rw [show (strandSum K fun _ : Fin 2 => some (0 : Fin 1)) =
      fun _ => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)) from funext fun l => by
    fin_cases l
    simp [strandSum, Fin.sum_univ_two]]

/-- **The cap equation.** For `V = e^b e^{uD}` and `C` the exponential of the wheels of a series
in one letter `g`, the equations of a cap say that the wheels of
`b + e^D g(x + y) - g(x) - g(y)` vanish. -/
theorem isCapSeries_exp_wheelSum_iff {a : Fin 2 → Ass K (Fin 2)}
    (ha : ∀ k, a k ∈ lie K (Fin 2)) (b : tr K (Fin 2)) (g : Ass K (Fin 1)) :
    IsCapSeries (exp (wheelsOfTr b) * exp (treeSeries a)) (exp (wheelsOfTr (tr.mk g))) ↔
      wheelsOfTr
        (b + tr.mk (tanExp a (subst (fun _ => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2))) g)) -
        (tr.mk (subst (fun _ => (Ass.gen 0 : Ass K (Fin 2))) g) +
          tr.mk (subst (fun _ => (Ass.gen 1 : Ass K (Fin 2))) g))) = (0 : Series K 2) := by
  set s := subst (fun _ => (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2))) g
  set B := b + tr.mk (tanExp a s)
  set R := tr.mk (subst (fun _ => (Ass.gen 0 : Ass K (Fin 2))) g) +
    tr.mk (subst (fun _ => (Ass.gen 1 : Ass K (Fin 2))) g)
  have hl : exp (wheelsOfTr b) * exp (treeSeries a) *
      cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) (exp (wheelsOfTr (tr.mk g))) =
      exp (wheelsOfTr B) * exp (treeSeries a) := by
    rw [cableSeries_exp_wheelSum, mul_assoc, exp_treeSeries_mul_exp_wheelSum ha, ← mul_assoc,
      ← exp_wheelSum_add]
  have hpl : ∀ k : Fin 2, ∀ hk : Function.Injective (![k] : Fin 1 → Fin 2),
      placeSeries K ![k] hk (exp (wheelsOfTr (tr.mk g))) =
        exp (wheelsOfTr (tr.mk (subst (fun _ => (Ass.gen k : Ass K (Fin 2))) g))) := fun k hk => by
    refine (GradedCompletion.map_exp _ _ _).trans (congrArg exp ?_)
    exact placeSeries_wheelSum (f := (![k] : Fin 1 → Fin 2)) hk fun d => by
      rw [component_subst_const_gen]
      congr 2
      funext i
      fin_cases i; rfl
  have hr : placeSeries K (![0] : Fin 1 → Fin 2) (by decide) (exp (wheelsOfTr (tr.mk g))) *
      placeSeries K ![1] (by decide) (exp (wheelsOfTr (tr.mk g))) = exp (wheelsOfTr R) := by
    rw [hpl, hpl, ← exp_wheelSum_add]
  have hE := component_exp_treeSeries_sub_one_mem_capKilled ha
  have key : (∀ d, component (degreePart K 2) d
      (exp (wheelsOfTr B) * exp (treeSeries a) - exp (wheelsOfTr R)) ∈ capKilled K 2) ↔
      wheelsOfTr (B - R) = (0 : Series K 2) := by
    constructor
    · intro h
      refine wheelSum_eq_zero_of_exp_sub_one_mem_capKilled _ fun d => ?_
      have h1 := component_mul_mem_capKilled (exp (wheelsOfTr (-R))) h d
      have h2 := component_mul_mem_capKilled (exp (wheelsOfTr (B - R))) hE d
      rw [mul_sub, ← mul_assoc, ← exp_wheelSum_add, ← exp_wheelSum_add, neg_add_eq_sub,
        neg_add_cancel, map_zero, GradedCompletion.exp_zero, map_sub] at h1
      rw [mul_sub, mul_one, map_sub] at h2
      rw [map_sub]
      have h3 := Submodule.sub_mem _ h1 h2
      convert h3 using 1
      abel
    · intro h d
      rw [map_sub wheelsOfTr B R, sub_eq_zero] at h
      have h2 := component_mul_mem_capKilled (exp (wheelsOfTr B)) hE d
      rw [mul_sub, mul_one] at h2
      rwa [← h]
  constructor
  · intro h
    exact key.1 fun d => by rw [← hl, ← hr]; exact h.equation d
  · intro h
    exact ⟨GradedCompletion.component_zero_exp _,
      commute_crossingSeries_placeSeries_exp_wheelSum g,
      fun d => by rw [hl, hr]; exact key.2 h d⟩

end ArrowAlgebra

end WFoamB
