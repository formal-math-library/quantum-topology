import Canon.Lemmas.Tricategory.RisingLine

/-!
# A vertex beside a line

The cube with a vertex at the centre and a vertical line that passes it at a distance `¼`.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory.ProgressiveExample

/-- The first coordinate `¼` of the line. -/
def aside : I :=
  ⟨1 / 4, by norm_num, by norm_num⟩

theorem coe_aside : (aside : ℝ) = 1 / 4 := rfl

theorem aside_lt_half : aside < half := by
  rw [← Subtype.coe_lt_coe, coe_half, coe_aside]; norm_num

/-- Dimensions for the cube with a vertex at the centre and a line beside it. -/
def besideDim (q : Fin 3 → I) : ℕ :=
  if q = centre then 0 else if q 0 = aside ∧ q 1 = half then 1 else 3

theorem besideDim_le {q : Fin 3 → I} {j : ℕ} :
    besideDim q ≤ j ↔ 3 ≤ j ∨ q = centre ∨ 1 ≤ j ∧ (q 0 = aside ∧ q 1 = half) := by
  unfold besideDim
  split_ifs with h h' <;> simp [*]
  all_goals omega

theorem centre_not_line : ¬ (centre 0 = aside ∧ centre 1 = half) := fun h =>
  aside_lt_half.ne h.1.symm

theorem besideDim_eq_zero_iff {q : Fin 3 → I} : besideDim q = 0 ↔ q = centre := by
  unfold besideDim
  split_ifs with h h' <;> simp [h]

theorem besideDim_eq_one_iff {q : Fin 3 → I} :
    besideDim q = 1 ↔ q 0 = aside ∧ q 1 = half := by
  unfold besideDim
  split_ifs with h h'
  · simp only [false_iff, h]; exact centre_not_line
  · simp [h']
  · simp [h']

theorem besideDim_eq_three_iff {q : Fin 3 → I} :
    besideDim q = 3 ↔ q ≠ centre ∧ ¬ (q 0 = aside ∧ q 1 = half) := by
  unfold besideDim
  split_ifs with h h' <;> simp [*]

theorem isClosed_beside_skeleton (j : ℕ) : IsClosed {p | besideDim p ≤ j} := by
  simp only [besideDim_le]
  exact (isClosed_const (X := Fin 3 → I)).union ((isClosed_eq continuous_id continuous_const).union
    (isClosed_const.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply 1) continuous_const))))

/-- The complement of the vertex and the line is connected. -/
theorem isPreconnected_beside_bulk : IsPreconnected {q | besideDim q = 3} := by
  have h1 : half ≠ (1 : I) := fun h => by
    have := congrArg Subtype.val h; rw [coe_half] at this; norm_num at this
  have h2 : aside ≠ (1 : I) := fun h => by
    have := congrArg Subtype.val h; rw [coe_aside] at this; norm_num at this
  set A : Set (Fin 3 → I) := (fun u : Fin 3 → I => ![1, u 1, u 2]) '' univ
  set B : Set (Fin 3 → I) := (fun u : Fin 3 → I => ![u 0, 1, u 2]) '' univ
  have hA : A ⊆ {q | besideDim q = 3} := by
    rintro _ ⟨u, -, rfl⟩
    exact besideDim_eq_three_iff.2
      ⟨fun e => h1 (congrFun e 0).symm, fun e => h2 e.1.symm⟩
  have hB : B ⊆ {q | besideDim q = 3} := by
    rintro _ ⟨u, -, rfl⟩
    exact besideDim_eq_three_iff.2
      ⟨fun e => h1 (congrFun e 1).symm, fun e => h1 e.2.symm⟩
  have hAc : IsPreconnected A := isPreconnected_univ.image _
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  have hBc : IsPreconnected B := isPreconnected_univ.image _
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  set b : Fin 3 → I := ![1, 1, 0]
  have hbA : b ∈ A := ⟨b, trivial, by funext i; fin_cases i <;> rfl⟩
  have hbB : b ∈ B := ⟨b, trivial, by funext i; fin_cases i <;> rfl⟩
  refine isPreconnected_of_forall b fun q hq => ?_
  obtain ⟨hc, hl⟩ := besideDim_eq_three_iff.1 hq
  have hq' : ![q 0, q 1, q 2] = q := by funext i; fin_cases i <;> rfl
  by_cases hy : q 1 = half
  · set C : Set (Fin 3 → I) := (fun t : I => ![q 0, t, q 2]) '' Icc (q 1) 1
    refine ⟨A ∪ B ∪ C, union_subset (union_subset hA hB) ?_, .inl (.inl hbA),
      .inr ⟨q 1, ⟨le_rfl, (q 1).2.2⟩, hq'⟩, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      refine besideDim_eq_three_iff.2 ⟨fun e => hc ?_, fun e => hl ⟨e.1, hy⟩⟩
      funext i; fin_cases i
      exacts [congrFun e 0, hy, congrFun e 2]
    · refine IsPreconnected.union ![q 0, 1, q 2] (.inr ⟨q, trivial, rfl⟩)
        ⟨1, ⟨(q 1).2.2, le_rfl⟩, rfl⟩ (hAc.union b hbA hbB hBc) (isPreconnected_Icc.image _
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn)
  · set C : Set (Fin 3 → I) := (fun t : I => ![t, q 1, q 2]) '' Icc (q 0) 1
    refine ⟨A ∪ B ∪ C, union_subset (union_subset hA hB) ?_, .inl (.inl hbA),
      .inr ⟨q 0, ⟨le_rfl, (q 0).2.2⟩, hq'⟩, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      exact besideDim_eq_three_iff.2 ⟨fun e => hy (congrFun e 1), fun e => hy e.2⟩
    · refine IsPreconnected.union ![1, q 1, q 2] (.inl ⟨q, trivial, rfl⟩)
        ⟨1, ⟨(q 0).2.2, le_rfl⟩, rfl⟩ (hAc.union b hbA hbB hBc) (isPreconnected_Icc.image _
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn)

theorem dimStratum_beside (p : Fin 3 → I) :
    dimStratum besideDim p = {q | besideDim q = besideDim p} := by
  refine Subset.antisymm (connectedComponentIn_subset _ _)
    (IsPreconnected.subset_connectedComponentIn ?_ rfl Subset.rfl)
  rcases (show besideDim p = 0 ∨ besideDim p = 1 ∨ besideDim p = 3 by
    unfold besideDim; split_ifs <;> simp) with h | h | h <;> rw [h]
  · exact Set.Subsingleton.isPreconnected fun a ha b hb =>
      (besideDim_eq_zero_iff.1 ha).trans (besideDim_eq_zero_iff.1 hb).symm
  · rw [show {q | besideDim q = 1} = (fun t : I => (![aside, half, t] : Fin 3 → I)) '' univ from
      Set.ext fun q => ⟨fun hq => ⟨q 2, trivial, by
        funext i; fin_cases i
        exacts [(besideDim_eq_one_iff.1 hq).1.symm, (besideDim_eq_one_iff.1 hq).2.symm, rfl]⟩,
        by rintro ⟨t, -, rfl⟩; exact besideDim_eq_one_iff.2 ⟨rfl, rfl⟩⟩]
    exact isPreconnected_univ.image _
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  · exact isPreconnected_beside_bulk

theorem dense_beside_bulk (x : Fin 3 → I) : x ∈ closure {q | besideDim q = 3} := by
  set l : I → Fin 3 → I := fun t => ![t, x 1, x 2]
  have hl : Continuous l := continuous_pi fun i => by fin_cases i <;> simp [l] <;> fun_prop
  have hx : l (x 0) = x := by funext i; fin_cases i <;> rfl
  have hout : ∀ t : I, t ≠ aside → t ≠ half → besideDim (l t) = 3 := fun t ha hh =>
    besideDim_eq_three_iff.2 ⟨fun e => hh (congrFun e 0), fun e => ha e.1⟩
  by_cases h : x = centre
  · rw [← hx]
    refine map_mem_closure hl (s := Ioi half) ?_ fun t ht =>
      hout t (aside_lt_half.trans ht).ne' ht.out.ne'
    rw [h, closure_Ioi' (a := half) ⟨1, by
      show half < 1; rw [← Subtype.coe_lt_coe, coe_half]; norm_num⟩]
    exact self_mem_Ici
  by_cases h' : x 0 = aside ∧ x 1 = half
  · rw [← hx, h'.1]
    refine map_mem_closure hl (s := Ioo aside half) ?_ fun t ht => hout t ht.1.ne' ht.2.ne
    rw [closure_Ioo aside_lt_half.ne]
    exact left_mem_Icc.2 aside_lt_half.le
  · exact subset_closure (besideDim_eq_three_iff.2 ⟨h, h'⟩)

theorem isProgressive_besideDim : IsGraphStratification besideDim := by
  refine IsGraphStratification.intro ?dim_le ?finite_strata ?frontier ?exists_graph ?boundary
  case dim_le =>
    intro p
    unfold besideDim; split_ifs <;> omega
  case finite_strata =>
    refine ((finite_Iic 3).image fun j => {q | besideDim q = j}).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨besideDim p, by unfold besideDim; split_ifs <;> simp, (dimStratum_beside p).symm⟩
  case frontier =>
    intro p q h
    refine ⟨IsGraphStratification.dim_le_of_nonempty isClosed_beside_skeleton h, ?_⟩
    revert h
    rw [dimStratum_beside p, dimStratum_beside q]
    rintro ⟨z, hz, hzq⟩ x hx
    rcases (show besideDim q = 0 ∨ besideDim q = 1 ∨ besideDim q = 3 by
      unfold besideDim; split_ifs <;> simp) with hq | hq | hq <;> rw [hq] at hzq ⊢
    · have : besideDim z ≤ 0 :=
        closure_minimal (fun r hr => hr.out.le) (isClosed_beside_skeleton _) hzq
      exact subset_closure (hx.out.trans (hz.out.symm.trans (Nat.le_zero.1 this)))
    · have hz' : z 0 = aside ∧ z 1 = half := by
        refine closure_minimal (t := {r : Fin 3 → I | r 0 = aside ∧ r 1 = half})
          (fun r hr => besideDim_eq_one_iff.1 hr.out) ?_ hzq
        exact (isClosed_eq (continuous_apply 0) continuous_const).inter
          (isClosed_eq (continuous_apply 1) continuous_const)
      exact subset_closure (hx.out.trans (hz.out.symm.trans (besideDim_eq_one_iff.2 hz')))
    · exact dense_beside_bulk x
  case exists_graph =>
    intro p
    by_cases hc : p = centre
    · refine ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, Eventually.of_forall fun q => ?_⟩
      rw [hc, besideDim_eq_zero_iff.2 rfl, besideDim_eq_zero_iff]
      exact ⟨fun h i _ => by rw [h]; rfl, fun h => funext fun i => Subtype.ext (h i (by omega))⟩
    by_cases hl : p 0 = aside ∧ p 1 = half
    · refine ⟨fun _ => ![1 / 4, 1 / 2, 0], contDiff_const, fun _ _ _ => rfl,
        Eventually.of_forall fun q => ?_⟩
      rw [besideDim_eq_one_iff.2 hl, besideDim_eq_one_iff]
      refine ⟨fun h i hi => ?_, fun h => ⟨Subtype.ext (h 0 (by omega)),
        Subtype.ext (h 1 (by decide))⟩⟩
      fin_cases i
      exacts [congrArg Subtype.val h.1, congrArg Subtype.val h.2, absurd hi (by decide)]
    · have hp3 : besideDim p = 3 := besideDim_eq_three_iff.2 ⟨hc, hl⟩
      refine ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, ?_⟩
      rw [hp3]
      filter_upwards [(isClosed_beside_skeleton 2).isOpen_compl.mem_nhds
        (show p ∈ {r | besideDim r ≤ 2}ᶜ by simp [hp3])] with q hq
      have : ¬ besideDim q ≤ 2 := hq
      have : besideDim q ≤ 3 := by unfold besideDim; split_ifs <;> omega
      exact ⟨fun _ i hi => absurd hi (by omega), fun _ => by omega⟩
  case boundary =>
    intro p i hi
    unfold besideDim at hi
    split_ifs at hi with h h'
    · subst h; rw [show centre i = half from rfl, coe_half]; norm_num
    · fin_cases i <;> simp at hi ⊢
      all_goals simp only [h'.1, h'.2, ← Subtype.coe_lt_coe, coe_half, coe_aside]
      all_goals norm_num
    · omega

/-- The cube with a vertex at the centre and a vertical line beside it. -/
def beside : Progressive3dDiagram :=
  Progressive3dDiagram.ofDimFun besideDim isProgressive_besideDim

/-- The dimensions in `beside`. -/
theorem dimAt_beside (p : Fin 3 → I) : beside.dimAt p = besideDim p :=
  Progressive3dDiagram.dimAt_ofDimFun _ _ p

end CategoryTheory.ProgressiveExample
