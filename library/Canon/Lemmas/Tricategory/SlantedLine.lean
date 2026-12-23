import Canon.Lemmas.Tricategory.RisingLine

/-!
# A vertex on a slanted line

The cube with one vertex at the centre of the straight line `x = z/2 + ¼`, `y = z/4 + ⅜`, which
runs from the bottom face to the top face.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory.ProgressiveExample

/-- The line, parametrised by the height. -/
def slantPoint (t : I) : Fin 3 → I :=
  ![⟨(t : ℝ) / 2 + 1 / 4, by linarith [t.2.1], by linarith [t.2.2]⟩,
    ⟨(t : ℝ) / 4 + 3 / 8, by linarith [t.2.1], by linarith [t.2.2]⟩, t]

theorem coe_slantPoint_zero (t : I) : (slantPoint t 0 : ℝ) = (t : ℝ) / 2 + 1 / 4 := rfl

theorem coe_slantPoint_one (t : I) : (slantPoint t 1 : ℝ) = (t : ℝ) / 4 + 3 / 8 := rfl

theorem continuous_slantPoint : Continuous slantPoint :=
  continuous_pi fun i => by
    fin_cases i
    exacts [Continuous.subtype_mk (by fun_prop) _, Continuous.subtype_mk (by fun_prop) _,
      continuous_id]

theorem slantPoint_half : slantPoint half = centre := by
  funext i
  fin_cases i <;> apply Subtype.ext
  · show (half : ℝ) / 2 + 1 / 4 = half
    rw [coe_half]; norm_num
  · show (half : ℝ) / 4 + 3 / 8 = half
    rw [coe_half]; norm_num
  · rfl

theorem slantPoint_zero_ne_one (t : I) : slantPoint t 0 ≠ 1 := fun h => by
  have h' : (t : ℝ) / 2 + 1 / 4 = 1 := congrArg Subtype.val h
  linarith [t.2.2]

theorem slantPoint_one_ne_one (t : I) : slantPoint t 1 ≠ 1 := fun h => by
  have h' : (t : ℝ) / 4 + 3 / 8 = 1 := congrArg Subtype.val h
  linarith [t.2.2]

/-- Dimensions for the cube with the vertex on the slanted line. -/
def slantDim (q : Fin 3 → I) : ℕ :=
  if q = centre then 0 else if q = slantPoint (q 2) then 1 else 3

theorem centre_mem_slant : centre = slantPoint (centre 2) :=
  slantPoint_half.symm

theorem slantDim_centre : slantDim centre = 0 := if_pos rfl

theorem slantDim_cases (q : Fin 3 → I) : slantDim q = 0 ∨ slantDim q = 1 ∨ slantDim q = 3 := by
  unfold slantDim; split_ifs <;> simp

theorem slantDim_eq_zero_iff {q : Fin 3 → I} : slantDim q = 0 ↔ q = centre := by
  unfold slantDim
  split_ifs with h h' <;> simp [h]

theorem slantDim_eq_one_iff {q : Fin 3 → I} :
    slantDim q = 1 ↔ q ≠ centre ∧ q = slantPoint (q 2) := by
  unfold slantDim
  split_ifs with h h'
  · simp [h]
  · exact iff_of_true rfl ⟨h, h'⟩
  · exact iff_of_false (by decide) fun e => h' e.2

theorem slantDim_eq_three_iff {q : Fin 3 → I} : slantDim q = 3 ↔ q ≠ slantPoint (q 2) := by
  unfold slantDim
  split_ifs with h h'
  · simp only [false_iff, not_not, h]; exact centre_mem_slant
  · exact iff_of_false (by decide) fun e => e h'
  · simp [h']

theorem slantDim_le {q : Fin 3 → I} {j : ℕ} :
    slantDim q ≤ j ↔ 3 ≤ j ∨ q = centre ∨ 1 ≤ j ∧ q = slantPoint (q 2) := by
  unfold slantDim
  split_ifs with h h'
  · simp [h]
  · refine ⟨fun hj => .inr (.inr ⟨hj, h'⟩), ?_⟩
    rintro (hj | hj | hj)
    exacts [by omega, absurd hj h, hj.1]
  · refine ⟨.inl, ?_⟩
    rintro (hj | hj | hj)
    exacts [hj, absurd hj h, absurd hj.2 h']

theorem isClosed_slant_skeleton (j : ℕ) : IsClosed {p | slantDim p ≤ j} := by
  simp only [slantDim_le]
  exact (isClosed_const (X := Fin 3 → I)).union ((isClosed_eq continuous_id continuous_const).union
    (isClosed_const.inter
      (isClosed_eq continuous_id (continuous_slantPoint.comp (continuous_apply 2)))))

/-- The complement of the line is connected. -/
theorem isPreconnected_slant_bulk : IsPreconnected {q | slantDim q = 3} := by
  set A : Set (Fin 3 → I) := (fun u : Fin 3 → I => ![1, u 1, u 2]) '' univ
  set B : Set (Fin 3 → I) := (fun u : Fin 3 → I => ![u 0, 1, u 2]) '' univ
  have hA : A ⊆ {q | slantDim q = 3} := by
    rintro _ ⟨u, -, rfl⟩
    exact slantDim_eq_three_iff.2 fun e => slantPoint_zero_ne_one _ (congrFun e 0).symm
  have hB : B ⊆ {q | slantDim q = 3} := by
    rintro _ ⟨u, -, rfl⟩
    exact slantDim_eq_three_iff.2 fun e => slantPoint_one_ne_one _ (congrFun e 1).symm
  have hAc : IsPreconnected A := isPreconnected_univ.image _
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  have hBc : IsPreconnected B := isPreconnected_univ.image _
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn
  set b : Fin 3 → I := ![1, 1, 0]
  have hbA : b ∈ A := ⟨b, trivial, by funext i; fin_cases i <;> rfl⟩
  have hbB : b ∈ B := ⟨b, trivial, by funext i; fin_cases i <;> rfl⟩
  refine isPreconnected_of_forall b fun q hq => ?_
  have hl := slantDim_eq_three_iff.1 hq
  have hq' : ![q 0, q 1, q 2] = q := by funext i; fin_cases i <;> rfl
  by_cases hy : q 1 = slantPoint (q 2) 1
  · set C : Set (Fin 3 → I) := (fun t : I => ![q 0, t, q 2]) '' Icc (q 1) 1
    refine ⟨A ∪ B ∪ C, union_subset (union_subset hA hB) ?_, .inl (.inl hbA),
      .inr ⟨q 1, ⟨le_rfl, (q 1).2.2⟩, hq'⟩, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      refine slantDim_eq_three_iff.2 fun e => hl ?_
      have e0 : q 0 = slantPoint (q 2) 0 := congrFun e 0
      funext i; fin_cases i
      exacts [e0, hy, rfl]
    · exact IsPreconnected.union ![q 0, 1, q 2] (.inr ⟨q, trivial, rfl⟩)
        ⟨1, ⟨(q 1).2.2, le_rfl⟩, rfl⟩ (hAc.union b hbA hbB hBc) (isPreconnected_Icc.image _
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn)
  · set C : Set (Fin 3 → I) := (fun t : I => ![t, q 1, q 2]) '' Icc (q 0) 1
    refine ⟨A ∪ B ∪ C, union_subset (union_subset hA hB) ?_, .inl (.inl hbA),
      .inr ⟨q 0, ⟨le_rfl, (q 0).2.2⟩, hq'⟩, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      exact slantDim_eq_three_iff.2 fun e => hy (congrFun e 1)
    · exact IsPreconnected.union ![1, q 1, q 2] (.inl ⟨q, trivial, rfl⟩)
        ⟨1, ⟨(q 0).2.2, le_rfl⟩, rfl⟩ (hAc.union b hbA hbB hBc) (isPreconnected_Icc.image _
          (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).continuousOn)

/-- The complement of the line is dense. -/
theorem dense_slant_bulk (x : Fin 3 → I) : x ∈ closure {q | slantDim q = 3} := by
  by_cases h : x = slantPoint (x 2)
  · set l : I → Fin 3 → I := fun t => ![t, x 1, x 2]
    have hl : Continuous l := continuous_pi fun i => by fin_cases i <;> simp [l] <;> fun_prop
    have hx : l (x 0) = x := by funext i; fin_cases i <;> rfl
    rw [← hx]
    refine map_mem_closure hl (s := Ioi (x 0)) ?_ fun t ht =>
      slantDim_eq_three_iff.2 fun e => ht.out.ne' ((congrFun e 0).trans (congrFun h 0).symm)
    have h1 : x 0 < 1 := lt_of_le_of_ne (x 0).2.2 fun e =>
      slantPoint_zero_ne_one (x 2) ((congrFun h 0).symm.trans e)
    rw [closure_Ioi' (a := x 0) ⟨1, h1⟩]
    exact self_mem_Ici
  · exact subset_closure (slantDim_eq_three_iff.2 h)

theorem slantPoint_ne_centre {t : I} (h : t ≠ half) : slantPoint t ≠ centre :=
  fun e => h (congrFun e 2)

theorem slantDim_slantPoint {t : I} (h : t ≠ half) : slantDim (slantPoint t) = 1 :=
  slantDim_eq_one_iff.2 ⟨slantPoint_ne_centre h, rfl⟩

/-- The two halves of the line. -/
theorem slant_halves_subset {p : Fin 3 → I} (hp : slantDim p = 1) :
    slantPoint '' Iio half ⊆ dimStratum slantDim p ∨
      slantPoint '' Ioi half ⊆ dimStratum slantDim p := by
  obtain ⟨hc, hl⟩ := slantDim_eq_one_iff.1 hp
  rcases lt_or_gt_of_ne (a := p 2) (b := half) fun e => hc (by rw [hl, e, slantPoint_half]) with
    h | h
  · exact .inl ((isPreconnected_Iio.image _ continuous_slantPoint.continuousOn
      ).subset_connectedComponentIn ⟨p 2, h, hl.symm⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact (slantDim_slantPoint ht.out.ne).trans hp.symm))
  · exact .inr ((isPreconnected_Ioi.image _ continuous_slantPoint.continuousOn
      ).subset_connectedComponentIn ⟨p 2, h, hl.symm⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact (slantDim_slantPoint ht.out.ne').trans hp.symm))

theorem dimStratum_slant_zero {p : Fin 3 → I} (hp : slantDim p = 0) :
    dimStratum slantDim p = {centre} := by
  refine Subset.antisymm (fun q hq => ?_) (fun q hq => ?_)
  · exact slantDim_eq_zero_iff.1 ((IsGraphStratification.dim_eq_of_mem_dimStratum hq).trans hp)
  · rw [hq.out, ← slantDim_eq_zero_iff.1 hp]
    exact IsGraphStratification.mem_dimStratum p

theorem dimStratum_slant_three {p : Fin 3 → I} (hp : slantDim p = 3) :
    dimStratum slantDim p = {q | slantDim q = 3} := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · exact (IsGraphStratification.dim_eq_of_mem_dimStratum hq).trans hp
  · exact isPreconnected_slant_bulk.subset_connectedComponentIn hp fun q hq => hq.out.trans hp.symm

/-- The centre is adherent to each stratum. -/
theorem centre_mem_closure_dimStratum (p : Fin 3 → I) :
    centre ∈ closure (dimStratum slantDim p) := by
  have h0 : 0 < half := by rw [← Subtype.coe_lt_coe, coe_half]; norm_num
  have h1 : half < 1 := by rw [← Subtype.coe_lt_coe, coe_half]; norm_num
  rcases slantDim_cases p with h | h | h
  · rw [dimStratum_slant_zero h]; exact subset_closure rfl
  · rw [← slantPoint_half]
    rcases slant_halves_subset h with hs | hs
    · refine map_mem_closure continuous_slantPoint (s := Iio half) ?_ fun t ht =>
        hs ⟨t, ht, rfl⟩
      rw [closure_Iio' (a := half) ⟨0, h0⟩]; exact self_mem_Iic
    · refine map_mem_closure continuous_slantPoint (s := Ioi half) ?_ fun t ht =>
        hs ⟨t, ht, rfl⟩
      rw [closure_Ioi' (a := half) ⟨1, h1⟩]; exact self_mem_Ici
  · rw [dimStratum_slant_three h]; exact dense_slant_bulk centre

theorem isProgressive_slantDim : IsGraphStratification slantDim := by
  refine IsGraphStratification.intro ?dim_le ?finite_strata ?frontier ?exists_graph ?boundary
  case dim_le =>
    intro p
    rcases slantDim_cases p with h | h | h <;> omega
  case finite_strata =>
    refine ((Set.toFinite ({{centre}, {q | slantDim q = 3}, dimStratum slantDim (slantPoint 0),
      dimStratum slantDim (slantPoint 1)} : Set (Set (Fin 3 → I))))).subset ?_
    rintro _ ⟨p, rfl⟩
    rcases slantDim_cases p with h | h | h
    · exact .inl (dimStratum_slant_zero h)
    · rcases slant_halves_subset h with hs | hs
      · refine .inr (.inr (.inl ?_))
        exact (IsGraphStratification.dimStratum_eq_of_mem (hs ⟨0, by
          show (0 : I) < half
          rw [← Subtype.coe_lt_coe, coe_half]; norm_num, rfl⟩)).symm
      · refine .inr (.inr (.inr ?_))
        exact (IsGraphStratification.dimStratum_eq_of_mem (hs ⟨1, by
          show half < (1 : I)
          rw [← Subtype.coe_lt_coe, coe_half]; norm_num, rfl⟩)).symm
    · exact .inr (.inl (dimStratum_slant_three h))
  case frontier =>
    intro p q hne
    refine ⟨IsGraphStratification.dim_le_of_nonempty isClosed_slant_skeleton hne, ?_⟩
    obtain ⟨z, hzp, hzq⟩ := hne
    rcases slantDim_cases q with hq | hq | hq
    · rw [dimStratum_slant_zero hq, closure_singleton] at hzq
      have hp : slantDim p = 0 := by
        rw [← IsGraphStratification.dim_eq_of_mem_dimStratum hzp, hzq.out, slantDim_centre]
      rw [dimStratum_slant_zero hp, dimStratum_slant_zero hq]
      exact subset_closure
    · rcases slantDim_cases p with hp | hp | hp
      · rw [dimStratum_slant_zero hp, singleton_subset_iff]
        exact centre_mem_closure_dimStratum q
      · have hd := IsGraphStratification.dim_eq_of_mem_dimStratum hzp
        have := IsGraphStratification.mem_dimStratum_of_mem_closure hzq
          (hd.trans (hp.trans hq.symm))
        rw [← IsGraphStratification.dimStratum_eq_of_mem hzp,
          IsGraphStratification.dimStratum_eq_of_mem this]
        exact subset_closure
      · have : slantDim z ≤ slantDim q := closure_minimal
          (fun r hr => (IsGraphStratification.dim_eq_of_mem_dimStratum hr).le)
          (isClosed_slant_skeleton _) hzq
        rw [IsGraphStratification.dim_eq_of_mem_dimStratum hzp, hp, hq] at this
        omega
    · rw [dimStratum_slant_three hq]
      exact fun x _ => dense_slant_bulk x
  case exists_graph =>
    intro p
    by_cases hc : p = centre
    · refine ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, Eventually.of_forall fun q => ?_⟩
      rw [hc, slantDim_centre, slantDim_eq_zero_iff]
      exact ⟨fun h i _ => by rw [h]; rfl, fun h => funext fun i => Subtype.ext (h i (by omega))⟩
    by_cases hl : p = slantPoint (p 2)
    · refine ⟨fun x => ![x 2 / 2 + 1 / 4, x 2 / 4 + 3 / 8, 0], ?_, fun x y hxy => ?_, ?_⟩
      · refine contDiff_pi' fun i => ?_
        fin_cases i
        exacts [((contDiff_apply ℝ ℝ 2).div_const 2).add contDiff_const,
          ((contDiff_apply ℝ ℝ 2).div_const 4).add contDiff_const, contDiff_const]
      · rw [slantDim_eq_one_iff.2 ⟨hc, hl⟩] at hxy
        dsimp only
        rw [hxy 2 (by decide)]
      · rw [slantDim_eq_one_iff.2 ⟨hc, hl⟩]
        filter_upwards [isOpen_ne.mem_nhds hc] with q hq
        rw [slantDim_eq_one_iff]
        refine ⟨fun h i hi => ?_, fun h => ⟨hq, ?_⟩⟩
        · fin_cases i
          exacts [congrArg Subtype.val (congrFun h.2 0), congrArg Subtype.val (congrFun h.2 1),
            absurd hi (by decide)]
        · funext i
          fin_cases i
          exacts [Subtype.ext (h 0 (by omega)), Subtype.ext (h 1 (by decide)), rfl]
    · have hp3 : slantDim p = 3 := slantDim_eq_three_iff.2 hl
      refine ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, ?_⟩
      rw [hp3]
      filter_upwards [(isClosed_slant_skeleton 2).isOpen_compl.mem_nhds
        (show p ∈ {r | slantDim r ≤ 2}ᶜ by simp [hp3])] with q hq
      have : ¬ slantDim q ≤ 2 := hq
      rcases slantDim_cases q with h | h | h <;>
        exact ⟨fun _ i hi => absurd hi (by omega), fun _ => by omega⟩
  case boundary =>
    intro p i hi
    rcases slantDim_cases p with h | h | h
    · rw [slantDim_eq_zero_iff.1 h, show centre i = half from rfl, coe_half]; norm_num
    · rw [h] at hi
      rw [(slantDim_eq_one_iff.1 h).2]
      have := (p 2).2
      fin_cases i
      · show (slantPoint (p 2) 0 : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [coe_slantPoint_zero]; constructor <;> linarith [this.1, this.2]
      · show (slantPoint (p 2) 1 : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [coe_slantPoint_one]; constructor <;> linarith [this.1, this.2]
      · exact absurd hi (by decide)
    · omega

/-- The cube with a vertex on a slanted line. -/
def slanted : Progressive3dDiagram :=
  Progressive3dDiagram.ofDimFun slantDim isProgressive_slantDim

/-- The dimensions in `slanted`. -/
theorem dimAt_slanted (p : Fin 3 → I) : slanted.dimAt p = slantDim p :=
  Progressive3dDiagram.dimAt_ofDimFun _ _ p

/-- The centre is adherent to all strata of `slanted`. -/
theorem centre_mem_closure_slanted (j : slanted.ι) : centre ∈ closure (slanted.stratum j) := by
  obtain ⟨_, p, rfl⟩ := j
  exact centre_mem_closure_dimStratum p

end CategoryTheory.ProgressiveExample
