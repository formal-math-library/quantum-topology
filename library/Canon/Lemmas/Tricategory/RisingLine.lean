import Canon.Lemmas.Tricategory.ProgressiveOfGraph

/-!
# Examples of progressive diagrams

The square with a straight wall, and the cube with a line rising from one vertex to the top, as
stratifications by local graphs.
-/

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace CategoryTheory.ProgressiveExample

/-- The midpoint of the unit interval. -/
def half : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The centre of the cube. -/
def centre : Fin 3 → I := fun _ => half

theorem coe_half : (half : ℝ) = 1 / 2 := rfl

/-- Dimensions for a square with the wall `x = ½`. -/
def wallDim (q : Fin 2 → I) : ℕ :=
  if q 0 = half then 1 else 2

theorem wallDim_le {q : Fin 2 → I} {j : ℕ} : wallDim q ≤ j ↔ 2 ≤ j ∨ 1 ≤ j ∧ q 0 = half := by
  unfold wallDim
  split_ifs with h <;> simp [h] <;> omega

theorem isProgressive_wallDim : IsGraphStratification wallDim := by
  refine IsLocallyProgressiveSquare.isProgressiveStratification ⟨fun p => ?_, fun j => ?_,
    fun p => ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, ?_⟩, fun p i hi => ?_⟩
  · unfold wallDim; split_ifs <;> omega
  · simp only [wallDim_le]
    exact ((isClosed_const (X := Fin 2 → I)).union
      (isClosed_const.inter (isClosed_eq (continuous_apply 0) continuous_const)))
  · by_cases hp : p 0 = half
    · have e : wallDim p = 1 := by simp [wallDim, hp]
      refine Eventually.of_forall fun q => ?_
      rw [e]
      refine ⟨fun h i hi => ?_, fun h => ?_⟩
      · fin_cases i
        · have : q 0 = half := by by_contra hne; simp [wallDim, hne] at h
          exact congrArg Subtype.val this
        · simp at hi
      · have : q 0 = half := Subtype.ext (h 0 (by decide))
        simp [wallDim, this]
    · filter_upwards [(isOpen_ne_fun (continuous_apply 0) continuous_const).mem_nhds hp] with q hq
      have hq' : q 0 ≠ half := hq
      simp [wallDim, hp, hq']
  · unfold wallDim at hi
    split_ifs at hi with hp
    · fin_cases i
      · simp only [Fin.zero_eta, hp, coe_half, mem_Ioo]; norm_num
      · simp at hi
    · simp at hi

/-- Dimensions for the cube with one vertex at the centre and a line from it straight up. -/
def risingDim (q : Fin 3 → I) : ℕ :=
  if q = centre then 0 else if q 0 = half ∧ q 1 = half ∧ half ≤ q 2 then 1 else 3

theorem risingDim_le {q : Fin 3 → I} {j : ℕ} : risingDim q ≤ j ↔
    3 ≤ j ∨ q = centre ∨ 1 ≤ j ∧ (q 0 = half ∧ q 1 = half ∧ half ≤ q 2) := by
  unfold risingDim
  split_ifs with h h' <;> simp [*] <;> omega

theorem risingDim_centre : risingDim centre = 0 := if_pos rfl

theorem risingDim_eq_one_iff {q : Fin 3 → I} :
    risingDim q = 1 ↔ q 0 = half ∧ q 1 = half ∧ half < q 2 := by
  unfold risingDim
  constructor
  · intro h
    split_ifs at h with hc hl <;> try contradiction
    exact ⟨hl.1, hl.2.1, hl.2.2.lt_of_ne fun e =>
      hc (funext fun i => by fin_cases i; exacts [hl.1, hl.2.1, e.symm])⟩
  · rintro ⟨h0, h1, h2⟩
    rw [if_neg fun e => h2.ne (congrFun e 2).symm, if_pos ⟨h0, h1, h2.le⟩]

theorem risingDim_bottom (q : Fin 3 → I) (h : q 2 < half) : risingDim q = 3 := by
  unfold risingDim
  rw [if_neg fun e => h.ne (congrFun e 2), if_neg fun e => h.not_ge e.2.2]

theorem risingDim_eq_three_iff {q : Fin 3 → I} :
    risingDim q = 3 ↔ ¬ (q 0 = half ∧ q 1 = half ∧ half ≤ q 2) := by
  unfold risingDim
  split_ifs with hc hl <;> simp [*]
  subst hc
  exact ⟨rfl, rfl, le_rfl⟩

theorem isClosed_rising_skeleton (j : ℕ) : IsClosed {p | risingDim p ≤ j} := by
  simp only [risingDim_le]
  exact (isClosed_const (X := Fin 3 → I)).union ((isClosed_eq continuous_id continuous_const).union
    (isClosed_const.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply 1) continuous_const).inter
        (isClosed_le (f := fun _ : Fin 3 → I => half) (g := fun q : Fin 3 → I => q 2)
          continuous_const (continuous_apply 2))))))

/-- The complement of the centre and the line is connected: it reaches the bottom vertically. -/
theorem isPreconnected_rising_bulk : IsPreconnected {q | risingDim q = 3} := by
  set b : Fin 3 → I := ![half, half, 0]
  have hb : risingDim b = 3 := risingDim_bottom b (by
    show (0 : I) < half
    rw [← Subtype.coe_lt_coe, coe_half]; norm_num)
  refine isPreconnected_of_forall b fun q hq => ?_
  set bottom : Set (Fin 3 → I) := (fun u : Fin 3 → I => ![u 0, u 1, 0]) '' univ
  set vert : Set (Fin 3 → I) := (fun t : I => ![q 0, q 1, t]) '' Icc 0 (q 2)
  have hq' : q = ![q 0, q 1, q 2] := by funext i; fin_cases i <;> rfl
  refine ⟨bottom ∪ vert, union_subset ?_ ?_, .inl ⟨b, trivial, ?_⟩,
    .inr ⟨q 2, ⟨(q 2).2.1, le_rfl⟩, hq'.symm⟩, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact risingDim_bottom _ (by
      show (0 : I) < half
      rw [← Subtype.coe_lt_coe, coe_half]; norm_num)
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ofPred_eq, risingDim_eq_three_iff] at hq ⊢
    exact fun h => hq ⟨h.1, h.2.1, h.2.2.trans ht.2⟩
  · funext i; fin_cases i <;> rfl
  · refine IsPreconnected.union ![q 0, q 1, 0] ⟨q, trivial, rfl⟩ ⟨0, ⟨le_rfl, (q 2).2.1⟩, rfl⟩
      (isPreconnected_univ.image _ (continuous_pi fun i => ?_).continuousOn)
      (isPreconnected_Icc.image _ (continuous_pi fun i => ?_).continuousOn)
    all_goals fin_cases i <;> simp <;> fun_prop

theorem isPreconnected_rising_line : IsPreconnected {q | risingDim q = 1} := by
  have e : {q | risingDim q = 1} = (fun t : I => (![half, half, t] : Fin 3 → I)) '' Ioi half := by
    ext q
    rw [mem_ofPred_eq, risingDim_eq_one_iff]
    refine ⟨fun h => ⟨q 2, h.2.2, ?_⟩, ?_⟩
    · funext i; fin_cases i; exacts [h.1.symm, h.2.1.symm, rfl]
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, rfl, ht⟩
  rw [e]
  exact isPreconnected_Ioi.image _ (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop).continuousOn

theorem dimStratum_rising (p : Fin 3 → I) :
    dimStratum risingDim p = {q | risingDim q = risingDim p} := by
  refine Subset.antisymm (connectedComponentIn_subset _ _)
    (IsPreconnected.subset_connectedComponentIn ?_ rfl Subset.rfl)
  unfold risingDim
  split_ifs with h h'
  · refine Set.Subsingleton.isPreconnected fun a ha b hb => ?_
    have ha' : a = centre := by
      by_contra hne; simp only [mem_ofPred_eq, if_neg hne] at ha; split_ifs at ha
    have hb' : b = centre := by
      by_contra hne; simp only [mem_ofPred_eq, if_neg hne] at hb; split_ifs at hb
    rw [ha', hb']
  · exact isPreconnected_rising_line
  · exact isPreconnected_rising_bulk

theorem isProgressive_risingDim : IsGraphStratification risingDim := by
  refine IsGraphStratification.intro ?dim_le ?finite_strata ?frontier ?exists_graph ?boundary
  case dim_le =>
    intro p
    unfold risingDim; split_ifs <;> omega
  case finite_strata =>
    refine ((finite_Iic 3).image fun j => {q | risingDim q = j}).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨risingDim p, by unfold risingDim; split_ifs <;> simp,
      (dimStratum_rising p).symm⟩
  case frontier =>
    intro p q h
    refine ⟨IsGraphStratification.dim_le_of_nonempty isClosed_rising_skeleton h, ?_⟩
    revert h
    rw [dimStratum_rising p, dimStratum_rising q]
    rintro ⟨z, hz, hzq⟩ x hx
    have hz' : risingDim z ≤ risingDim q := closure_minimal (fun r hr => hr.out.le)
      (isClosed_rising_skeleton _) hzq
    rw [hz.out] at hz'
    rcases hz'.eq_or_lt with h | h
    · exact subset_closure (hx.out.trans h)
    have hp : risingDim p = 0 ∨ risingDim p = 1 ∧ risingDim q = 3 := by
      revert h; unfold risingDim; split_ifs <;> simp
    rcases hp with hp | ⟨hp, hq⟩
    · have ez : ∀ y, risingDim y = 0 → y = centre := fun y hy => by
        by_contra hne; simp only [risingDim, if_neg hne] at hy; split_ifs at hy
      rw [ez x (hx.out.trans hp), ← ez z (hz.out.trans hp)]
      exact hzq
    · rw [hq]
      rw [mem_ofPred_eq, hp, risingDim_eq_one_iff] at hx
      refine closure_mono (s := (fun t : I => (![t, x 1, x 2] : Fin 3 → I)) '' Ioi half) ?_
        (image_closure_subset_closure_image (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop) ⟨half, ?_, ?_⟩)
      · rintro _ ⟨t, ht, rfl⟩
        show risingDim _ = 3
        unfold risingDim
        rw [if_neg fun e => ht.out.ne' (congrFun e 0), if_neg fun e => ht.out.ne' e.1]
      · rw [closure_Ioi' ⟨1, by show half < 1; rw [← Subtype.coe_lt_coe, coe_half]; norm_num⟩]
        exact self_mem_Ici
      · funext i; fin_cases i; exacts [hx.1.symm, rfl, rfl]
  case exists_graph =>
    intro p
    refine ⟨fun _ _ => 1 / 2, contDiff_const, fun _ _ _ => rfl, ?_⟩
    by_cases hc : p = centre
    · subst hc
      rw [risingDim_centre]
      refine Eventually.of_forall fun q => ⟨fun h i _ => ?_, fun h => ?_⟩
      · have : q = centre := by
          by_contra hne; simp only [risingDim, if_neg hne] at h; split_ifs at h
        rw [this]; rfl
      · rw [show q = centre from funext fun i => Subtype.ext (h i (by omega))]
        exact risingDim_centre
    by_cases hl : p 0 = half ∧ p 1 = half ∧ half ≤ p 2
    · have hp1 : risingDim p = 1 := by simp [risingDim, hc, hl]
      rw [hp1]
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 2)).mem_nhds
        (show half < p 2 from (risingDim_eq_one_iff.1 hp1).2.2)] with q hq
      rw [risingDim_eq_one_iff]
      refine ⟨fun h i hi => ?_, fun h => ⟨Subtype.ext (h 0 (by omega)),
        Subtype.ext (h 1 (by decide)), hq⟩⟩
      fin_cases i
      exacts [congrArg Subtype.val h.1, congrArg Subtype.val h.2.1, absurd hi (by decide)]
    · have hp3 : risingDim p = 3 := by simp [risingDim, hc, hl]
      rw [hp3]
      filter_upwards [(isClosed_rising_skeleton 2).isOpen_compl.mem_nhds
        (show p ∈ {r | risingDim r ≤ 2}ᶜ by simp [hp3])] with q hq
      have : ¬ risingDim q ≤ 2 := hq
      have : risingDim q ≤ 3 := by unfold risingDim; split_ifs <;> omega
      exact ⟨fun _ i hi => absurd hi (by omega), fun _ => by omega⟩
  case boundary =>
    intro p i hi
    unfold risingDim at hi
    split_ifs at hi with h h'
    · subst h; rw [show centre i = half from rfl, coe_half]; norm_num
    · fin_cases i <;> simp at hi ⊢
      all_goals simp only [h'.1, h'.2.1, ← Subtype.coe_lt_coe, coe_half]
      all_goals norm_num
    · omega

/-- The cube with one vertex at the centre and one line from it to the top face. -/
def rising : Progressive3dDiagram :=
  Progressive3dDiagram.ofDimFun risingDim isProgressive_risingDim

/-- The dimensions in `rising`. -/
theorem dimAt_rising (p : Fin 3 → I) : rising.dimAt p = risingDim p :=
  Progressive3dDiagram.dimAt_ofDimFun _ _ p

/-- The centre is adherent to all three strata of `rising`. -/
theorem centre_mem_closure_stratum (j : rising.ι) : centre ∈ closure (rising.stratum j) := by
  obtain ⟨x, p, hx⟩ := j
  subst hx
  show centre ∈ closure (dimStratum risingDim p)
  rw [dimStratum_rising]
  have hR : risingDim p = 0 ∨ risingDim p = 1 ∨ risingDim p = 3 := by
    unfold risingDim; split_ifs <;> simp
  set l : I → Fin 3 → I := fun t => ![half, half, t]
  have hl : Continuous l := continuous_pi fun i => by fin_cases i <;> simp [l] <;> fun_prop
  have hc : l half = centre := by funext i; fin_cases i <;> rfl
  rcases hR with h | h | h <;> rw [h]
  · exact subset_closure risingDim_centre
  · rw [← hc]
    refine map_mem_closure hl (s := Ioi half) ?_ fun t ht => ?_
    · rw [closure_Ioi' (a := half) ⟨1, by
        show half < 1; rw [← Subtype.coe_lt_coe, coe_half]; norm_num⟩]
      exact self_mem_Ici
    · exact risingDim_eq_one_iff.2 ⟨rfl, rfl, ht⟩
  · rw [← hc]
    refine map_mem_closure hl (s := Iio half) ?_ fun t ht => risingDim_bottom _ ht
    rw [closure_Iio' (a := half) ⟨0, by
      show 0 < half; rw [← Subtype.coe_lt_coe, coe_half]; norm_num⟩]
    exact self_mem_Iic

end CategoryTheory.ProgressiveExample
