import Canon.Lemmas.SurfaceSubgroups.Pocset.Complex
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CompactOpen

/-!
# The dual complex of a pocset is contractible

A point is pushed towards the base orientation by returning its displaced walls in order, the
outermost first: the displacement of a wall starts to decrease only after the total displacement
of the walls beyond it has been used up. This is a homotopy from the identity to the constant map
at the base vertex.

## Main results

* `SurfaceSubgroups.Pocset.Point.contractibleSpace`: the dual complex is contractible.
-/

universe u

open Set

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P] [IsPocset P] {o : Base P}

namespace Point

/-- The base sides at which a point is displaced are finitely many. -/
theorem finite_displaced (p : Point o) : {a | a ∈ o.carrier ∧ p.toFun a ≠ 1}.Finite := by
  refine (p.isCube.finite_free.union (p.isCube.finite_diff.image compl)).subset fun a ha => ?_
  by_cases h : p.toFun aᶜ = 1
  · exact Or.inr ⟨aᶜ, ⟨h, (o.isOrientation.mem_iff a).1 ha.1⟩, compl_compl' a⟩
  · exact Or.inl ⟨ha.1, ha.2, h⟩

open Classical in
/-- The displacement of a halfspace from the base vertex, counted on base sides only. -/
noncomputable def gap (p : Point o) (a : P) : ℝ :=
  if a ∈ o.carrier then 1 - p.toFun a else 0

omit [IsPocset P] in
/-- Displacements are nonnegative. -/
theorem gap_nonneg (p : Point o) (a : P) : 0 ≤ p.gap a := by
  unfold gap
  split_ifs <;> linarith [(p.mem_Icc a).2]

omit [IsPocset P] in
/-- Displacements are at most one. -/
theorem gap_le_one (p : Point o) (a : P) : p.gap a ≤ 1 := by
  unfold gap
  split_ifs <;> linarith [(p.mem_Icc a).1]

/-- A finite set outside which a point is not displaced. -/
noncomputable def displaced (p : Point o) : Finset P :=
  p.finite_displaced.toFinset

/-- Outside the displaced set the displacement vanishes. -/
theorem gap_eq_zero {p : Point o} {a : P} (h : a ∉ p.displaced) : p.gap a = 0 := by
  unfold gap
  split_ifs with ha
  · simp [displaced, ha] at h
    linarith
  · rfl

open Classical in
/-- The total displacement strictly above a halfspace. -/
noncomputable def above (p : Point o) (a : P) : ℝ :=
  ∑ b ∈ p.displaced, if a < b then p.gap b else 0

/-- The total displacement. -/
noncomputable def total (p : Point o) : ℝ :=
  ∑ b ∈ p.displaced, p.gap b

open Classical in
/-- The displacement above a halfspace may be summed over any larger finite set. -/
theorem above_eq_sum (p : Point o) {D : Finset P} (h : p.displaced ⊆ D) (a : P) :
    p.above a = ∑ b ∈ D, if a < b then p.gap b else 0 :=
  Finset.sum_subset h fun b _ hb => by simp [gap_eq_zero hb]

/-- The total displacement may be summed over any larger finite set. -/
theorem total_eq_sum (p : Point o) {D : Finset P} (h : p.displaced ⊆ D) :
    p.total = ∑ b ∈ D, p.gap b :=
  Finset.sum_subset h fun _ _ hb => gap_eq_zero hb

/-- The displacement above a halfspace is nonnegative. -/
theorem above_nonneg (p : Point o) (a : P) : 0 ≤ p.above a :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> simp [gap_nonneg]

/-- The displacement above a halfspace is at most the total displacement. -/
theorem above_le_total (p : Point o) (a : P) : p.above a ≤ p.total :=
  Finset.sum_le_sum fun b _ => by split_ifs <;> simp [gap_nonneg]

/-- Going up a step loses at least the displacement of that step. -/
theorem gap_add_above_le (p : Point o) {a b : P} (h : a < b) :
    p.gap b + p.above b ≤ p.above a := by
  classical
  have hD : p.displaced ⊆ insert b p.displaced := Finset.subset_insert _ _
  have hb : p.gap b = ∑ c ∈ insert b p.displaced, if c = b then p.gap c else 0 := by
    rw [Finset.sum_ite_eq' (insert b p.displaced) b]
    simp
  rw [p.above_eq_sum hD, p.above_eq_sum hD, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rcases eq_or_ne c b with rfl | hne
  · simp [h]
  · by_cases hbc : b < c
    · simp [hne, hbc, h.trans hbc]
    · simp only [hne, if_false, hbc, add_zero]
      split_ifs <;> simp [gap_nonneg]

/-- The displacement left after the time `τ`. -/
noncomputable def shiftGap (p : Point o) (τ : ℝ) (a : P) : ℝ :=
  min (p.gap a) (max 0 (p.gap a + p.above a - τ))

/-- The displacement left is nonnegative. -/
theorem shiftGap_nonneg (p : Point o) (τ : ℝ) (a : P) : 0 ≤ p.shiftGap τ a :=
  le_min (p.gap_nonneg a) (le_max_left _ _)

/-- The displacement left is at most one. -/
theorem shiftGap_le_one (p : Point o) (τ : ℝ) (a : P) : p.shiftGap τ a ≤ 1 :=
  (min_le_left _ _).trans (p.gap_le_one a)

/-- A wall that has started to return has all walls beyond it returned. -/
theorem shiftGap_eq_zero_of_lt (p : Point o) {τ : ℝ} {a b : P} (hab : a < b)
    (h : p.shiftGap τ a < p.gap a) : p.shiftGap τ b = 0 := by
  have h' : max 0 (p.gap a + p.above a - τ) < p.gap a := by
    rcases min_lt_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hle := p.gap_add_above_le hab
  have := le_max_right (0 : ℝ) (p.gap a + p.above a - τ)
  show min (p.gap b) (max 0 (p.gap b + p.above b - τ)) = 0
  rw [max_eq_left (by linarith), min_eq_right (p.gap_nonneg b)]

/-- A displaced wall has the walls below it on the base side fully displaced. -/
theorem gap_eq_one_of_lt (p : Point o) {a b : P} (ha : a ∈ o.carrier) (hab : a < b)
    (h : p.gap b ≠ 0) : p.gap a = 1 := by
  have hb : b ∈ o.carrier := o.isOrientation.up ha hab.le
  have hb' : p.toFun b ≠ 1 := fun e => h (by simp [gap, hb, e])
  have ha' : p.toFun a ≠ 1 := fun e => hb' (p.isCube.up (show a ∈ {c | p.toFun c = 1} from e) hab.le)
  suffices p.toFun aᶜ = 1 by
    rw [p.compl_eq] at this
    simp [gap, ha]
    linarith
  by_contra hc
  exact hb' (p.isCube.mem_of_le_of_ne ha' hc hab.le hab.ne)

open Classical in
/-- The values of the point pushed for the time `τ`. -/
noncomputable def shiftFun (p : Point o) (τ : ℝ) (a : P) : ℝ :=
  if a ∈ o.carrier then 1 - p.shiftGap τ a else p.shiftGap τ aᶜ

/-- The point pushed for the time `τ` towards the base vertex. -/
noncomputable def shift (p : Point o) (τ : ℝ) : Point o where
  toFun := p.shiftFun τ
  mem_Icc a := by
    unfold shiftFun
    split_ifs <;> constructor <;>
      linarith [p.shiftGap_nonneg τ a, p.shiftGap_le_one τ a, p.shiftGap_nonneg τ aᶜ,
        p.shiftGap_le_one τ aᶜ]
  compl_eq a := by
    unfold shiftFun
    by_cases ha : a ∈ o.carrier
    · simp [ha, (o.isOrientation.mem_iff a).1 ha, compl_compl']
    · simp [ha, (o.isOrientation.compl_mem_iff a).2 ha]
  isCube := by
    have hmem : ∀ c ∈ o.carrier, p.shiftFun τ c = 1 ↔ p.shiftGap τ c = 0 := fun c hc => by
      simp [shiftFun, hc]
    have hmem' : ∀ c ∈ o.carrier, p.shiftFun τ cᶜ = 1 ↔ p.shiftGap τ c = 1 := fun c hc => by
      simp [shiftFun, (o.isOrientation.mem_iff c).1 hc, compl_compl']
    have hout : ∀ c ∈ o.carrier, p.shiftGap τ c = 1 → p.toFun cᶜ = 1 := fun c hc h => by
      have : p.gap c = 1 := le_antisymm (p.gap_le_one c) (h ▸ min_le_left _ _)
      simp [gap, hc] at this
      simp [p.compl_eq, this]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a (ha : p.shiftFun τ a = 1) (ha' : p.shiftFun τ aᶜ = 1)
      rcases o.mem_or_compl_mem a with h | h
      · exact zero_ne_one (((hmem a h).1 ha).symm.trans ((hmem' a h).1 ha'))
      · have := (hmem' _ h).1 (by rwa [compl_compl'])
        exact zero_ne_one (((hmem _ h).1 ha').symm.trans this)
    · intro a b (ha : p.shiftFun τ a = 1) hab
      show p.shiftFun τ b = 1
      rcases eq_or_ne a b with rfl | hne
      · exact ha
      have hlt : a < b := lt_of_le_of_ne hab hne
      by_cases hao : a ∈ o.carrier
      · have hbo := o.isOrientation.up hao hab
        rw [hmem a hao] at ha
        rw [hmem b hbo]
        rcases eq_or_ne (p.gap b) 0 with hb | hb
        · exact le_antisymm ((min_le_left _ _).trans hb.le) (p.shiftGap_nonneg τ b)
        refine p.shiftGap_eq_zero_of_lt hlt ?_
        rw [ha, p.gap_eq_one_of_lt hao hlt hb]
        norm_num
      · have hao' := (o.isOrientation.compl_mem_iff a).2 hao
        have ha1 : p.shiftGap τ aᶜ = 1 := by simpa [shiftFun, hao] using ha
        by_cases hbo : b ∈ o.carrier
        · have hpa : p.toFun a = 1 := by simpa [compl_compl'] using hout _ hao' ha1
          have hpb : p.toFun b = 1 := p.isCube.up (show a ∈ {c | p.toFun c = 1} from hpa) hab
          rw [hmem b hbo]
          refine le_antisymm ((min_le_left _ _).trans ?_) (p.shiftGap_nonneg τ b)
          simp [gap, hbo, hpb]
        · have hbo' := (o.isOrientation.compl_mem_iff b).2 hbo
          have hlt' : bᶜ < aᶜ := lt_of_le_of_ne (compl_le_compl_iff'.2 hab)
            fun e => hne (compl_injective' e).symm
          have hga : p.gap aᶜ ≠ 0 := fun e => by
            have : p.shiftGap τ aᶜ ≤ p.gap aᶜ := min_le_left _ _
            linarith
          have hgb := p.gap_eq_one_of_lt hbo' hlt' hga
          suffices p.shiftGap τ bᶜ = 1 by simpa [shiftFun, hbo] using this
          by_contra h
          have := p.shiftGap_eq_zero_of_lt hlt'
            (lt_of_le_of_ne (min_le_left _ _) (by rw [hgb]; exact h))
          linarith
    · refine p.finite_displaced.subset fun a ha => ⟨ha.1, fun e => ha.2.1 ((hmem a ha.1).2 ?_)⟩
      exact le_antisymm ((min_le_left _ _).trans (by simp [gap, ha.1, e])) (p.shiftGap_nonneg τ a)
    · refine (p.finite_displaced.image compl).subset fun a ha => ?_
      have hao' := (o.isOrientation.compl_mem_iff a).2 ha.2
      have h1 : p.shiftGap τ aᶜ = 1 := by simpa [shiftFun, ha.2] using ha.1
      refine ⟨aᶜ, ⟨hao', fun e => ?_⟩, compl_compl' a⟩
      have := hout _ hao' h1
      rw [compl_compl'] at this
      rw [p.compl_eq, this] at e
      norm_num at e
    · intro a ha b hb hne
      have key : ∀ {c}, c ∈ free o {x | p.shiftFun τ x = 1} →
          p.shiftGap τ c ≠ 0 ∧ p.shiftGap τ c ≠ 1 := fun {c} hc =>
        ⟨fun e => hc.2.1 ((hmem c hc.1).2 e), fun e => hc.2.2 ((hmem' c hc.1).2 e)⟩
      have notlt : ∀ {c d}, c ∈ free o {x | p.shiftFun τ x = 1} →
          d ∈ free o {x | p.shiftFun τ x = 1} → ¬c < d := by
        intro c d hc hd hlt
        have hgd : p.gap d ≠ 0 := fun e => (key hd).1
          (le_antisymm ((min_le_left _ _).trans e.le) (p.shiftGap_nonneg τ d))
        exact (key hd).1 (p.shiftGap_eq_zero_of_lt hlt (lt_of_le_of_ne (min_le_left _ _)
          (by rw [p.gap_eq_one_of_lt hc.1 hlt hgd]; exact (key hc).2)))
      refine ⟨fun h => notlt ha hb (lt_of_le_of_ne h hne), o.not_le_compl ha.1 hb.1, fun h => ?_,
        fun h => notlt hb ha (lt_of_le_of_ne (compl_le_compl_iff'.1 h) hne.symm)⟩
      have hgap : ∀ {c}, c ∈ free o {x | p.shiftFun τ x = 1} → p.toFun c ≠ 1 := fun {c} hc e =>
        (key hc).1 (le_antisymm ((min_le_left _ _).trans (by simp [gap, hc.1, e]))
          (p.shiftGap_nonneg τ c))
      by_cases hc : p.toFun aᶜ = 1
      · exact hgap hb (p.isCube.up (show aᶜ ∈ {x | p.toFun x = 1} from hc) h)
      by_cases hd : p.toFun bᶜ = 1
      · exact hgap ha (p.isCube.up (show bᶜ ∈ {x | p.toFun x = 1} from hd) (compl_le_iff.1 h))
      exact (p.isCube.crosses ⟨ha.1, hgap ha, hc⟩ ⟨hb.1, hgap hb, hd⟩ hne).2.2.1 h

/-- Without pushing a point stays where it is. -/
theorem shift_zero (p : Point o) : p.shift 0 = p := by
  refine Point.ext (funext fun a => ?_)
  have h : ∀ c, p.shiftGap 0 c = p.gap c := fun c => by
    refine min_eq_left (le_max_of_le_right ?_)
    linarith [p.above_nonneg c]
  show p.shiftFun 0 a = p.toFun a
  unfold shiftFun
  split_ifs with ha
  · simp [h, gap, ha]
  · rw [h, gap, if_pos ((o.isOrientation.compl_mem_iff a).2 ha), p.compl_eq]
    ring

/-- After more than the total displacement every wall has returned. -/
theorem shiftGap_eq_zero (p : Point o) {τ : ℝ} (h : 1 + p.total ≤ τ) (a : P) :
    p.shiftGap τ a = 0 := by
  rw [shiftGap, max_eq_left, min_eq_right (p.gap_nonneg a)]
  linarith [p.above_le_total a, p.gap_le_one a]

/-- The family of pushes, on one cube, is jointly continuous. -/
theorem continuous_shift_cell {n : ℕ} (e : Cell o n) :
    Continuous fun q : CubeComplex.Cube n × unitInterval =>
      (e.point q.1).shift (q.2 * (1 + (e.point q.1).total)) := by
  classical
  have hfin : {a | a ∈ o.carrier ∧ a ∉ e.carrier}.Finite := by
    refine (e.isCube.finite_free.union (e.isCube.finite_diff.image compl)).subset fun a ha => ?_
    by_cases h : aᶜ ∈ e.carrier
    · exact Or.inr ⟨aᶜ, ⟨h, (o.isOrientation.mem_iff a).1 ha.1⟩, compl_compl' a⟩
    · exact Or.inl ⟨ha.1, ha.2, h⟩
  have hD : ∀ x, (e.point x).displaced ⊆ hfin.toFinset := fun x a ha => by
    simp only [displaced, Set.Finite.mem_toFinset] at ha ⊢
    exact ⟨ha.1, fun h => ha.2 (e.coord_of_mem x h)⟩
  have hgap : ∀ a, Continuous fun x => (e.point x).gap a := fun a => by
    unfold gap
    split_ifs
    · exact continuous_const.sub ((Point.continuous_apply a).comp e.continuous_point)
    · exact continuous_const
  have habove : ∀ a, Continuous fun x => (e.point x).above a := fun a => by
    simp_rw [fun x => (e.point x).above_eq_sum (hD x) a]
    refine continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact hgap b
    · exact continuous_const
  have htotal : Continuous fun x => (e.point x).total := by
    simp_rw [fun x => (e.point x).total_eq_sum (hD x)]
    exact continuous_finsetSum _ fun b _ => hgap b
  have hshift : ∀ a, Continuous fun q : CubeComplex.Cube n × unitInterval =>
      (e.point q.1).shiftGap (q.2 * (1 + (e.point q.1).total)) a := fun a => by
    unfold shiftGap
    exact ((hgap a).comp continuous_fst).min (continuous_const.max
      ((((hgap a).add (habove a)).comp continuous_fst).sub
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.add (htotal.comp continuous_fst)))))
  refine Point.continuous_of_bounded (fun a => ?_) hfin fun q a ha hne => ⟨ha, fun h => hne ?_⟩
  · show Continuous fun q : CubeComplex.Cube n × unitInterval =>
      (e.point q.1).shiftFun (q.2 * (1 + (e.point q.1).total)) a
    unfold shiftFun
    split_ifs
    · exact continuous_const.sub (hshift a)
    · exact hshift _
  · show shiftFun _ _ a = 1
    rw [shiftFun, if_pos ha, sub_eq_self]
    refine le_antisymm ((min_le_left _ _).trans ?_) (shiftGap_nonneg _ _ a)
    simp [gap, ha, Cell.point, e.coord_of_mem _ h]

variable (o) in
/-- The base vertex. -/
noncomputable def base : Point o :=
  (Cell.point ⟨o.carrier, Base.isCube, by
    rw [Set.ncard_eq_zero (Base.isCube (o := o)).finite_free, Set.eq_empty_iff_forall_notMem]
    exact fun a ha => ha.2.1 ha.1⟩ (fun i => i.elim0) : Point o)

/-- Pushing a point for more than its total displacement gives the base vertex. -/
theorem shift_eq_base (p : Point o) : p.shift (1 + p.total) = base o := by
  refine Cell.eq_point _ _ _ (fun a ha => ?_) fun i => i.elim0
  show p.shiftFun _ a = 1
  rw [shiftFun, if_pos ha, p.shiftGap_eq_zero le_rfl, sub_zero]

/-- The dual complex of a pocset is contractible. -/
theorem contractibleSpace : ContractibleSpace (Point o) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨base o, ?_⟩
  let G : Point o → C(unitInterval, Point o) := fun p =>
    ⟨fun t => p.shift (t * (1 + p.total)), by
      rw [← p.point_cell]
      exact (continuous_shift_cell p.cell).comp (Continuous.prodMk_right p.param)⟩
  have hG : Continuous G := Point.continuous_iff_cells.2 fun n e =>
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_shift_cell e)
  refine ⟨{ toFun := fun q => G q.2 q.1
            continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous
              ⟨G, hG⟩).comp continuous_swap
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · simp [G, shift_zero]
  · simp [G, shift_eq_base]

end Point

end SurfaceSubgroups.Pocset
