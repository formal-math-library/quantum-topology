/-
The double covers of the punctured plane as sheet data.
-/
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Geometry.Manifold.GenericMap.Chambering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The double covers of the punctured plane

The plane without the origin is covered by two slit planes, and two sheets lie over each of them.
Over the upper half plane the two charts name the sheets in the same way.  If they do so over the
lower half plane too, this is the trivial double cover.  If they name them there in opposite ways, a
loop around the origin exchanges the two sheets, and they do not form one set over the punctured
plane.

## Main definitions

* `RefinedNotions.DoubleCover.plane`: the punctured plane.
* `RefinedNotions.DoubleCover.chart`: the two slit planes.
* `RefinedNotions.DoubleCover.sheetData2D`: the sheet data of the two double covers.
* `RefinedNotions.DoubleCover.chambering`: the chambering graph without vertices or edges.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.DoubleCover

/-- The plane without the origin. -/
def plane : Set (Fin 2 → ℝ) := {0}ᶜ

/-- The point `±1` on the horizontal axis, in the chart `i`. -/
def centre (i : Bool) : Fin 2 → ℝ := ![cond i (-1) 1, 0]

/-- The plane slit along the half of the horizontal axis that does not contain `centre i`. -/
def chart (i : Bool) : Set (Fin 2 → ℝ) := {y | y 1 ≠ 0 ∨ 0 < centre i 0 * y 0}

theorem centre_mem (i : Bool) : centre i ∈ chart i := by
  cases i <;> exact Or.inr (by norm_num [centre])

/-- A slit plane is star shaped. -/
theorem starConvex_chart (i : Bool) : StarConvex ℝ (centre i) (chart i) := by
  rintro y hy a b ha hb hab
  have h1 : (a • centre i + b • y) 1 = b * y 1 := by simp [centre]
  have h0 : centre i 0 * (a • centre i + b • y) 0 = a + b * (centre i 0 * y 0) := by
    cases i <;> simp [centre, add_comm]
  rcases hb.eq_or_lt with rfl | hb
  · refine Or.inr ?_
    rw [h0]
    linarith
  · rcases hy with hy | hy
    · refine Or.inl ?_
      rw [h1]
      exact mul_ne_zero hb.ne' hy
    · refine Or.inr ?_
      rw [h0]
      have := mul_pos hb hy
      linarith

theorem contractibleSpace_chart (i : Bool) : ContractibleSpace ↥(chart i) :=
  (starConvex_chart i).contractibleSpace ⟨_, centre_mem i⟩

theorem isPreconnected_chart (i : Bool) : IsPreconnected (chart i) :=
  ((starConvex_chart i).isPathConnected (centre_mem i)).isConnected.isPreconnected

theorem isOpen_chart (i : Bool) : IsOpen (chart i) :=
  (isOpen_ne_fun (continuous_apply 1) continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0)))

theorem isConnected_plane : IsConnected plane :=
  isConnected_compl_singleton_of_one_lt_rank (by simp) 0

theorem iUnion_chart : ⋃ i, chart i = plane := by
  ext y
  simp only [mem_iUnion, Bool.exists_bool, plane, mem_compl_iff, mem_singleton_iff, chart,
    mem_ofPred_eq, centre, cond_false, cond_true, Matrix.cons_val_zero, one_mul, neg_mul,
    Left.neg_pos_iff]
  constructor
  · rintro ((h | h) | (h | h)) rfl
    exacts [h rfl, lt_irrefl _ h, h rfl, lt_irrefl _ h]
  · intro h
    by_cases h1 : y 1 = 0
    · rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
      · exact Or.inr (Or.inr h0)
      · exact absurd (funext fun i => by fin_cases i; exacts [h0, h1]) h
      · exact Or.inl (Or.inr h0)
    · exact Or.inl (Or.inl h1)

/-- Two different slit planes meet off the horizontal axis. -/
theorem apply_one_ne_zero {i j : Bool} (hij : i ≠ j) {y : Fin 2 → ℝ} (hi : y ∈ chart i)
    (hj : y ∈ chart j) : y 1 ≠ 0 := by
  rcases hi with hi | hi
  · exact hi
  · rcases hj with hj | hj
    · exact hj
    · cases i <;> cases j
      · exact absurd rfl hij
      · simp only [centre, cond_false, cond_true, Matrix.cons_val_zero] at hi hj
        linarith
      · simp only [centre, cond_false, cond_true, Matrix.cons_val_zero] at hi hj
        linarith
      · exact absurd rfl hij

/-- The graphic of the punctured plane without curves or points. -/
def graphic : Graphic2D plane where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

theorem locus_graphic : graphic.locus = ∅ := by
  simp [Graphic2D.locus, graphic]

theorem notMem_locus (y : Fin 2 → ℝ) : y ∉ graphic.locus := by
  rw [locus_graphic]
  exact notMem_empty y

theorem kindIn_graphic (V : Set (Fin 2 → ℝ)) : graphic.kindIn V = .folds 0 := by
  rw [Graphic2D.kindIn, locus_graphic]
  simp [graphic]

/-- The chambering graph without vertices or edges. -/
def chambering : ChamberingGraph graphic where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_succ := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_crossing := fun _ _ _ => empty_disjoint _
  transverse := fun _ _ hp => hp.1.1.elim
  disjoint_vertex_frontier := empty_disjoint _
  transverse_frontier := fun _ hp => hp.1.1.elim
  trivalent := fun _ ⟨_, _, e, _, _⟩ => (e.symm (Stratified.ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty

/-- The two sheets of a chart, with no fold. -/
def sheets : FoldsSheetData 0 := { S := Bool, T := Fin.elim0, card_T := fun k => k.elim0 }

/-- At the point `y` the charts `i` and `j` name the two sheets in opposite ways.  For the trivial
double cover (`turn = false`) this is never so, else if the charts are different and `y` lies below
the horizontal axis. -/
def flips (turn i j : Bool) (y : Fin 2 → ℝ) : Bool := turn && xor i j && decide (y 1 < 0)

theorem continuous_flips (turn i j : Bool) :
    Continuous fun y : ↥((chart i ∩ chart j) \ graphic.locus) => flips turn i j y := by
  by_cases hij : i = j
  · subst hij
    simpa [flips] using continuous_const
  · refine continuous_iff_continuousAt.2 fun y => ?_
    have hy := apply_one_ne_zero hij y.2.1.1 y.2.1.2
    have hc : Continuous fun z : ↥((chart i ∩ chart j) \ graphic.locus) => (z : Fin 2 → ℝ) 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    refine (continuousAt_const (y := flips turn i j y)).congr ?_
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [hc.continuousAt.eventually_lt_const h] with z hz
      simp [flips, h, hz]
    · filter_upwards [hc.continuousAt.eventually_const_lt h] with z hz
      simp [flips, h.not_gt, hz.not_gt]

/-- The exchange of the two sheets. -/
def swap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The sheet data of the double covers: two sheets in each chart.  Below the horizontal axis the
gluing of the two charts exchanges them, if `turn` says so. -/
def sheetData (turn : Bool) : SheetData graphic.locus graphic.kindIn chart :=
  have (i : Bool) : PreconnectedSpace ↥(chart i \ graphic.locus) :=
    Subtype.preconnectedSpace (by
      rw [locus_graphic, sdiff_empty]
      exact isPreconnected_chart i)
  { loc := fun _ => .folds sheets
    kind_loc := fun _ => (kindIn_graphic _).symm
    region := fun i =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => .mk ⟨centre i, centre_mem i, by
          rw [locus_graphic]
          exact notMem_empty _⟩
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun k => k.elim0 }
    glue := fun i j c => Equiv.sumCongr
      (cond ((continuous_flips turn i j).connectedComponentsLift c) swap (Equiv.refl Bool))
      (Equiv.refl _)
    cocycle := fun i j k y _ => Equiv.ext fun x => by
      rcases x with b | t
      · show Sum.inl ((cond (flips turn j k y) swap (Equiv.refl Bool))
          ((cond (flips turn i j y) swap (Equiv.refl Bool)) b)) =
            Sum.inl ((cond (flips turn i k y) swap (Equiv.refl Bool)) b)
        unfold flips
        cases turn <;> cases i <;> cases j <;> cases k <;> cases decide (y 1 < 0) <;> cases b <;>
          rfl
      · exact t.1.1.elim0 }

/-- The sheet data of the double covers, the slit planes being normal coordinate neighbourhoods. -/
def sheetData2D (turn : Bool) : SheetData2D graphic chart :=
  { toSheetData := sheetData turn
    isOpen := fun i => ⟨chart i, isOpen_chart i, by
      rw [eq_comm, inter_eq_left, ← iUnion_chart]
      exact subset_iUnion _ _⟩
    iUnion_eq := iUnion_chart
    no_quadruple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    triple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    double := fun i j _ => ⟨by simp [graphic], by
      rw [locus_graphic, inter_empty]
      exact isPreconnected_empty, fun c => c.elim⟩
    contractible := contractibleSpace_chart
    model := fun i => ⟨[], by rw [kindIn_graphic]; rfl, ![centre i 0, centre i 1, 0],
      ⟨centre_mem i, mem_univ _⟩, fun y => y - ![centre i 0, centre i 1, 0],
      { contDiffOn := ⟨univ, univ_mem, (contDiff_id.sub contDiff_const).contDiffOn⟩
        hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, (hasFDerivAt_id _).sub_const _⟩
        comp_two := fun _ _ h => congrArg (· - _) h
        comp_one := fun _ _ h _ => congrArg (· - _) h
        pos := fun k => by
          rw [fderiv_sub_const, fderiv_fun_id]
          simp },
      sub_self _, (contDiff_id.sub contDiff_const).contDiffOn, sub_left_injective.injOn,
      by simp [locus_graphic, prism], fun _ => by simp [Graphic2D.foldLocus, graphic, prism]⟩
    arcs := { wall := fun _ a => Empty.elim a, lower_side := fun _ a => Empty.elim a,
              upper_side := fun _ a => Empty.elim a, glue_incl := fun _ _ a => Empty.elim a
              wall_injOn := fun _ x => x.1.elim } }

/-- The two sheets of the connected double cover cannot be named over the whole punctured plane: no
set `A` has bijections onto the sheets over the pieces of the punctured plane in the two charts that
the gluing respects. -/
theorem not_exists_names (h : ∀ i, plane ∩ chart i ⊆ chart i \ graphic.locus) :
    ¬ ∃ (A : Type) (φ : ∀ i (c : ConnectedComponents ↥(plane ∩ chart i)), A ≃
      ((sheetData2D true).loc i).Sheets ((sheetData2D true).region i (componentsIncl (h i) c))),
      ∀ i j y (hi : y ∈ plane ∩ chart i) (hj : y ∈ plane ∩ chart j),
        (φ i (.mk ⟨y, hi⟩)).trans
          ((sheetData2D true).glue i j (.mk ⟨y, ⟨hi.2, hj.2⟩, (h i hi).2⟩)) =
          φ j (.mk ⟨y, hj⟩) := by
  rintro ⟨A, φ, hφ⟩
  have hs : ∀ i, PreconnectedSpace ↥(plane ∩ chart i) := fun i =>
    isPreconnected_iff_preconnectedSpace.1 <| by
      rw [inter_eq_right.2 (iUnion_chart ▸ subset_iUnion chart i)]
      exact isPreconnected_chart i
  have hc : ∀ i c c' a, (φ i c a : sheets.Region Fin.elim0) = φ i c' a := fun i c c' a => by
    have := hs i
    obtain rfl := Subsingleton.elim c c'
    rfl
  have hm : ∀ t : ℝ, t ≠ 0 → ∀ i, ![0, t] ∈ plane ∩ chart i := fun t ht i =>
    ⟨fun h0 => ht (congrFun h0 1), Or.inl ht⟩
  have hu := hφ false true ![0, 1] (hm 1 one_ne_zero false) (hm 1 one_ne_zero true)
  have hl := hφ false true ![0, -1] (hm (-1) (by norm_num) false) (hm (-1) (by norm_num) true)
  let c : ConnectedComponents ↥(plane ∩ chart false) := .mk ⟨_, hm 1 one_ne_zero false⟩
  let a : A := (φ false c).symm (Sum.inl true : sheets.Region Fin.elim0)
  have ha : ∀ c', (φ false c' a : sheets.Region Fin.elim0) = Sum.inl true := fun c' =>
    (hc false c' c a).trans ((φ false c).apply_symm_apply _)
  have hu' : (φ true (.mk ⟨_, hm 1 one_ne_zero true⟩) a : sheets.Region Fin.elim0) =
      Sum.inl ((cond (flips true false true ![0, 1]) swap (Equiv.refl Bool)) true) :=
    (Equiv.congr_fun hu a).symm.trans (congrArg ((sheetData2D true).glue false true _) (ha _))
  have hl' : (φ true (.mk ⟨_, hm (-1) (by norm_num) true⟩) a : sheets.Region Fin.elim0) =
      Sum.inl ((cond (flips true false true ![0, -1]) swap (Equiv.refl Bool)) true) :=
    (Equiv.congr_fun hl a).symm.trans (congrArg ((sheetData2D true).glue false true _) (ha _))
  have h' := hu'.symm.trans ((hc true (.mk ⟨_, hm 1 one_ne_zero true⟩)
    (.mk ⟨_, hm (-1) (by norm_num) true⟩) a).trans hl')
  rw [show flips true false true ![0, 1] = false from decide_eq_false (by simp),
    show flips true false true ![0, -1] = true from decide_eq_true (by simp)] at h'
  exact Bool.noConfusion (Sum.inl.inj h' : true = false)

end RefinedNotions.DoubleCover

end
