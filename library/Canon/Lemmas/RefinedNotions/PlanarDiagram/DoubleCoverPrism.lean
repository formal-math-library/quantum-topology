/-
The connected double cover of the prism over the punctured plane as sheet data.
-/
import Canon.Lemmas.RefinedNotions.PlanarDiagram.DoubleCover

/-!
# The double cover of the prism over the punctured plane

The double cover of the punctured plane (`RefinedNotions.DoubleCover`), constant in time: its sheets
change places around the axis.

## Main definitions

* `RefinedNotions.DoubleCover.chart3`: the prisms over the two slit planes.
* `RefinedNotions.DoubleCover.sheetData3D`: the sheet data of the double cover.
* `RefinedNotions.DoubleCover.foam`: the chambering foam without vertices, edges or faces.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.DoubleCover

/-- The graphic over the punctured plane without sheets, arcs or points. -/
def graphic3 : Graphic3D plane where
  Sheet := Empty
  sheet := fun s => s.elim
  sheetIndex := fun s => s.elim
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => graphic
  subset := by simp
  sheet_isPreconnected := fun s => s.elim
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun s => s.elim
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun s => s.elim
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s => s.elim
  transverse_branch := fun _ _ _ hg => hg.2.2.choose.elim
  transverse_arc := fun s => s.elim
  no_quadruple := fun _ _ hg => (hg 0).2.2.choose.elim
  finite_events := finite_empty.subset fun _ ⟨_, _, hg, _⟩ => hg.2.2.choose.elim
  transverse_triple := fun _ _ hg => (hg 0).2.2.choose.elim
  nondegenerate_inversion := fun _ _ _ hg => hg.2.2.choose.elim
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun _ _ => by simp [Graphic2D.foldLocus, graphic]
  ends_morse := fun _ _ => by simp [Graphic2D.morseLocus, graphic]
  ends_cusp := fun _ _ => by simp [Graphic2D.cuspLocus, graphic]

theorem locus_graphic3 : graphic3.locus = ∅ := by
  simp [Graphic3D.locus, graphic3]

theorem crossing_graphic3 (n : ℕ) (hn : n ≠ 0) : graphic3.crossing n = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hg, _⟩ => (hg ⟨0, hn.bot_lt⟩).2.2.choose.elim

theorem kindIn_graphic3 (V : Set (Fin 3 → ℝ)) : graphic3.kindIn V = .folds 0 := by
  have hs : ¬ ∃ (s : graphic3.Sheet) (a : graphic3.Arc),
      (V ∩ graphic3.arc a ∩ graphic3.sheet s).Nonempty := fun ⟨s, _⟩ => s.elim
  unfold Graphic3D.kindIn
  rw [if_neg fun ⟨p, _⟩ => (Finset.notMem_empty _ p.2).elim, if_neg fun ⟨s, _⟩ => s.elim,
    if_neg (not_or.2 ⟨fun ⟨a, _⟩ => a.elim, fun ⟨p, _⟩ => (Finset.notMem_empty _ p.2).elim⟩),
    crossing_graphic3 3 (by norm_num), crossing_graphic3 2 (by norm_num), locus_graphic3,
    inter_empty, if_neg Set.not_nonempty_empty, if_neg (not_or.2 ⟨Set.not_nonempty_empty, hs⟩),
    if_neg Set.not_nonempty_empty]

theorem chamberingEvents_empty : chamberingEvents graphic3 (fun _ => ∅) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
  · exact Finset.notMem_empty p hp
  · rcases hp with ⟨g, hg, -⟩ | ⟨s, -⟩ | ⟨g, g', hg, -⟩
    exacts [(hg 0).2.2.choose.elim, s.elim, hg.2.2.choose.elim]
  · exact hp
  · exact hp.1.1
  · exact hp.elim (fun h => h.1) fun h => h.1.1.1
  · exact hp.1
  · obtain ⟨s, -⟩ := mem_iUnion.1 hp
    exact s.elim

/-- The chambering foam without vertices, edges or faces. -/
def foam : ChamberingFoam graphic3 where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_add_two := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_face := empty_disjoint _
  disjoint_crossing := fun _ hp => hp.elim
  transverse_edge := fun _ _ hp => hp.1.1.elim
  transverse_arc := fun _ _ hp => hp.1.1.elim
  transverse_sheet := fun _ _ hp => hp.1.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  face_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex_boundary := empty_disjoint _
  transverse_edge_side := fun _ hp => hp.1.1.elim
  transverse_edge_end := fun _ hp => hp.1.1.elim
  transverse_face_side := fun _ hp => hp.1.1.elim
  transverse_face_end := fun _ hp => hp.1.1.elim
  foamSideEvents_subset := fun _ hp => (hp.elim (fun h => h.1) fun h => h.1.1.1).elim
  locallyFinite_events := fun x => ⟨univ, Filter.univ_mem, by simp [chamberingEvents_empty]⟩
  slice := fun t _ _ => ⟨graphic, by simp [graphic, graphic3], by simp [graphic, graphic3],
    chambering, fun j => by simp [chambering]⟩
  ck4 := fun _ ⟨_, _, e, _, _⟩ => (e.symm (Stratified.ConeProduct.origin _)).2.2.elim
  cp := fun _ ⟨_, _, e, _, _⟩ => (e.symm (Stratified.ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty

/-- The prism over a slit plane. -/
def chart3 (i : Bool) : Set (Fin 3 → ℝ) := prism (chart i) (Icc 0 1)

/-- The point `centre i` at the time `0`. -/
def centre3 (i : Bool) : Fin 3 → ℝ := ![centre i 0, centre i 1, 0]

theorem centre3_mem (i : Bool) : centre3 i ∈ chart3 i := ⟨centre_mem i, left_mem_Icc.2 zero_le_one⟩

theorem starConvex_chart3 (i : Bool) : StarConvex ℝ (centre3 i) (chart3 i) :=
  fun _ hy _ _ ha hb hab => ⟨starConvex_chart i hy.1 ha hb hab,
    convex_Icc 0 1 (left_mem_Icc.2 zero_le_one) hy.2 ha hb hab⟩

theorem isPreconnected_chart3 (i : Bool) : IsPreconnected (chart3 i) :=
  ((starConvex_chart3 i).isPathConnected (centre3_mem i)).isConnected.isPreconnected

theorem isConnected_prism : IsConnected (prism plane (Icc 0 1)) := by
  have h : IsConnected ((fun q : (Fin 2 → ℝ) × ℝ => ![q.1 0, q.1 1, q.2]) '' plane ×ˢ Icc 0 1) :=
    (isConnected_plane.prod (isConnected_Icc zero_le_one)).image _ (by fun_prop)
  convert h
  ext y
  refine ⟨fun hy => ⟨(![y 0, y 1], y 2), ⟨hy.1, hy.2⟩, by ext i; fin_cases i <;> rfl⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact ⟨by convert hq.1 using 1; ext i; fin_cases i <;> rfl, hq.2⟩

/-- The point of the plane below a point of the prism. -/
def shadow (y : Fin 3 → ℝ) : Fin 2 → ℝ := ![y 0, y 1]

theorem continuous_shadow : Continuous shadow :=
  (continuous_apply 0).matrixVecCons ((continuous_apply 1).matrixVecCons continuous_const)

theorem continuous_flips3 (i j : Bool) :
    Continuous fun y : ↥((chart3 i ∩ chart3 j) \ graphic3.locus) => flips true i j (shadow y) := by
  have h : ∀ y : ↥((chart3 i ∩ chart3 j) \ graphic3.locus),
      shadow y ∈ (chart i ∩ chart j) \ graphic.locus := fun y =>
    ⟨⟨y.2.1.1.1, y.2.1.2.1⟩, by
      rw [locus_graphic]
      exact notMem_empty _⟩
  exact (continuous_flips true i j).comp
    ((continuous_shadow.comp continuous_subtype_val).subtype_mk h)

/-- The sheet data of the double cover of the prism. -/
def sheetData3 : SheetData graphic3.locus graphic3.kindIn chart3 :=
  have (i : Bool) : PreconnectedSpace ↥(chart3 i \ graphic3.locus) :=
    Subtype.preconnectedSpace (by
      rw [locus_graphic3, sdiff_empty]
      exact isPreconnected_chart3 i)
  { loc := fun _ => .folds sheets
    kind_loc := fun _ => (kindIn_graphic3 _).symm
    region := fun i =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => .mk ⟨centre3 i, centre3_mem i, by
          rw [locus_graphic3]
          exact notMem_empty _⟩
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun k => k.elim0 }
    glue := fun i j c => Equiv.sumCongr
      (cond ((continuous_flips3 i j).connectedComponentsLift c) swap (Equiv.refl Bool))
      (Equiv.refl _)
    cocycle := fun i j k y _ => Equiv.ext fun x => by
      rcases x with b | t
      · show Sum.inl ((cond (flips true j k (shadow y)) swap (Equiv.refl Bool))
          ((cond (flips true i j (shadow y)) swap (Equiv.refl Bool)) b)) =
            Sum.inl ((cond (flips true i k (shadow y)) swap (Equiv.refl Bool)) b)
        unfold flips
        cases i <;> cases j <;> cases k <;> cases decide (shadow y 1 < 0) <;> cases b <;> rfl
      · exact t.1.1.elim0 }

/-- The sheet data of the double cover of the prism, with the prisms over the slit planes as normal
coordinate neighbourhoods. -/
def sheetData3D : SheetData3D graphic3 chart3 :=
  { toSheetData := sheetData3
    isOpen := fun i => ⟨{y | shadow y ∈ chart i}, (isOpen_chart i).preimage continuous_shadow,
      ext fun y => ⟨fun hy => ⟨hy.1, iUnion_chart ▸ mem_iUnion.2 ⟨i, hy.1⟩, hy.2⟩,
        fun hy => ⟨hy.1, hy.2.2⟩⟩⟩
    iUnion_eq := by
      ext y
      rw [mem_iUnion]
      exact exists_and_right.trans (and_congr_left' (iUnion_chart ▸ mem_iUnion.symm))
    no_quintuple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    quadruple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    triple := fun e => absurd (Fintype.card_le_of_embedding e) (by simp)
    double := fun i j _ => by simp [graphic3]
    contractible := fun i => (starConvex_chart3 i).contractibleSpace ⟨_, centre3_mem i⟩
    model := fun i => ⟨[], by rw [kindIn_graphic3]; rfl, centre3 i, centre3_mem i,
      fun y => y - centre3 i, by
        rw [kindIn_graphic3]
        exact
          { contDiffOn := ⟨univ, univ_mem, (contDiff_id.sub contDiff_const).contDiffOn⟩
            hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, (hasFDerivAt_id _).sub_const _⟩
            comp_two := fun _ _ h => congrArg (· - _) h
            comp_one := fun _ _ h _ => congrArg (· - _) h
            pos := fun k => by
              rw [fderiv_sub_const, fderiv_fun_id]
              simp },
      sub_self _, (contDiff_id.sub contDiff_const).contDiffOn, sub_left_injective.injOn,
      by simp [locus_graphic3], fun _ => by simp [graphic3]⟩
    arcs := { wall := fun _ a => Empty.elim a, lower_side := fun _ a => Empty.elim a,
              upper_side := fun _ a => Empty.elim a, glue_incl := fun _ _ a => Empty.elim a
              wall_injOn := fun _ x => x.1.elim }
    middle := fun _ s => Empty.elim s }

/-- The two sheets cannot be named over the whole prism: no set `A` has bijections onto the sheets
over the pieces of the prism in the two charts that the gluing respects. -/
theorem not_exists_names3
    (h : ∀ i, prism plane (Icc 0 1) ∩ chart3 i ⊆ chart3 i \ graphic3.locus) :
    ¬ ∃ (A : Type) (φ : ∀ i (c : ConnectedComponents ↥(prism plane (Icc 0 1) ∩ chart3 i)), A ≃
      (sheetData3D.loc i).Sheets (sheetData3D.region i (componentsIncl (h i) c))),
      ∀ i j y (hi : y ∈ prism plane (Icc 0 1) ∩ chart3 i)
        (hj : y ∈ prism plane (Icc 0 1) ∩ chart3 j),
        (φ i (.mk ⟨y, hi⟩)).trans (sheetData3D.glue i j (.mk ⟨y, ⟨hi.2, hj.2⟩, (h i hi).2⟩)) =
          φ j (.mk ⟨y, hj⟩) := by
  rintro ⟨A, φ, hφ⟩
  have hs : ∀ i, PreconnectedSpace ↥(prism plane (Icc 0 1) ∩ chart3 i) := fun i =>
    isPreconnected_iff_preconnectedSpace.1 <| by
      have h' : chart3 i ⊆ prism plane (Icc 0 1) := fun y hy =>
        ⟨iUnion_chart ▸ mem_iUnion.2 ⟨i, hy.1⟩, hy.2⟩
      rw [inter_eq_right.2 h']
      exact isPreconnected_chart3 i
  have hc : ∀ i c c' a, (φ i c a : sheets.Region Fin.elim0) = φ i c' a := fun i c c' a => by
    have := hs i
    obtain rfl := Subsingleton.elim c c'
    rfl
  have hm : ∀ t : ℝ, t ≠ 0 → ∀ i, ![0, t, 0] ∈ prism plane (Icc 0 1) ∩ chart3 i := fun t ht i =>
    ⟨⟨fun h0 => ht (congrFun h0 1), left_mem_Icc.2 zero_le_one⟩, Or.inl ht,
      left_mem_Icc.2 zero_le_one⟩
  have hu := hφ false true ![0, 1, 0] (hm 1 one_ne_zero false) (hm 1 one_ne_zero true)
  have hl := hφ false true ![0, -1, 0] (hm (-1) (by norm_num) false) (hm (-1) (by norm_num) true)
  let c : ConnectedComponents ↥(prism plane (Icc 0 1) ∩ chart3 false) :=
    .mk ⟨_, hm 1 one_ne_zero false⟩
  let a : A := (φ false c).symm (Sum.inl true : sheets.Region Fin.elim0)
  have ha : ∀ c', (φ false c' a : sheets.Region Fin.elim0) = Sum.inl true := fun c' =>
    (hc false c' c a).trans ((φ false c).apply_symm_apply _)
  have hu' : (φ true (.mk ⟨_, hm 1 one_ne_zero true⟩) a : sheets.Region Fin.elim0) =
      Sum.inl ((cond (flips true false true ![0, 1]) swap (Equiv.refl Bool)) true) :=
    (Equiv.congr_fun hu a).symm.trans (congrArg (sheetData3D.glue false true _) (ha _))
  have hl' : (φ true (.mk ⟨_, hm (-1) (by norm_num) true⟩) a : sheets.Region Fin.elim0) =
      Sum.inl ((cond (flips true false true ![0, -1]) swap (Equiv.refl Bool)) true) :=
    (Equiv.congr_fun hl a).symm.trans (congrArg (sheetData3D.glue false true _) (ha _))
  have h' := hu'.symm.trans ((hc true (.mk ⟨_, hm 1 one_ne_zero true⟩)
    (.mk ⟨_, hm (-1) (by norm_num) true⟩) a).trans hl')
  rw [show flips true false true ![0, 1] = false from decide_eq_false (by simp),
    show flips true false true ![0, -1] = true from decide_eq_true (by simp)] at h'
  exact Bool.noConfusion (Sum.inl.inj h' : true = false)

end RefinedNotions.DoubleCover

end
