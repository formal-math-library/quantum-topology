import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Constancy
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece

/-!
# A motion of a column follows every continuous correspondence of crossings and components

A motion of a column takes moving points of the picture back to the first time. A continuous path
of crossings goes back to crossings of the first picture, of which there are finitely many, so the
motion carries the first crossing of the path to the last. In particular, when no event takes
place, the motion says which crossing and free circle a planar isotopy piece makes of each.

## Main results

* `LinkCobordism.ColumnMotion.planeMap_eq_of_path`;
* `LinkCobordism.ColumnMotion.spaceMap_eq_of_crossingPath`,
  `LinkCobordism.ColumnMotion.spaceMap_eq_of_rimPath`: a motion follows the moving ends;
* `LinkCobordism.IsPlanarIsotopyPiece.crossingPoint_eq`,
  `LinkCobordism.IsPlanarIsotopyPiece.circleSet_eq`.
-/

noncomputable section

open Set Function

namespace Canon

/-- Two points of a link over one point of the plane lie over a crossing of each drawing. -/
theorem LinkDiagram.Drawing.exists_crossingPoint_eq {D : LinkDiagram} {L : Link}
    (V : D.Drawing L) {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image) (hy : y ∈ L.image)
    (hxy : x ≠ y) (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1)) :
    ∃ c, V.crossingPoint c = (x 0, x 1) := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
  have hcurve : ∀ i s, L.curve i (Int.fract s) = L.curve i s := fun i s => by
    have h := (L.periodic i).sub_int_mul_eq ⌊s⌋ (x := s)
    rwa [mul_one] at h
  rw [← hcurve i s] at hxy hsh ⊢
  rw [← hcurve j t] at hxy hsh
  have hne : ¬(j = i ∧ ∃ n : ℤ, Int.fract s = Int.fract t + n) := fun ⟨hji, n, hn⟩ => hxy <| by
    obtain rfl : n = 0 := by
      have hlo : ((-1 : ℤ) : ℝ) < n := by
        push_cast
        linarith [Int.fract_nonneg s, Int.fract_lt_one t]
      have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.fract_nonneg t, Int.fract_lt_one s]
      rw [Int.cast_lt] at hlo hhi
      omega
    rw [hji, show Int.fract s = Int.fract t from hn.trans (by simp)]
  obtain ⟨⟨c, b⟩, hc⟩ := (V.mem_range (i, Int.fract s)).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
    (j, Int.fract t), ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hne, hsh.symm⟩
  refine ⟨c, ?_⟩
  rw [← V.shadow_strand c b, hc]
  rfl

/-- A path in a link stays in the component where it starts. -/
theorem Link.mem_range_of_path (L : Link) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContinuousOn g (Icc a b))
    (hmem : ∀ σ ∈ Icc a b, g σ ∈ L.image) {i : Fin L.numComponents}
    (ha : g a ∈ range (L.curve i)) : g b ∈ range (L.curve i) := by
  obtain ⟨m, hm⟩ := L.exists_subset_range (isPreconnected_Icc.image g hg)
    ((nonempty_Icc.2 hab).image g) (image_subset_iff.2 hmem)
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hm ⟨a, left_mem_Icc.2 hab, rfl⟩
  rw [(L.eq_imp i m s t (hs.trans ht.symm)).1]
  exact hm ⟨b, right_mem_Icc.2 hab, rfl⟩

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

namespace ColumnMotion

variable (M : T.ColumnMotion c r c₀ ρ a b)

lemma planeMap_symm_apply (P : ℝ × ℝ) : M.planeMap.symm P = (M.planeFlow (a - b) (P, b)).1 := by
  rw [← neg_sub b a]
  rfl

lemma spaceMap_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    M.spaceMap.symm x = (M.flow (a - b) (x, b)).1 := by
  rw [← neg_sub b a]
  rfl

/-- A path of the plane that the motion takes back into a finite set goes along with it. -/
theorem planeMap_eq_of_path (hab : a ≤ b) {P : ℝ → ℝ × ℝ} (hP : ContinuousOn P (Icc a b))
    {F : Set (ℝ × ℝ)} (hF : F.Finite)
    (hback : ∀ σ ∈ Icc a b, (M.planeFlow (a - σ) (P σ, σ)).1 ∈ F) : M.planeMap (P a) = P b := by
  have hc : ContinuousOn (fun σ => (M.planeFlow (a - σ) (P σ, σ)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (M.continuous_planeFlow.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk (hP.prodMk continuousOn_id)))
  have h := isPreconnected_Icc.constant_of_mapsTo hF.isDiscrete hc hback (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)
  simp only [sub_self, M.planeFlow_zero, ← M.planeMap_symm_apply] at h
  rw [h, Homeomorph.apply_symm_apply]

/-- A path of space that the motion takes back into a finite set goes along with it. -/
theorem spaceMap_eq_of_path (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ContinuousOn x (Icc a b)) {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : F.Finite)
    (hback : ∀ σ ∈ Icc a b, (M.flow (a - σ) (x σ, σ)).1 ∈ F) : M.spaceMap (x a) = x b := by
  have hc : ContinuousOn (fun σ => (M.flow (a - σ) (x σ, σ)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (M.contDiff_flow.continuous.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk (hx.prodMk continuousOn_id)))
  have h := isPreconnected_Icc.constant_of_mapsTo hF.isDiscrete hc hback (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)
  simp only [sub_self, M.flow_zero, ← M.spaceMap_symm_apply] at h
  rw [h, Homeomorph.apply_symm_apply]

/-- A moving point of a slice is taken back to a point of the first slice. -/
theorem flow_back_mem_image (hL : T.IsSliceAt a L) (hab : a ≤ b) {x : EuclideanSpace ℝ (Fin 3)}
    {σ : ℝ} (hσ : σ ∈ Icc a b) (hx : ((x, σ) : SpaceTime) ∈ T.carrier)
    (hmov : T.IsMovingPart c r a b (x 0, x 1)) : (M.flow (a - σ) (x, σ)).1 ∈ L.image := by
  rw [← hL.1]
  show ((M.flow (a - σ) (x, σ)).1, a) ∈ T.carrier
  convert (M.orbit_mem (p := (x, σ)) hx hσ hmov (left_mem_Icc.2 hab)).1 using 1
  exact Prod.ext rfl ((M.flow_time _ _).trans (add_sub_cancel _ _)).symm

/-- Two moving points of a slice over one point of the plane are taken back to a crossing. -/
theorem planeFlow_back_mem_crossing (hL : T.IsSliceAt a L) (hab : a ≤ b) {D : LinkDiagram}
    (V : D.Drawing L) {x y : EuclideanSpace ℝ (Fin 3)} {σ : ℝ} (hσ : σ ∈ Icc a b)
    (hx : ((x, σ) : SpaceTime) ∈ T.carrier) (hy : ((y, σ) : SpaceTime) ∈ T.carrier) (hxy : x ≠ y)
    (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1)) (hmov : T.IsMovingPart c r a b (x 0, x 1)) :
    (M.planeFlow (a - σ) ((x 0, x 1), σ)).1 ∈ range V.crossingPoint := by
  have hne : (M.flow (a - σ) (x, σ)).1 ≠ (M.flow (a - σ) (y, σ)).1 := fun h => hxy <| by
    have h' : M.flow (a - σ) (x, σ) = M.flow (a - σ) (y, σ) :=
      Prod.ext h ((M.flow_time (a - σ) (x, σ)).trans (M.flow_time (a - σ) (y, σ)).symm)
    have h'' := congrArg (M.flow (-(a - σ))) h'
    simp only [← M.flow_add, neg_add_cancel, M.flow_zero, Prod.mk.injEq, and_true] at h''
    exact h''
  obtain ⟨k, hk⟩ := V.exists_crossingPoint_eq (M.flow_back_mem_image hL hab hσ hx hmov)
    (M.flow_back_mem_image hL hab hσ hy (hsh ▸ hmov)) hne
    (((M.shadowPoint_flow (a - σ) (x, σ)).trans
      (congrArg (fun P => (M.planeFlow (a - σ) (P, σ)).1) hsh)).trans
        (M.shadowPoint_flow (a - σ) (y, σ)).symm)
  exact ⟨k, hk.trans (M.shadowPoint_flow (a - σ) (x, σ))⟩

/-- A motion follows a moving path of points of the slices over which lies a second one: a path of
crossings. -/
theorem spaceMap_eq_of_crossingPath (hL : T.IsSliceAt a L) (hab : a ≤ b) {D : LinkDiagram}
    (V : D.Drawing L) {x y : ℝ → EuclideanSpace ℝ (Fin 3)} (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ σ ∈ Icc a b, ((x σ, σ) : SpaceTime) ∈ T.carrier)
    (hy : ∀ σ ∈ Icc a b, ((y σ, σ) : SpaceTime) ∈ T.carrier) (hne : ∀ σ ∈ Icc a b, x σ ≠ y σ)
    (hsh : ∀ σ ∈ Icc a b, ((x σ 0, x σ 1) : ℝ × ℝ) = (y σ 0, y σ 1))
    (hmov : ∀ σ ∈ Icc a b, T.IsMovingPart c r a b (x σ 0, x σ 1)) :
    M.spaceMap (x a) = x b := by
  set F : Set (EuclideanSpace ℝ (Fin 3)) :=
    range fun z => L.curve (V.strand z).1 (V.strand z).2
  refine M.spaceMap_eq_of_path hab hxc (F := F) (finite_range _) fun σ hσ => ?_
  obtain ⟨l, hl⟩ := M.planeFlow_back_mem_crossing hL hab V hσ (hx σ hσ) (hy σ hσ) (hne σ hσ)
    (hsh σ hσ) (hmov σ hσ)
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (M.flow_back_mem_image hL hab hσ (hx σ hσ) (hmov σ hσ))
  obtain ⟨bb, hb, n, hn⟩ := V.exists_strand_of_shadow_eq (i := i) (s := s) (x := l)
    ((congrArg (fun z => ((z 0, z 1) : ℝ × ℝ)) hs).trans
      ((M.shadowPoint_flow (a - σ) _).trans hl.symm))
  refine ⟨(l, bb), ?_⟩
  show L.curve _ _ = _
  rw [← hs, hn, ← hb]
  exact ((L.periodic _).int_mul n _).symm.trans (by simp [mul_one])

/-- A motion follows a path of points of the slices over a kept circle of its moving part. -/
theorem spaceMap_eq_of_keptPath (hL : T.IsSliceAt a L) (hab : a ≤ b) {c₁ : ℝ × ℝ} {r₁ : ℝ}
    (hkeep : ∀ u y, ((M.planeFlow u y).1 ∈ openRoundDisc c₁ r₁ ↔ y.1 ∈ openRoundDisc c₁ r₁) ∧
      ((M.planeFlow u y).1 ∈ roundDisc c₁ r₁ ↔ y.1 ∈ roundDisc c₁ r₁))
    {m : ℕ} {e : Fin m → PictureEnd} (he : L.IsRimList c₁ r₁ e)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ σ ∈ Icc a b, ((x σ, σ) : SpaceTime) ∈ T.carrier)
    (hon : ∀ σ ∈ Icc a b,
      ((x σ 0, x σ 1) : ℝ × ℝ) ∈ roundDisc c₁ r₁ ∧ (x σ 0, x σ 1) ∉ openRoundDisc c₁ r₁)
    (hout : ∀ σ ∈ Icc a b, ((x σ 0, x σ 1) : ℝ × ℝ) ∉ openRoundDisc c r) :
    M.spaceMap (x a) = x b := by
  refine M.spaceMap_eq_of_path hab hxc (F := range fun j => (e j).1) (finite_range _) fun σ hσ => ?_
  obtain ⟨i, s, hs⟩ :=
    mem_iUnion.1 (M.flow_back_mem_image hL hab hσ (hx σ hσ) (.inl (hout σ hσ)))
  rw [← hs]
  refine he.2.1 i s ?_
  have h : L.shadow i s ∈ roundDisc c₁ r₁ ∧ L.shadow i s ∉ openRoundDisc c₁ r₁ := by
    rw [show L.shadow i s = _ from (congrArg (fun z => ((z 0, z 1) : ℝ × ℝ)) hs).trans
        (M.shadowPoint_flow (a - σ) _), (hkeep _ _).2, (hkeep _ _).1]
    exact hon σ hσ
  exact le_antisymm h.1 (not_lt.1 h.2)

/-- A motion follows a path of points of the slices over the rim of its disc. -/
theorem spaceMap_eq_of_rimPath (hL : T.IsSliceAt a L) (hab : a ≤ b) {m : ℕ}
    {e : Fin m → PictureEnd} (he : L.IsRimList c r e) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hxc : ContinuousOn x (Icc a b)) (hx : ∀ σ ∈ Icc a b, ((x σ, σ) : SpaceTime) ∈ T.carrier)
    (hon : ∀ σ ∈ Icc a b,
      ((x σ 0, x σ 1) : ℝ × ℝ) ∈ roundDisc c r ∧ (x σ 0, x σ 1) ∉ openRoundDisc c r) :
    M.spaceMap (x a) = x b :=
  M.spaceMap_eq_of_keptPath hL hab
    (fun u y => ⟨M.mem_openRoundDisc_iff u y, M.mem_roundDisc_iff u y⟩) he hxc hx hon
    fun σ hσ => (hon σ hσ).2

/-- A motion takes a moving path of points of the slices back into one component. -/
theorem spaceMap_symm_mem_range_of_path (hL : T.IsSliceAt a L) (hab : a ≤ b)
    {i : Fin L.numComponents} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hxc : ContinuousOn x (Icc a b)) (hx : ∀ σ ∈ Icc a b, ((x σ, σ) : SpaceTime) ∈ T.carrier)
    (hmov : ∀ σ ∈ Icc a b, T.IsMovingPart c r a b (x σ 0, x σ 1))
    (hxa : x a ∈ range (L.curve i)) : M.spaceMap.symm (x b) ∈ range (L.curve i) := by
  have hg : ContinuousOn (fun σ => (M.flow (a - σ) (x σ, σ)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (M.contDiff_flow.continuous.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk (hxc.prodMk continuousOn_id)))
  have h := L.mem_range_of_path hab hg
    (fun σ hσ => M.flow_back_mem_image hL hab hσ (hx σ hσ) (hmov σ hσ))
    (by simpa [M.flow_zero] using hxa)
  rw [M.spaceMap_symm_apply]
  exact h

end ColumnMotion

variable {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'} {Rl : D.Relabelling D'}
  (M : T.ColumnMotion c r c₀ ρ a b)

/-- When no event takes place a planar isotopy piece moves crossings as the motion does. -/
theorem IsPlanarIsotopyPiece.crossingPoint_eq (h : T.IsPlanarIsotopyPiece a b V V' Rl)
    (hL : T.IsSliceAt a L) (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (k : Fin D.numCrossings) :
    V'.crossingPoint (Rl.crossing k) = M.planeMap (V.crossingPoint k) := by
  obtain ⟨γ, W, hW, -⟩ := h
  obtain ⟨hc, ha, hb⟩ := hW k
  rw [← ha, ← hb]
  refine (M.planeMap_eq_of_path γ.le hc (finite_range V.crossingPoint) fun σ hσ => ?_).symm
  let u := (W σ).strand (k, true)
  let w := (W σ).strand (k, false)
  have hT : ∀ i s, (((γ.link σ).curve i s, σ) : SpaceTime) ∈ T.carrier := fun i s =>
    (γ.isSliceAt σ hσ).1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  exact M.planeFlow_back_mem_crossing hL γ.le V (x := (γ.link σ).curve u.1 u.2)
    (y := (γ.link σ).curve w.1 w.2) hσ (hT _ _) (hT _ _)
    (fun h => ((W σ).higher k).ne (congrArg (fun z => z 2) h).symm) ((W σ).meets k) (.inr hgen)

/-- When no event takes place a planar isotopy piece moves free circles as the motion does. -/
theorem IsPlanarIsotopyPiece.circleSet_eq (h : T.IsPlanarIsotopyPiece a b V V' Rl)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) (k : Fin D.numFreeCircles) :
    V'.circleSet (Rl.circle k) = M.spaceMap '' V.circleSet k := by
  obtain ⟨γ, W, -, hfree⟩ := h
  have hab := γ.le
  set i₀ : Fin L.numComponents := (V.freeCircle k).1
  show range (L'.curve (V'.freeCircle (Rl.circle k)).1) = M.spaceMap '' range (L.curve i₀)
  rw [(hfree k).2]
  -- each component goes back into the component it comes from
  have key : ∀ i, ∀ y ∈ range (L'.curve (γ.final i)), M.spaceMap.symm y ∈ range (L.curve i) := by
    rintro i _ ⟨u, rfl⟩
    obtain ⟨θ, hθ⟩ := γ.final_eq i
    obtain ⟨v, rfl⟩ := θ.surjective u
    rw [hθ v, M.spaceMap_symm_apply]
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ =>
      (M.flow (a - σ) ((γ.link σ).curve (γ.component σ i) v, σ)).1
    have hg : ContinuousOn g (Icc a b) := by
      refine continuous_fst.comp_continuousOn (M.contDiff_flow.continuous.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk (ContinuousOn.prodMk ?_ continuousOn_id)))
      exact (γ.continuousOn i).comp (continuousOn_id.prodMk continuousOn_const)
        fun σ hσ => ⟨hσ, mem_univ v⟩
    refine L.mem_range_of_path hab hg (fun σ hσ => M.flow_back_mem_image hL hab hσ
      ((γ.isSliceAt σ hσ).1.symm.subset (mem_iUnion.2 ⟨_, v, rfl⟩)) (.inr hgen)) ⟨v, ?_⟩
    simp only [g, sub_self, M.flow_zero, γ.start_eq]
  refine Subset.antisymm (fun y hy => ⟨_, key i₀ y hy, M.spaceMap.apply_symm_apply y⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hmem : M.spaceMap x ∈ L'.image := by
    rw [← hL'.1]
    show ((M.spaceMap x, b) : SpaceTime) ∈ T.carrier
    rw [← M.flow_eq_spaceMap]
    obtain ⟨s, rfl⟩ := hx
    exact (M.orbit_mem (p := (L.curve i₀ s, a))
      (hL.1.symm.subset (mem_iUnion.2 ⟨i₀, s, rfl⟩)) (left_mem_Icc.2 hab) (.inr hgen)
      (right_mem_Icc.2 hab)).1
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  obtain ⟨i, rfl⟩ := γ.final.surjective j
  obtain rfl : i = i₀ := by
    obtain ⟨s, hs⟩ := key i _ hj
    obtain ⟨t, rfl⟩ := hx
    rw [Homeomorph.symm_apply_apply] at hs
    exact (L.eq_imp i i₀ s t hs).1
  exact hj

end LinkCobordism

end Canon

end
