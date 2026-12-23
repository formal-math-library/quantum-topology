/-
The gluings of a quasi-regular triangulation reverse positive numberings.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings

/-!
# Gluings reverse orientations

Across a face of a quasi-regular triangulation the charts of the two tetrahedra fit together to
an injective continuous map of a convex open set of `ℝ³`: on the far side it is the chart of the
second tetrahedron after a reflection in the plane of the face and a renumbering. The local sign
is constant on that set, so with positive numberings the renumbering is odd.

## Main results

* `SpineCalculus.sign_sideGluing_eq_neg_one`.
* `SpineCalculus.sign_perm_eq_neg_one`.
-/

open TuraevViro Module Filter Topology
open scoped Manifold

noncomputable section

namespace SpineCalculus

/-- The reflection in the face opposite to the position `j`, followed by the permutation `ρ` of
the positions: the coordinate at `j` changes its sign and the next one makes up for it. -/
def foldMatrix (j : Fin 4) (ρ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i l => if ρ.symm i = j then if l = j then -1 else 0
    else if ρ.symm i = l then 1 else if ρ.symm i = j + 1 ∧ l = j then 2 else 0

/-- The columns of the matrix of a fold add up to one. -/
theorem sum_foldMatrix : ∀ (j : Fin 4) (ρ : Equiv.Perm (Fin 4)) (l : Fin 4),
    ∑ i, foldMatrix j ρ i l = 1 := by
  decide

/-- The linear part of a fold has minus the sign of its permutation as determinant. -/
theorem det_foldMatrix (j : Fin 4) (ρ : Equiv.Perm (Fin 4)) :
    (reducedMatrix (foldMatrix j ρ)).det = -(Equiv.Perm.sign ρ : ℤ) := by
  rw [Matrix.det_fin_three]
  revert j ρ
  decide

/-- The coordinates after reflection in the face opposite to the position `j`. -/
def reflectCoords (j : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 4) : ℝ :=
  if l = j then -positionCoords y j
  else if l = j + 1 then positionCoords y l + 2 * positionCoords y j else positionCoords y l

/-- A fold gives the permuted reflected coordinates. -/
theorem positionCoords_fold (j : Fin 4) (ρ : Equiv.Perm (Fin 4))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    positionCoords (affineChange (foldMatrix j ρ) y) i = reflectCoords j y (ρ.symm i) := by
  rw [positionCoords_affineChange (sum_foldMatrix j ρ)]
  simp only [foldMatrix, reflectCoords, Matrix.of_apply]
  generalize ρ.symm i = l
  fin_cases j <;> fin_cases l <;> simp +decide [Fin.sum_univ_four] <;> ring

/-- The region on both sides of the face opposite to the position `j`. -/
def doubleRegion (j : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ l, l ≠ j → 0 < positionCoords y l ∧ 0 < reflectCoords j y l}

/-- The reflected coordinates are continuous. -/
theorem continuous_reflectCoords (j l : Fin 4) : Continuous fun y => reflectCoords j y l := by
  have h : ∀ i, Continuous fun y => positionCoords y i := fun i =>
    (continuous_apply i).comp continuous_positionCoords
  simp only [reflectCoords]
  split_ifs
  exacts [(h j).neg, (h l).add (continuous_const.mul (h j)), h l]

/-- The region is open. -/
theorem isOpen_doubleRegion (j : Fin 4) : IsOpen (doubleRegion j) := by
  simp only [doubleRegion, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const ((continuous_apply l).comp continuous_positionCoords)).inter
      (isOpen_lt continuous_const (continuous_reflectCoords j l))

/-- The region is convex. -/
theorem convex_doubleRegion (j : Fin 4) : Convex ℝ (doubleRegion j) := by
  intro y hy y' hy' a b ha hb hab l hl
  obtain ⟨h1, h2⟩ := hy l hl
  obtain ⟨h1', h2'⟩ := hy' l hl
  constructor
  · rw [positionCoords_combo hab]
    exact add_pos_of_nonneg_of_pos' ha hb hab h1 h1'
  · have e : reflectCoords j (a • y + b • y') l =
        a * reflectCoords j y l + b * reflectCoords j y' l := by
      simp only [reflectCoords, positionCoords_combo hab]
      split_ifs <;> ring
    rw [e]
    exact add_pos_of_nonneg_of_pos' ha hb hab h2 h2'
where
  /-- A convex combination of two positive numbers is positive. -/
  add_pos_of_nonneg_of_pos' {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
    rcases ha.eq_or_lt with h | h
    · subst h; nlinarith
    · nlinarith

/-- The point beyond the face that reflects to the barycentre. -/
def mirrorBarycentre (j : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  affineChange (foldMatrix j 1) barycentre

/-- The coordinates of the mirror of the barycentre. -/
theorem positionCoords_mirrorBarycentre (j l : Fin 4) :
    positionCoords (mirrorBarycentre j) l =
      if l = j then -(1 / 4) else if l = j + 1 then 3 / 4 else 1 / 4 := by
  have h : (1 : Equiv.Perm (Fin 4)).symm l = l := rfl
  simp only [mirrorBarycentre, positionCoords_fold, reflectCoords, positionCoords_barycentre, h]
  split_ifs <;> norm_num

/-- The mirror of the barycentre reflects to it. -/
theorem reflectCoords_mirrorBarycentre (j l : Fin 4) :
    reflectCoords j (mirrorBarycentre j) l = 1 / 4 := by
  simp only [reflectCoords, positionCoords_mirrorBarycentre]
  fin_cases j <;> fin_cases l <;> simp +decide <;> norm_num

/-- The barycentre and its mirror lie in the region. -/
theorem mirrorBarycentre_mem (j : Fin 4) :
    barycentre ∈ doubleRegion j ∧ mirrorBarycentre j ∈ doubleRegion j := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · simp only [reflectCoords, positionCoords_barycentre, if_neg hl]
    split_ifs <;> norm_num
  · rw [positionCoords_mirrorBarycentre, reflectCoords_mirrorBarycentre, if_neg hl]
    split_ifs <;> norm_num

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The two charts at a side, fitted together along it: the chart of the first tetrahedron on its
half of the region and that of the second after folding on the other. -/
def foldedMap (hT : T.IsQuasiRegular) (s : T.Tet × Fin 4) (π π' : Equiv.Perm (Fin 4))
    (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if 0 ≤ positionCoords y (π.symm s.2) then tetPoint hT s.1 π y
  else tetPoint hT (otherSide T s).1 π'
    (affineChange (foldMatrix (π.symm s.2) (π'.symm * sideGluing T s * π)) y)

section
variable (hT : T.IsQuasiRegular) (s : T.Tet × Fin 4) (π π' : Equiv.Perm (Fin 4))
  {y : EuclideanSpace ℝ (Fin 3)}

/-- On the first half the coordinates are non-negative. -/
theorem nonneg_of_mem_first (hy : y ∈ doubleRegion (π.symm s.2))
    (h0 : 0 ≤ positionCoords y (π.symm s.2)) (l : Fin 4) : 0 ≤ positionCoords y l := by
  rcases eq_or_ne l (π.symm s.2) with rfl | hl
  exacts [h0, (hy l hl).1.le]

/-- On the second half the folded coordinates are non-negative. -/
theorem nonneg_of_mem_second (ρ : Equiv.Perm (Fin 4)) {j : Fin 4} (hy : y ∈ doubleRegion j)
    (h0 : positionCoords y j ≤ 0) (l : Fin 4) :
    0 ≤ positionCoords (affineChange (foldMatrix j ρ) y) l := by
  rw [positionCoords_fold]
  rcases eq_or_ne (ρ.symm l) j with e | e
  · simp [reflectCoords, e, h0]
  · exact (hy _ e).2.le

/-- On the plane of the face both formulas agree. -/
theorem foldedMap_eq_of_nonpos (hy : y ∈ doubleRegion (π.symm s.2))
    (h0 : positionCoords y (π.symm s.2) ≤ 0) :
    foldedMap hT s π π' y = tetPoint hT (otherSide T s).1 π'
      (affineChange (foldMatrix (π.symm s.2) (π'.symm * sideGluing T s * π)) y) := by
  unfold foldedMap
  split_ifs with h
  · have he := le_antisymm h0 h
    rw [tetPoint_eq hT _ (nonneg_of_mem_second _ hy h0),
      tetPoint_eq hT _ (nonneg_of_mem_first s π hy h)]
    refine (tetrahedronMap_sideGluing T s _ _ ?_ ?_).symm
    · exact he
    · funext b
      change tetCoords π' _ b = tetCoords π y _
      simp [tetCoords, positionCoords_fold, reflectCoords, he, Equiv.Perm.mul_def]
      intro h'
      rw [h', he]
  · rfl

/-- The fitted map is continuous on the region. -/
theorem continuousOn_foldedMap :
    ContinuousOn (foldedMap hT s π π') (doubleRegion (π.symm s.2)) := by
  set j := π.symm s.2
  have hj : Continuous fun y => positionCoords y j :=
    (continuous_apply j).comp continuous_positionCoords
  have h1 : ContinuousOn (foldedMap hT s π π') (doubleRegion j ∩ {y | 0 ≤ positionCoords y j}) :=
    ((continuousOn_tetPoint hT s.1 π).mono fun y hy =>
      nonneg_of_mem_first s π hy.1 hy.2).congr fun y hy => if_pos hy.2
  have h2 : ContinuousOn (foldedMap hT s π π') (doubleRegion j ∩ {y | positionCoords y j ≤ 0}) :=
    ((continuousOn_tetPoint hT _ π').comp (continuous_affineChange _).continuousOn fun y hy =>
      nonneg_of_mem_second _ hy.1 hy.2).congr fun y hy =>
        foldedMap_eq_of_nonpos hT s π π' hy.1 hy.2
  intro y hy
  have hc : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))), IsClosed S →
      ContinuousOn (foldedMap hT s π π') (doubleRegion j ∩ S) →
        ContinuousWithinAt (foldedMap hT s π π') (doubleRegion j ∩ S) y := by
    intro S hS hS'
    by_cases hyS : y ∈ S
    · exact hS' y ⟨hy, hyS⟩
    · refine continuousWithinAt_of_notMem_closure fun h => hyS ?_
      exact hS.closure_subset (closure_mono Set.inter_subset_right h)
  refine ((hc _ (isClosed_le continuous_const hj) h1).union
    (hc _ (isClosed_le hj continuous_const) h2)).mono fun z hz => ?_
  rcases le_total 0 (positionCoords z j) with h | h
  exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]

/-- The fitted map is injective on the region. -/
theorem injOn_foldedMap : Set.InjOn (foldedMap hT s π π') (doubleRegion (π.symm s.2)) := by
  set j := π.symm s.2
  have hcross : ∀ y z, y ∈ doubleRegion j → z ∈ doubleRegion j → 0 ≤ positionCoords y j →
      positionCoords z j < 0 → foldedMap hT s π π' y ≠ foldedMap hT s π π' z := by
    intro y z hy hz h h' he
    rw [foldedMap_eq_of_nonpos hT s π π' hz h'.le, foldedMap, if_pos h,
      tetPoint_eq hT _ (nonneg_of_mem_first s π hy h),
      tetPoint_eq hT _ (nonneg_of_mem_second _ hz h'.le)] at he
    refine otherSide_fst_ne hT s
      (eq_of_tetrahedronMap_eq_of_ne_zero T (fun b => ?_) he.symm).1
    change tetCoords π' _ b ≠ 0
    simp only [tetCoords, Function.comp_apply, positionCoords_fold]
    generalize (π'.symm * sideGluing T s * π).symm (π'.symm b) = l
    rcases eq_or_ne l j with rfl | hl
    · simp only [reflectCoords, if_true]
      exact ne_of_gt (neg_pos.2 h')
    · exact ne_of_gt (hz l hl).2
  intro y hy z hz he
  rcases lt_or_ge (positionCoords y j) 0 with h | h <;>
    rcases lt_or_ge (positionCoords z j) 0 with h' | h'
  · rw [foldedMap_eq_of_nonpos hT s π π' hy h.le, foldedMap_eq_of_nonpos hT s π π' hz h'.le] at he
    have e := injOn_tetPoint hT _ π' (nonneg_of_mem_second _ hy h.le)
      (nonneg_of_mem_second _ hz h'.le) he
    have hl : ∀ l, reflectCoords j y l = reflectCoords j z l := fun l => by
      have := congrArg (fun p => positionCoords p ((π'.symm * sideGluing T s * π) l)) e
      simpa only [positionCoords_fold, Equiv.symm_apply_apply] using this
    refine positionCoords_injective (funext fun l => ?_)
    have h1 := hl j
    have h2 := hl l
    simp only [reflectCoords, if_true, neg_inj] at h1 h2
    split_ifs at h2 with ha hb
    · rwa [ha]
    · linarith
    · exact h2
  · exact absurd he.symm (hcross z y hz hy h' h)
  · exact absurd he (hcross y z hy hz h h')
  · rw [foldedMap, foldedMap, if_pos h, if_pos h'] at he
    exact injOn_tetPoint hT _ π (nonneg_of_mem_first s π hy h)
      (nonneg_of_mem_first s π hz h') he

end

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : T.Tet → Equiv.Perm (Fin 4)}

/-- A gluing, read in positive numberings, is an odd permutation. -/
theorem sign_sideGluing_eq_neg_one (hT : T.IsQuasiRegular) (hπ : T.IsPositiveNumbering o π)
    (s : T.Tet × Fin 4) :
    Equiv.Perm.sign ((π (otherSide T s).1).symm * sideGluing T s * π s.1) = -1 := by
  set p := π s.1 with hp
  set p' := π (otherSide T s).1 with hp'
  set j := p.symm s.2
  set ρ := p'.symm * sideGluing T s * p
  set U := doubleRegion j
  have hsigns := (isPositiveNumbering_iff hT).1 hπ
  have hU := isOpen_doubleRegion j
  have hj : Continuous fun y => positionCoords y j :=
    (continuous_apply j).comp continuous_positionCoords
  have hb := mirrorBarycentre_mem j
  -- near the barycentre it is the chart of the first tetrahedron
  have h1 : o.HasLocalSign (foldedMap hT s p p') barycentre 1 := by
    refine (hsigns s.1).congr ?_
    filter_upwards [(isOpen_lt continuous_const hj).mem_nhds
      (show 0 < positionCoords barycentre j by norm_num)] with y hy
    exact (if_pos (le_of_lt hy)).symm
  -- so near the mirror of the barycentre it has the same sign
  have h2 := h1.of_isPreconnected (by norm_num) hU (continuousOn_foldedMap hT s p p')
    (injOn_foldedMap hT s p p') (convex_doubleRegion j).isPreconnected subset_rfl hb.1 hb.2
  -- where it is the chart of the second tetrahedron after the fold
  have hm : affineChange (foldMatrix j ρ) (mirrorBarycentre j) = barycentre :=
    positionCoords_injective (funext fun i => by
      simp [positionCoords_fold, reflectCoords_mirrorBarycentre])
  have h3 : o.HasLocalSign (foldedMap hT s p p') (mirrorBarycentre j)
      (-(Equiv.Perm.sign ρ : ℤ) * 1) := by
    refine (hasLocalSign_affineChange (det_foldMatrix j ρ) ?_
      (f := tetPoint hT (otherSide T s).1 p') (hm ▸ hsigns (otherSide T s).1)).congr ?_
    · rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with e | e <;> simp [e]
    · filter_upwards [(isOpen_lt hj continuous_const).mem_nhds
        (show positionCoords (mirrorBarycentre j) j < 0 by
          simp [positionCoords_mirrorBarycentre])] with y hy
      exact (if_neg (not_le.2 hy)).symm
  have h4 := h2.unique hU (continuousOn_foldedMap hT s p p') (injOn_foldedMap hT s p p') hb.2 h3
  refine Units.ext ?_
  rw [Units.val_neg, Units.val_one]
  linarith

/-- The gluing map of a face, read in positive numberings, is an odd permutation. -/
theorem sign_perm_eq_neg_one (hT : T.IsQuasiRegular) (hπ : T.IsPositiveNumbering o π)
    (f : T.Face) :
    Equiv.Perm.sign ((π (T.side (f, true)).1).symm * T.perm f * π (T.side (f, false)).1) = -1 := by
  have h := sign_sideGluing_eq_neg_one hT hπ (T.side (f, false))
  simpa using h

end SpineCalculus

end
