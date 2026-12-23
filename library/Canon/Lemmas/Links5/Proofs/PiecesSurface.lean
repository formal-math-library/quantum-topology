/-
The surface parallel to a set of regions, in a complex with another surface drawn in.
-/
import Canon.Lemmas.Links5.Proofs.ParallelSurface
import Canon.Lemmas.Links5.Proofs.PatternSurgery

/-!
# The parallel surface beside a drawn surface

A surface drawn into a patterned complex cuts its regions along arcs. Glued along these arcs again
they are the regions of the complex. In them the surface parallel to the pieces of a set of regions
draws the pushoff of the set.

## Main definitions

* `Links5.arcGlue`: the gluing of the pieces of the regions.
* `Links5.regionMap`: the regions in the complex with the surface drawn in.

## Main results

* `Links5.exists_drawsPattern_pieces`: the surface draws the pushoff.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} (D : C.Pattern)

/-- The dart on the other side of an edge of the cut complex inside a region of the complex. -/
def acrossArc : D.CutDart → D.CutDart
  | .seg x => .seg x
  | .along q => .along (D.arc q)
  | .beside q => .beside q

/-- Going across twice leads back. -/
theorem acrossArc_acrossArc (u : D.CutDart) : acrossArc D (acrossArc D u) = u := by
  rcases u with x | q | q
  exacts [rfl, congrArg CutDart.along (D.arc_arc q), rfl]

/-- The gluing of the pieces of the regions along the arcs of a surface. -/
noncomputable def arcGlue : Perm (Fin (C.cut D).size) :=
  (cutEquiv D).permCongr ⟨acrossArc D, acrossArc D, acrossArc_acrossArc D, acrossArc_acrossArc D⟩

/-- The gluing of the pieces of the regions, on the cut darts. -/
@[simp]
theorem arcGlue_cutEquiv (u : D.CutDart) : arcGlue D (cutEquiv D u) = cutEquiv D (acrossArc D u) :=
  congrArg (fun v => cutEquiv D (acrossArc D v)) ((cutEquiv D).symm_apply_apply u)

/-- The pieces of the regions are glued along the arcs. -/
theorem regionChanges_two_along (q : Point D.count) (e : Bool) :
    regionChanges (C.cut D) (arcGlue D) 2 (cutEquiv D (.along q), e) =
      (cutEquiv D (.along (D.arc q)), !e) := by
  show (if arcGlue D (cutEquiv D (.along q)) = _ then _ else _) = _
  rw [arcGlue_cutEquiv, if_neg]
  · rfl
  · exact fun e => D.arc_ne q (CutDart.along.inj ((cutEquiv D).injective e))

/-- Elsewhere they are kept apart. -/
theorem regionChanges_two_of_acrossArc {u : D.CutDart} (hu : acrossArc D u = u) (e : Bool) :
    regionChanges (C.cut D) (arcGlue D) 2 (cutEquiv D u, e) = (cutEquiv D u, e) :=
  if_pos ((arcGlue_cutEquiv D u).trans (congrArg _ hu))

/-- The gluing of the pieces of the regions, seen in the space. -/
theorem regionChanges_two (x : Fin (C.cut D).size × Bool) :
    regionChanges (C.cut D) (arcGlue D) 2 x = x ∨ regionChanges (C.cut D) (arcGlue D) 2 x =
      dartChanges (C.cut D) (drawnGlue D) 2 (dartChanges (C.cut D) (drawnGlue D) 3
        (dartChanges (C.cut D) (drawnGlue D) 2 x)) := by
  obtain ⟨d, e⟩ := x
  obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  rcases u with x | q | q
  · exact .inl (regionChanges_two_of_acrossArc D rfl e)
  · refine .inr ((regionChanges_two_along D q e).trans ?_)
    have h₁ : dartChanges (C.cut D) (drawnGlue D) 2 (cutEquiv D (.along q), e) =
        (cutEquiv D (.beside q), !e) := congrArg (·, !e) (cut_flip D (.along q))
    have h₂ : dartChanges (C.cut D) (drawnGlue D) 3 (cutEquiv D (.beside q), !e) =
        (cutEquiv D (.beside (D.arc q)), !!e) :=
      dartChanges_three _ fun e => D.arc_ne q (CutDart.beside.inj e)
    rw [h₁, h₂]
    exact (congrArg₂ Prod.mk (cut_flip D (.beside (D.arc q))) (congrArg _ (Bool.not_not e))).symm
  · exact .inl (regionChanges_two_of_acrossArc D rfl e)

variable {D}

/-- Regions that are seen alike make up a subcomplex of the regions. -/
theorem SeesAlike.isLevel_regionChanges {L : Finset (Fin (C.cut D).size)}
    (h : SeesAlike (drawnGlue D) L) :
    IsLevel (regionChanges (C.cut D) (arcGlue D)) (regionLevel L) := by
  intro i j x hji
  match i, hji with
  | 0, hji => exact h.isLevel 0 j.castSucc x fun e => hji (Fin.castSucc_injective _ e)
  | 1, hji => exact h.isLevel 1 j.castSucc x fun e => hji (Fin.castSucc_injective _ e)
  | 2, hji =>
    rcases regionChanges_two D x with e | e
    · rw [e]
    · rw [e]
      have h₂ := fun x => h.isLevel 2 j.castSucc x fun e => hji (Fin.castSucc_injective _ e)
      exact (h₂ _).trans ((h.isLevel 3 j.castSucc _ (Fin.castSucc_lt_last j).ne).trans (h₂ _))

/-- A point of a simplex as a point of a face of a greater one. -/
noncomputable def facePoint {n : ℕ} (a : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨Fin.snoc a.1 0, fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simpa using a.2.1 i, by
    simpa [Fin.sum_univ_castSucc] using a.2.2⟩

/-- The coordinates in the face. -/
theorem facePoint_castSucc {n : ℕ} (a : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (facePoint a).1 i.castSucc = a.1 i := Fin.snoc_castSucc (α := fun _ => ℝ) ..

/-- The last coordinate vanishes. -/
theorem facePoint_last {n : ℕ} (a : stdSimplex ℝ (Fin (n + 1))) :
    (facePoint a).1 (Fin.last _) = 0 := Fin.snoc_last (α := fun _ => ℝ) ..

/-- In the greater simplex the first cells have the same part. -/
theorem initialSum_facePoint {n : ℕ} (m : ℕ) (a : stdSimplex ℝ (Fin (n + 1))) :
    initialSum m (facePoint a) = initialSum m a := by
  have h : ∀ i, facePoint a (Fin.castSucc i) = a i := facePoint_castSucc a
  have h' : facePoint a (Fin.last _) = 0 := facePoint_last a
  simp [initialSum, Finset.sum_filter, Fin.sum_univ_castSucc (n := n + 1), h, h']

variable (D) in
/-- The regions of a complex in its space with a surface drawn in. -/
noncomputable def regionMap : C(FlagSpace (regionChanges (C.cut D) (arcGlue D)), DrawnSpace D) where
  toFun := FlagSpace.lift (F := fun x a => .point _ x (facePoint a)) fun i x a ha => by
    have ha' : (facePoint a).1 i.castSucc = 0 := (facePoint_castSucc a i).trans ha
    match i, ha' with
    | 0, ha' | 1, ha' => exact FlagSpace.point_step ha' x
    | 2, ha' =>
      rcases regionChanges_two D x with e | e
      · rw [e]
      · exact (congrArg (FlagSpace.point _ · _) e).trans ((FlagSpace.point_step ha' _).trans
          ((FlagSpace.point_step (facePoint_last a) _).trans (FlagSpace.point_step ha' _)))
  continuous_toFun := FlagSpace.continuous_iff.2 fun x => (FlagSpace.continuous_point x).comp <|
    Continuous.subtype_mk (by fun_prop) _

/-- The surface parallel to a set of regions, in the regions of the complex. -/
theorem preimage_regionMap {L : Finset (Fin (C.cut D).size)} (h : SeesAlike (drawnGlue D) L) :
    regionMap D ⁻¹' {p | nearness h.isLevel p = 1 / 2} = levelCurve h.isLevel_regionChanges := by
  ext p
  obtain ⟨x, a, rfl⟩ := FlagSpace.exists_point p
  show initialSum (regionLevel L x) (facePoint a) = 1 / 2 ↔ initialSum (regionLevel L x) a = 1 / 2
  rw [initialSum_facePoint]

variable (D) in
/-- The flags of the cut complex at the ends of an edge of the complex. -/
noncomputable def endFlag (x : Fin C.size × Bool) : Fin (C.cut D).size × Bool :=
  (cutEquiv D (.seg ⟨x.1, if x.2 then Fin.last _ else 0⟩), x.2)

/-- The next edge off `S` after an end of an edge of the cut complex. -/
def nextOff (S : Finset (Fin C.size)) : D.CutDart → Bool → Fin C.size → Prop
  | .seg x, true => IsNextOff S x.1
  | .seg x, false => IsNextOff S (if x.2 = 0 then C.next⁻¹ x.1 else x.1)
  | .along q, true => IsNextOff S (D.arc q).1
  | .along q, false => IsNextOff S q.1
  | .beside _, _ => fun _ => False

variable {S : Finset (Fin C.size)}

/-- Going to the next edge keeps it. -/
theorem nextOff_cutNext (u : D.CutDart) : nextOff S (D.cutNext u) false = nextOff S u true := by
  rcases u with x | q | q
  · by_cases hx : x.2.1 < D.count x.1
    · rw [cutNext, dif_pos hx]
      rfl
    · rw [cutNext, dif_neg hx]
      exact congrArg (IsNextOff S) (C.next.symm_apply_apply x.1)
  · exact congrArg (IsNextOff S) (if_neg (Fin.succ_ne_zero _))
  · rfl

/-- The flags at the ends of edges have the cells of the complex on the set. -/
theorem regionLevel_endFlag (x : Fin C.size × Bool) :
    regionLevel (pieces D S) (endFlag D x) = regionLevel S x := by
  have h : ∀ d, D.cutNext (.seg ⟨d, Fin.last _⟩) = .seg ⟨C.next d, 0⟩ := fun d =>
    D.cutNext_seg_eq_seg rfl rfl rfl
  obtain ⟨d, b⟩ := x
  cases b
  · have h' := h (C.next⁻¹ d)
    rw [show C.next (C.next⁻¹ d) = d from C.next.apply_symm_apply d] at h'
    refine (regionLevel_cutEquiv _ h').2.trans ?_
    simp only [mem_pieces, IsPieceDart, cutFlip, regionLevel, Bool.false_eq_true, if_false]
  · refine (regionLevel_cutEquiv _ (h d)).1.trans ?_
    simp only [mem_pieces, IsPieceDart, cutFlip, regionLevel, if_true]

variable (hl : IsLevel (regionChanges (C.cut D) (arcGlue D)) (regionLevel (pieces D S)))

include hl in
/-- The surface parallel to the pieces of `S` goes on at the next edge. -/
theorem curveThrough_cutNext {u v : D.CutDart} (h : D.cutNext u = v) :
    curveThrough hl (cutEquiv D u, true) = curveThrough hl (cutEquiv D v, false) :=
  (congrArg (curveThrough hl) (dartChanges_one (arcGlue D) h).2).symm.trans (curveThrough_one hl _)

include hl in
/-- It runs along the edges on `S`. -/
theorem curveThrough_endFlag {d : Fin C.size} (hd : d ∉ S) (hd' : C.flip d ∈ S) :
    curveThrough hl (endFlag D (d, false)) = curveThrough hl (endFlag D (d, true)) := by
  have hseg : ∀ i, curveThrough hl (cutEquiv D (.seg ⟨d, i⟩), false) =
      curveThrough hl (cutEquiv D (.seg ⟨d, i⟩), true) := fun i =>
    curveThrough_zero hl (x := (cutEquiv D (.seg ⟨d, i⟩), true)) (by
      simp [regionLevel, IsPieceDart, cut_flip, cutFlip, hd, hd'])
  suffices ∀ j (hj : j < D.count d + 1), curveThrough hl (endFlag D (d, false)) =
      curveThrough hl (cutEquiv D (.seg ⟨d, ⟨j, hj⟩⟩), true) from this _ (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => exact fun _ => hseg 0
  | succ j ih =>
    intro hj
    let q : Point D.count := ⟨d, ⟨j, by omega⟩⟩
    have hq : D.cutNext (.seg ⟨d, ⟨j, by omega⟩⟩) = .along q := D.cutNext_seg_eq_along rfl rfl
    have h₂ := curveThrough_two hl (x := (cutEquiv D (.along q), false)) (by
      refine (regionLevel_cutEquiv _ hq).2.trans ?_
      simp [IsPieceDart, cutFlip, hd, hd', q])
    rw [regionChanges_two_along] at h₂
    exact (ih (by omega)).trans ((curveThrough_cutNext hl hq).trans (h₂.symm.trans
      ((curveThrough_cutNext hl (by rw [cutNext.eq_2, D.arc_arc]; rfl)).trans
        (hseg ⟨j + 1, hj⟩))))

include hl in
/-- The surface parallel to the pieces of `S` runs beside `S` in the regions of the complex. -/
theorem runsBeside_pieces :
    RunsBeside S hl (endFlag D) fun x => nextOff S ((cutEquiv D).symm x.1) x.2 where
  level x hx := (regionLevel_endFlag x).trans hx
  next d := curveThrough_cutNext hl (D.cutNext_seg_eq_seg rfl rfl rfl)
  edge _ := curveThrough_endFlag hl
  apply_eq := by
    rintro ⟨d, b⟩
    dsimp only [endFlag]
    rw [Equiv.symm_apply_apply]
    cases b
    · exact congrArg (IsNextOff S) (if_pos rfl)
    · rfl
  zero := by
    rintro ⟨d, b⟩ hx
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    suffices nextOff S u true = nextOff S u false by
      show nextOff S ((cutEquiv D).symm (cutEquiv D u)) (!b) = nextOff S _ b
      rw [Equiv.symm_apply_apply]
      cases b
      exacts [this, this.symm]
    have hu : IsPieceDart D S (D.cutFlip u) := by
      have h₁ := one_lt_regionLevel.1 (one_lt_two.trans_eq hx.symm)
      rw [cut_flip, mem_pieces (u := D.cutFlip u)] at h₁
      exact h₁.resolve_left fun h => (two_lt_regionLevel.2 h).ne' hx
    rcases u with x | q | q
    · have e : C.next (C.next⁻¹ x.1) = x.1 := C.next.apply_symm_apply x.1
      have h := isNextOff_next (S := S) (d := C.next⁻¹ x.1) (e.symm ▸ hu)
      rw [e] at h
      show IsNextOff S x.1 = IsNextOff S (if x.2 = 0 then _ else _)
      split_ifs
      exacts [h, rfl]
    · exact hu.elim
    · rfl
  one := by
    rintro ⟨d, b⟩
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    cases b
    · obtain ⟨v, rfl⟩ : ∃ v, D.cutNext v = u := by
        obtain ⟨v, hv⟩ := (cutEquiv D).surjective ((C.cut D).next⁻¹ (cutEquiv D u))
        refine ⟨v, (cutEquiv D).injective ?_⟩
        rw [← cut_next, hv]
        exact (C.cut D).next.apply_symm_apply _
      refine (congrArg (fun x : Fin (C.cut D).size × Bool => nextOff S ((cutEquiv D).symm x.1) x.2)
        (dartChanges_one (arcGlue D) rfl).2).trans ?_
      simp only [Equiv.symm_apply_apply]
      exact (nextOff_cutNext v).symm
    · refine (congrArg (fun x : Fin (C.cut D).size × Bool => nextOff S ((cutEquiv D).symm x.1) x.2)
        (dartChanges_one (arcGlue D) rfl).1).trans ?_
      simp only [Equiv.symm_apply_apply]
      exact nextOff_cutNext u
  two := by
    rintro ⟨d, b⟩ -
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    rcases u with x | q | q
    · rw [regionChanges_two_of_acrossArc D rfl]
    · rw [regionChanges_two_along]
      simp only [Equiv.symm_apply_apply]
      cases b
      · exact congrArg (fun q : Point D.count => IsNextOff S q.1) (D.arc_arc q)
      · rfl
    · rw [regionChanges_two_of_acrossArc D rfl]

/-- **The parallel surface beside a drawn surface.** In the regions of the complex it draws the
pushoff of the set. -/
theorem exists_drawsPattern_pieces (hS : C.IsPushable S) :
    ∃ t, DrawsPattern (oldEdge D (edgePoint (arcGlue D))) (levelCurve hl) (pushoff hS) t := by
  refine ⟨_, (runsBeside_pieces hl).drawsPattern hS
    (τ := fun x => segTime (n := D.count x.1) (if x.2 then Fin.last _ else 0) (endTime x.2))
    (fun d => segTime_lt_segTime ?_) (fun x => ?_) fun d y hy => ?_⟩
  · exact (Fin.zero_le _).lt_or_eq.imp_right fun h => ⟨h, endTime_lt_endTime⟩
  · exact (oldEdge_segTime D _ ⟨x.1, _⟩ _).trans (edgePoint_endTime _ _)
  obtain ⟨i, x, rfl⟩ : ∃ (i : Fin (D.count d + 1)) (x : Ico (0 : ℝ) 1), segTime i x = y :=
    ⟨_, _, segTime_segAt _ y⟩
  rw [oldEdge_segTime D _ ⟨d, i⟩] at hy
  obtain ⟨b, rfl, hb⟩ := exists_endTime_eq hl hy
  suffices hi : i = if b then Fin.last _ else 0 by
    subst hi
    exact ⟨b, rfl, (regionLevel_endFlag (d, b)).symm.trans hb⟩
  by_contra hi
  cases b
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have h := (regionLevel_cutEquiv (pieces D S) (u := .along (D.arc ⟨d, j⟩))
      (v := .seg ⟨d, j.succ⟩) (by rw [cutNext.eq_2, D.arc_arc]; rfl)).2.symm.trans hb
    simp only [mem_pieces, cutFlip, IsPieceDart, if_false] at h
    split_ifs at h <;> omega
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have h := (regionLevel_cutEquiv (pieces D S) (u := .seg ⟨d, j.castSucc⟩) (v := .along ⟨d, j⟩)
      (D.cutNext_seg_eq_along rfl rfl)).1.symm.trans hb
    simp only [mem_pieces, cutFlip, IsPieceDart, if_false] at h
    split_ifs at h <;> omega

end Links5
