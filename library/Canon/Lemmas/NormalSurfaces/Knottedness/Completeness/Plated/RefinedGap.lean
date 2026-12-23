/-
The gaps of a cell seen in a refinement of its boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.DepthFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refine

/-!
# Gaps in a refinement

A pattern on a cell with a height of its regions is carried to a refinement: on a path all points
of the edge lie on one end edge, and an edge inside a face gets as many points as the heights at its
two ends, each side falling to zero in the middle. Every gap of the refinement stands for a gap of
the cell of the same height.

## Main definitions

* `PatternedComplex.IsRefinement.refCount`: the numbers of points.
* `PatternedComplex.IsRefinement.refGap`: the gap of the cell for a gap of the refinement.

## Main results

* `PatternedComplex.IsRefinement.refCount_boundaryMate`,
  `PatternedComplex.IsRefinement.exists_refGap_succ`,
  `PatternedComplex.IsRefinement.faceSetoid_refGap_last`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsRefinement

open Equiv Function

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
  (P : X.Pattern) (hP : Place P.count → ℤ)

open Classical in
/-- The dart of the cell in whose path a dart is. -/
noncomputable def owner (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) : Fin X.size :=
  if h : Y.IsRim cell path e then h.choose else face e

/-- The end edge of a path on which all points of the edge lie. -/
def segDart (path : Fin X.size → List (Fin Y.size)) (a : Fin X.size) : Option (Fin Y.size) :=
  if a < X.flip a then (path a).head? else (path a).getLast?

open Classical in
/-- The gap of the cell at the tail of a dart of the rim. -/
noncomputable def startGap (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) : Place P.count :=
  let a := owner cell path face e
  if (path a).head? = some e ∨ ¬ a < X.flip a then ⟨a, 0⟩ else ⟨a, Fin.last _⟩

open Classical in
/-- A gap of height zero in a region. -/
noncomputable def baseGapOf (q : Quotient (Perm.SameCycle.setoid X.next)) : Place P.count :=
  if h : ∃ x : Place P.count, ⟦x.1⟧ = q ∧ hP x = 0 then h.choose else ⟨q.out, 0⟩

/-- A gap of height zero in the region of a dart. -/
noncomputable def baseGap (a : Fin X.size) : Place P.count :=
  baseGapOf P hP ⟦a⟧

open Classical in
/-- The gap of a height at a gap: the one before the fall below it. -/
noncomputable def levelGap (K : Place P.count) (l : ℕ) : Place P.count :=
  if l = 0 then baseGap P hP K.1
  else if h : ∃ q, IsHeight.IsFall hP K ((l : ℤ) - 1) q then h.choose.before else K

open Classical in
/-- The gap of the cell at the tail of a dart: where turning first meets the rim, or at the base
of the face. -/
noncomputable def tailGap (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) : Place P.count :=
  if h : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] e) then
    startGap P cell path face ((⇑Y.turn)^[Nat.find h] e)
  else baseGap P hP (face e)

/-- The height at the tail of a dart. -/
noncomputable def depth (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) : ℕ :=
  (hP (tailGap P hP cell path face e)).toNat

open Classical in
/-- The numbers of points on the darts of the lakes. -/
noncomputable def refCount (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) : ℕ :=
  if Y.IsRim cell path e then
    if segDart path (owner cell path face e) = some e then P.count (owner cell path face e) else 0
  else depth P hP cell path face e + depth P hP cell path face (Y.boundaryMate e)

open Classical in
/-- The gap of the cell for a gap of the refinement, by its dart and its number. -/
noncomputable def refGap (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (e : Fin Y.size) (i : ℕ) : Place P.count :=
  if Y.IsRim cell path e then
    if segDart path (owner cell path face e) = some e then
      ⟨owner cell path face e, ⟨min i (P.count (owner cell path face e)), by omega⟩⟩
    else startGap P cell path face e
  else if i ≤ depth P hP cell path face e then
    levelGap P hP (tailGap P hP cell path face e) (depth P hP cell path face e - i)
  else
    levelGap P hP (tailGap P hP cell path face (Y.next e)) (i - depth P hP cell path face e)

variable {P hP}

/-- The owner of a dart of a path. -/
theorem owner_eq (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a)
    {e : Fin Y.size} (he : e ∈ path a) : owner cell path face e = a := by
  have hr : Y.IsRim cell path e := ⟨a, ha, he⟩
  rw [owner, dif_pos hr]
  exact h.eq_of_mem_path _ _ hr.choose_spec.1 ha e hr.choose_spec.2 he

/-- The rim is in lakes. -/
theorem kind_of_isRim (h : IsRefinement cell path face) {e : Fin Y.size}
    (he : Y.IsRim cell path e) : Y.kind e = .lake := by
  obtain ⟨a, ha, he⟩ := he
  exact h.kind_path a ha e he

/-- The mate of a dart of the rim is one. -/
theorem isRim_boundaryMate (h : IsRefinement cell path face) {e : Fin Y.size}
    (he : Y.IsRim cell path e) : Y.IsRim cell path (Y.boundaryMate e) := by
  obtain ⟨a, ha, he⟩ := he
  refine ⟨X.flip a, (h.cell_flip a).2 ha, ?_⟩
  rw [h.path_flip a ha, List.mem_map]
  exact ⟨e, List.mem_reverse.2 he, rfl⟩

/-- The mate of a dart off the rim is off it. -/
theorem isRim_boundaryMate_iff (h : IsRefinement cell path face) {e : Fin Y.size} :
    Y.IsRim cell path (Y.boundaryMate e) ↔ Y.IsRim cell path e :=
  ⟨fun he => by simpa [boundaryMate_boundaryMate] using h.isRim_boundaryMate he,
    h.isRim_boundaryMate⟩

variable (P hP) in
/-- A region has one base. -/
theorem baseGap_congr {a b : Fin X.size} (hab : X.SameRegion a b) :
    baseGap P hP a = baseGap P hP b :=
  congrArg (baseGapOf P hP) (Quotient.sound hab)

/-- The rim end of a turn is found again one turn later. -/
theorem tailGap_turn (h : IsRefinement cell path face) {e : Fin Y.size} (hk : Y.kind e = .lake)
    (he : ¬ Y.IsRim cell path e) :
    tailGap P hP cell path face (Y.turn e) = tailGap P hP cell path face e := by
  classical
  have hface : baseGap P hP (face (Y.turn e)) = baseGap P hP (face e) :=
    baseGap_congr P hP (((h.face_mate e hk he).trans
      (h.face_next (Y.boundaryMate e) (h.kind_mate e hk))).symm)
  by_cases hex : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] e)
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by
      have : Nat.find hex ≠ 0 := fun e0 => he (by simpa [e0] using Nat.find_spec hex)
      omega⟩
    have hspec := Nat.find_spec hex
    rw [hm, iterate_succ_apply] at hspec
    have hex' : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] (Y.turn e)) := ⟨m, hspec⟩
    have hfind : Nat.find hex' = m := (Nat.find_eq_iff hex').2
      ⟨hspec, fun k hk' hr => Nat.find_min hex (show k + 1 < Nat.find hex by omega)
        (by rwa [iterate_succ_apply])⟩
    rw [tailGap, tailGap, dif_pos hex', dif_pos hex, hfind, hm, iterate_succ_apply]
  · have hex' : ¬ ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] (Y.turn e)) := fun ⟨n, hn⟩ =>
      hex ⟨n + 1, by rwa [iterate_succ_apply]⟩
    rw [tailGap, tailGap, dif_neg hex', dif_neg hex, hface]

/-- The height at the head of a dart off the rim is that at the tail of the next. -/
theorem depth_next (h : IsRefinement cell path face) {e : Fin Y.size} (hk : Y.kind e = .lake)
    (he : ¬ Y.IsRim cell path e) :
    depth P hP cell path face (Y.next e) = depth P hP cell path face (Y.boundaryMate e) := by
  have := h.tailGap_turn (P := P) (hP := hP) (h.kind_mate e hk)
    (fun hr => he (h.isRim_boundaryMate_iff.1 hr))
  rw [turn_apply, boundaryMate_boundaryMate] at this
  rw [depth, depth, this]

section Depth

variable (hd : P.IsDepth hP)
include hd

/-- The base of a region is at depth zero in it. -/
theorem baseGap_spec (a : Fin X.size) :
    hP (baseGap P hP a) = 0 ∧ X.SameRegion a (baseGap P hP a).1 := by
  classical
  have hex : ∃ x : Place P.count,
      (⟦x.1⟧ : Quotient (Perm.SameCycle.setoid X.next)) = ⟦a⟧ ∧ hP x = 0 := by
    obtain ⟨x, hx, h0⟩ := hd.exists_zero a
    exact ⟨x, Quotient.sound hx.symm, h0⟩
  rw [baseGap, baseGapOf, dif_pos hex]
  exact ⟨hex.choose_spec.2, (Quotient.exact hex.choose_spec.1).symm⟩

/-- The gap of a level is at that height, in the region. -/
theorem levelGap_spec (K : Place P.count) {l : ℕ} (hl : (l : ℤ) ≤ hP K) :
    hP (levelGap P hP K l) = l ∧ X.SameRegion K.1 (levelGap P hP K l).1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · rw [levelGap, if_pos rfl]
    exact baseGap_spec hd K.1
  · have hex : ∃ q, IsHeight.IsFall hP K ((l : ℤ) - 1) q :=
      hd.exists_isFall (by omega) (by omega)
    rw [levelGap, if_neg hpos.ne', dif_pos hex]
    have hv := hd.height.apply_fall hex.choose_spec
    exact ⟨by omega, IsHeight.IsFall.sameRegion hex.choose_spec⟩

/-- The gap of the level of a gap is on its face. -/
theorem faceSetoid_levelGap (K : Place P.count) :
    P.faceSetoid (levelGap P hP K (hP K).toNat) K := by
  have hK := hd.nonneg K
  obtain ⟨hv, hr⟩ := levelGap_spec hd K (l := (hP K).toNat) (by omega)
  rcases Nat.eq_zero_or_pos (hP K).toNat with e | hpos
  · refine hd.faceSetoid_of_eq_zero hr.symm ?_ (by omega)
    rw [hv, e]
    rfl
  · have hex : ∃ q, IsHeight.IsFall hP K (((hP K).toNat : ℤ) - 1) q :=
      hd.exists_isFall (by omega) (by omega)
    rw [levelGap, if_neg hpos.ne', dif_pos hex]
    exact P.faceSetoid.iseqv.symm (hd.faceSetoid_before hex.choose_spec (by omega))

/-- Two levels next to one another meet at a point. -/
theorem exists_levelGap_succ (K : Place P.count) {l : ℕ} (hl : (l : ℤ) + 1 ≤ hP K) :
    ∃ q : Point P.count, P.faceSetoid (levelGap P hP K (l + 1)) q.before ∧
      P.faceSetoid (levelGap P hP K l) q.place := by
  have hex : ∃ q, IsHeight.IsFall hP K (((l + 1 : ℕ) : ℤ) - 1) q :=
    hd.exists_isFall (by omega) (by omega)
  have hq := hex.choose_spec
  have hv := hd.height.apply_fall hq
  refine ⟨hex.choose, ?_, ?_⟩
  · rw [levelGap, if_neg (Nat.succ_ne_zero l), dif_pos hex]
  obtain ⟨hl0, hreg⟩ := levelGap_spec hd K (l := l) (by omega)
  have hregq : X.SameRegion K.1 hex.choose.place.1 := IsHeight.IsFall.sameRegion hq
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · exact hd.faceSetoid_of_eq_zero (hreg.symm.trans hregq) hl0 (by omega)
  · have hex' : ∃ r, IsHeight.IsFall hP K ((l : ℤ) - 1) r :=
      hd.exists_isFall (by omega) (by omega)
    obtain ⟨r, hr⟩ := hd.exists_isFall (x := hex.choose.place) (l := (l : ℤ) - 1) (by omega)
      (by omega)
    obtain ⟨n, hn, habove, -⟩ := hq
    have hKr : IsHeight.IsFall hP K ((l : ℤ) - 1) r := by
      refine IsHeight.IsFall.prepend (m := n + 1) ?_ (fun j hj => ?_) hr
      · rw [iterate_succ_apply', hn, succPlace_before]
      · rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · have := habove j (by omega)
          omega
        · rw [iterate_succ_apply', hn, succPlace_before]
          omega
    rw [levelGap, if_neg hpos.ne', dif_pos hex', IsHeight.isFall_unique hex'.choose_spec hKr]
    exact P.faceSetoid.iseqv.symm (hd.faceSetoid_before hr (by omega))

end Depth

/-- The gap at a rim dart is on its owner. -/
theorem fst_startGap (e : Fin Y.size) :
    (startGap P cell path face e).1 = owner cell path face e := by
  simp only [startGap]
  split <;> rfl

/-- The rim gap at the tail of a rim dart is its own. -/
theorem tailGap_of_isRim {e : Fin Y.size} (he : Y.IsRim cell path e) :
    tailGap P hP cell path face e = startGap P cell path face e := by
  classical
  have hex : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] e) := ⟨0, he⟩
  rw [tailGap, dif_pos hex, (Nat.find_eq_zero hex).2 he, iterate_zero, id]

/-- Turning after a dart of the rim finds the next. -/
theorem tailGap_of_isRimStep {e e' : Fin Y.size}
    (hs : Y.IsRimStep (Y.IsRim cell path) e e') :
    tailGap P hP cell path face (Y.next e) = startGap P cell path face e' := by
  classical
  obtain ⟨n, hn, hr, hmin⟩ := hs
  have hex : ∃ m, Y.IsRim cell path ((⇑Y.turn)^[m] (Y.next e)) := ⟨n, hn.symm ▸ hr⟩
  rw [tailGap, dif_pos hex, (Nat.find_eq_iff hex).2 ⟨hn.symm ▸ hr, hmin⟩, hn]

/-- Turning off the rim stays in the region. -/
theorem sameRegion_face_turn (h : IsRefinement cell path face) {e : Fin Y.size}
    (hk : Y.kind e = .lake) (he : ¬ Y.IsRim cell path e) :
    X.SameRegion (face e) (face (Y.turn e)) := by
  rw [turn_apply]
  exact (h.face_mate e hk he).trans (h.face_next (Y.boundaryMate e) (h.kind_mate e hk))

/-- The gap at the tail of a lake is in its region. -/
theorem sameRegion_tailGap (h : IsRefinement cell path face) (hd : P.IsDepth hP)
    {e : Fin Y.size} (hk : Y.kind e = .lake) :
    X.SameRegion (face e) (tailGap P hP cell path face e).1 := by
  classical
  by_cases hex : ∃ n, Y.IsRim cell path ((⇑Y.turn)^[n] e)
  · have key : ∀ m ≤ Nat.find hex, Y.kind ((⇑Y.turn)^[m] e) = .lake ∧
        X.SameRegion (face e) (face ((⇑Y.turn)^[m] e)) := by
      intro m hm
      induction m with
      | zero => exact ⟨hk, Perm.SameCycle.refl _ _⟩
      | succ m ih =>
        obtain ⟨ihk, ihr⟩ := ih (by omega)
        have hnr := Nat.find_min hex (show m < Nat.find hex by omega)
        rw [iterate_succ_apply']
        refine ⟨?_, ihr.trans (h.sameRegion_face_turn ihk hnr)⟩
        rw [turn_apply, next_apply, Y.kind_next]
        exact h.kind_mate _ ihk
    obtain ⟨hk', hr⟩ := key _ le_rfl
    obtain ⟨a, ha, hmem⟩ := Nat.find_spec hex
    rw [tailGap, dif_pos hex, fst_startGap, h.owner_eq ha hmem]
    exact hr.trans (h.face_path a ha _ hmem).symm
  · rw [tailGap, dif_neg hex]
    exact (baseGap_spec hd _).2

/-- The depth is the height at the tail. -/
theorem coe_depth (hd : P.IsDepth hP) (e : Fin Y.size) :
    (depth P hP cell path face e : ℤ) = hP (tailGap P hP cell path face e) :=
  Int.toNat_of_nonneg (hd.nonneg _)

/-- The numbers of points agree at an edge of the lakes. -/
theorem refCount_boundaryMate (h : IsRefinement cell path face) (e : Fin Y.size) :
    refCount P hP cell path face (Y.boundaryMate e) = refCount P hP cell path face e := by
  by_cases he : Y.IsRim cell path e
  · obtain ⟨a, ha, hmem⟩ := he
    have hmem' : Y.boundaryMate e ∈ path (X.flip a) := by
      rw [h.path_flip a ha, List.mem_map]
      exact ⟨e, List.mem_reverse.2 hmem, rfl⟩
    have hseg : segDart path (X.flip a) = (segDart path a).map Y.boundaryMate := by
      have hne := X.flip_ne a
      simp only [segDart, X.flip_flip, h.path_flip a ha, List.head?_map, List.getLast?_map,
        List.head?_reverse, List.getLast?_reverse]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [if_pos hlt, if_neg (not_lt.2 hlt.le)]
      · rw [if_neg (not_lt.2 hgt.le), if_pos hgt]
    have hc := P.count_flip a
    simp only [refCount, if_pos (show Y.IsRim cell path e from ⟨a, ha, hmem⟩),
      if_pos (show Y.IsRim cell path (Y.boundaryMate e) from
        ⟨X.flip a, (h.cell_flip a).2 ha, hmem'⟩),
      h.owner_eq ha hmem, h.owner_eq ((h.cell_flip a).2 ha) hmem', hseg]
    cases segDart path a with
    | none => simp
    | some z => simp [(Involutive.injective (boundaryMate_boundaryMate (C := Y))).eq_iff, hc]
  · have he' := mt h.isRim_boundaryMate_iff.1 he
    simp only [refCount, if_neg he, if_neg he', boundaryMate_boundaryMate]
    omega

/-- The start gap of a dart of a path. -/
theorem startGap_eq (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a)
    {e : Fin Y.size} (he : e ∈ path a) :
    startGap P cell path face e =
      if (path a).head? = some e ∨ ¬ a < X.flip a then ⟨a, 0⟩ else ⟨a, Fin.last _⟩ := by
  have ho := h.owner_eq ha he
  subst ho
  rfl

/-- The gaps of a dart of a path. -/
theorem refGap_rim (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a)
    {e : Fin Y.size} (he : e ∈ path a) (i : ℕ) :
    refGap P hP cell path face e i =
      if segDart path a = some e then ⟨a, ⟨min i (P.count a), by omega⟩⟩
      else startGap P cell path face e := by
  have hr : Y.IsRim cell path e := ⟨a, ha, he⟩
  have ho := h.owner_eq ha he
  subst ho
  rw [refGap, if_pos hr]

/-- The number of points of a dart of a path. -/
theorem refCount_rim (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a)
    {e : Fin Y.size} (he : e ∈ path a) :
    refCount P hP cell path face e = if segDart path a = some e then P.count a else 0 := by
  rw [refCount, if_pos (show Y.IsRim cell path e from ⟨a, ha, he⟩), h.owner_eq ha he]

/-- The gap at the tail of a dart is on the face of that at the tail. -/
theorem faceSetoid_refGap_zero (h : IsRefinement cell path face) (hd : P.IsDepth hP)
    (e : Fin Y.size) :
    P.faceSetoid (refGap P hP cell path face e 0) (tailGap P hP cell path face e) := by
  by_cases he : Y.IsRim cell path e
  · refine Eq.subst (motive := fun z => P.faceSetoid (refGap P hP cell path face e 0) z)
      (tailGap_of_isRim he).symm ?_
    obtain ⟨a, ha, hmem⟩ := he
    rw [h.refGap_rim ha hmem, h.startGap_eq ha hmem]
    by_cases hseg : segDart path a = some e
    swap
    · rw [if_neg hseg]
    rw [if_pos hseg, if_pos]
    · exact (Place.ext_val rfl (by simp) : (⟨a, ⟨min 0 (P.count a), by omega⟩⟩ :
          Place P.count) =
        ⟨a, 0⟩) ▸ P.faceSetoid.iseqv.refl _
    · by_cases hlt : a < X.flip a
      · exact .inl (by rwa [segDart, if_pos hlt] at hseg)
      · exact .inr hlt
  · simp only [refGap, if_neg he, if_pos (Nat.zero_le _), Nat.sub_zero]
    exact faceSetoid_levelGap hd _

/-- The gap at the head of a dart is on the face of that at the tail of the next. -/
theorem faceSetoid_refGap_last (h : IsRefinement cell path face) (hd : P.IsDepth hP)
    {e : Fin Y.size} (hk : Y.kind e = .lake) :
    P.faceSetoid (refGap P hP cell path face e (refCount P hP cell path face e))
      (tailGap P hP cell path face (Y.next e)) := by
  by_cases he : Y.IsRim cell path e
  swap
  · have hn := h.depth_next (P := P) (hP := hP) hk he
    have htail : depth P hP cell path face (Y.next e) =
        (hP (tailGap P hP cell path face (Y.next e))).toNat := rfl
    simp only [refGap, refCount, if_neg he]
    split
    · next hle =>
      have hz : depth P hP cell path face (Y.boundaryMate e) = 0 := by omega
      obtain ⟨hv, hr⟩ := levelGap_spec hd (tailGap P hP cell path face e)
        (l := depth P hP cell path face e -
          (depth P hP cell path face e + depth P hP cell path face (Y.boundaryMate e)))
        (by have := coe_depth hd (cell := cell) (path := path) (face := face) e; omega)
      refine hd.faceSetoid_of_eq_zero ?_ (by omega) ?_
      · exact hr.symm.trans ((h.sameRegion_tailGap hd hk).symm.trans ((h.face_next e hk).trans
          (h.sameRegion_tailGap hd (by rwa [next_apply, Y.kind_next]))))
      · rw [← coe_depth hd, hn, hz]
        rfl
    · rw [Nat.add_sub_cancel_left, ← hn, htail]
      exact faceSetoid_levelGap hd _
  · obtain ⟨a, ha, hmem⟩ := he
    have hrim : Y.IsRim cell path e := ⟨a, ha, hmem⟩
    have ho := h.owner_eq ha hmem
    have hlast : P.faceSetoid (⟨a, Fin.last _⟩ : Place P.count) ⟨X.next a, 0⟩ := by
      refine Relation.EqvGen.rel _ _ ?_
      simp [Pattern.nextGap]
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.1 hmem
    have hnd := h.nodup_path a ha
    have hhead : (path a).head? = some e ↔ i = 0 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj, ← hei,
        hnd.getElem_inj_iff]
      exact eq_comm
    have htail : (path a).getLast? = some e ↔ i + 1 = (path a).length := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj, ← hei,
        hnd.getElem_inj_iff]
      omega
    have hμ : refGap P hP cell path face e (refCount P hP cell path face e) =
        if a < X.flip a then ⟨a, Fin.last _⟩
        else if i + 1 = (path a).length then ⟨a, Fin.last _⟩ else ⟨a, 0⟩ := by
      rw [h.refGap_rim ha hmem, h.refCount_rim ha hmem, h.startGap_eq ha hmem]
      by_cases hlt : a < X.flip a
      · simp only [segDart, hlt, if_true, not_true, or_false, hhead]
        split
        · exact Place.ext_val rfl (by simp)
        · rfl
      · simp only [segDart, hlt, if_false, not_false_eq_true, or_true, if_true, htail]
        split
        · exact Place.ext_val rfl (by simp)
        · rfl
    rw [hμ]
    rcases Nat.lt_or_eq_of_le hi with hi' | hi'
    · have hz : ((path a)[i]'hi, (path a)[i + 1]'hi') ∈ (path a).zip (path a).tail := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp⟩
      have hstep := h.step a ha _ hz
      simp only [hei] at hstep
      have hhead' : ¬ (path a).head? = some ((path a)[i + 1]'hi') := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
          hnd.getElem_inj_iff]
        omega
      rw [tailGap_of_isRimStep hstep]
      rw [h.startGap_eq ha (List.getElem_mem hi'),
        if_neg (show ¬ i + 1 = (path a).length by omega)]
      by_cases hlt : a < X.flip a <;>
        simp only [hhead', hlt, if_true, if_false, false_or, not_true, not_false_eq_true] <;>
        exact P.faceSetoid.iseqv.refl _
    · have hb := h.path_ne_nil _ ((h.cell_next a).2 ha)
      have hmem' := List.head_mem hb
      have hstep := h.step_next a ha e (htail.2 hi') _ (List.head?_eq_some_head hb)
      rw [tailGap_of_isRimStep hstep]
      rw [h.startGap_eq ((h.cell_next a).2 ha) hmem',
        if_pos (show _ ∨ ¬ X.next a < X.flip (X.next a)
          from .inl (List.head?_eq_some_head hb)),
        if_pos (show i + 1 = (path a).length from hi'), ite_self]
      exact hlast

/-- A gap of a lake stands for one in the region of the lake. -/
theorem sameRegion_refGap (h : IsRefinement cell path face) (hd : P.IsDepth hP) {e : Fin Y.size}
    (hk : Y.kind e = .lake) (i : ℕ) (hi : i ≤ refCount P hP cell path face e) :
    X.SameRegion (face e) (refGap P hP cell path face e i).1 := by
  by_cases he : Y.IsRim cell path e
  · obtain ⟨a, ha, hmem⟩ := he
    rw [h.refGap_rim ha hmem]
    split
    · exact (h.face_path a ha e hmem).symm
    · rw [fst_startGap, h.owner_eq ha hmem]
      exact (h.face_path a ha e hmem).symm
  · have ht := coe_depth hd (cell := cell) (path := path) (face := face) e
    rw [refCount, if_neg he] at hi
    simp only [refGap, if_neg he]
    split
    · exact (h.sameRegion_tailGap hd hk).trans (levelGap_spec hd _ (by omega)).2
    · have hk' : Y.kind (Y.next e) = .lake := by rwa [next_apply, Y.kind_next]
      have hn := h.depth_next (P := P) (hP := hP) hk he
      have ht' := coe_depth hd (cell := cell) (path := path) (face := face) (Y.next e)
      exact (h.face_next e hk).trans ((h.sameRegion_tailGap hd hk').trans
        (levelGap_spec hd _ (by omega)).2)

/-- **A point of the lakes stands for a point of the cell**: the gaps on its two sides are on the
faces on the two sides of one point, either way round. -/
theorem exists_refGap_succ (h : IsRefinement cell path face) (hd : P.IsDepth hP)
    {e : Fin Y.size} (hk : Y.kind e = .lake) {i : ℕ} (hi : i < refCount P hP cell path face e) :
    ∃ q : Point P.count,
      (P.faceSetoid (refGap P hP cell path face e i) q.before ∧
        P.faceSetoid (refGap P hP cell path face e (i + 1)) q.place) ∨
      (P.faceSetoid (refGap P hP cell path face e (i + 1)) q.before ∧
        P.faceSetoid (refGap P hP cell path face e i) q.place) := by
  by_cases he : Y.IsRim cell path e
  · obtain ⟨a, ha, hmem⟩ := he
    rw [h.refCount_rim ha hmem] at hi
    split at hi
    swap
    · omega
    next hseg =>
    refine ⟨⟨a, ⟨i, hi⟩⟩, .inl ?_⟩
    rw [h.refGap_rim ha hmem, h.refGap_rim ha hmem, if_pos hseg, if_pos hseg,
      show (⟨a, ⟨min i (P.count a), by omega⟩⟩ : Place P.count) =
        Point.before ⟨a, ⟨i, hi⟩⟩ from Place.ext_val rfl (by simp [Point.before]; omega),
      show (⟨a, ⟨min (i + 1) (P.count a), by omega⟩⟩ : Place P.count) =
        Point.place ⟨a, ⟨i, hi⟩⟩ from Place.ext_val rfl (by simp [Point.place]; omega)]
    exact ⟨P.faceSetoid.iseqv.refl _, P.faceSetoid.iseqv.refl _⟩
  rw [refCount, if_neg he] at hi
  have ht := coe_depth hd (cell := cell) (path := path) (face := face) e
  simp only [refGap, if_neg he]
  rcases Nat.lt_or_ge i (depth P hP cell path face e) with hlt | hge
  · rw [if_pos hlt.le, if_pos (show i + 1 ≤ _ from hlt),
      show depth P hP cell path face e - i = depth P hP cell path face e - (i + 1) + 1 by omega]
    obtain ⟨q, h₁, h₂⟩ := exists_levelGap_succ hd (tailGap P hP cell path face e)
      (l := depth P hP cell path face e - (i + 1)) (by omega)
    exact ⟨q, .inl ⟨h₁, h₂⟩⟩
  have hk' : Y.kind (Y.next e) = .lake := by rwa [next_apply, Y.kind_next]
  have hn := h.depth_next (P := P) (hP := hP) hk he
  have ht' := coe_depth hd (cell := cell) (path := path) (face := face) (Y.next e)
  obtain ⟨q, h₁, h₂⟩ := exists_levelGap_succ hd (tailGap P hP cell path face (Y.next e))
    (l := i - depth P hP cell path face e) (by omega)
  refine ⟨q, .inr ⟨?_, ?_⟩⟩
  · rwa [if_neg (show ¬ i + 1 ≤ depth P hP cell path face e by omega),
      show i + 1 - depth P hP cell path face e = i - depth P hP cell path face e + 1 by omega]
  split
  · next hle =>
    obtain ⟨v, r⟩ := levelGap_spec hd (tailGap P hP cell path face e)
      (l := depth P hP cell path face e - i) (by omega)
    obtain ⟨v', r'⟩ := levelGap_spec hd (tailGap P hP cell path face (Y.next e))
      (l := i - depth P hP cell path face e) (by omega)
    refine P.faceSetoid.iseqv.trans (hd.faceSetoid_of_eq_zero ?_ (by omega) (by omega)) h₂
    exact r.symm.trans ((h.sameRegion_tailGap hd hk).symm.trans
      ((h.face_next e hk).trans ((h.sameRegion_tailGap hd hk').trans r')))
  · exact h₂

/-- **The gaps at an edge off the rim stand for one gap.** -/
theorem refGap_boundaryMate_of_not_isRim (h : IsRefinement cell path face) (hd : P.IsDepth hP)
    {e : Fin Y.size} (hk : Y.kind e = .lake) (he : ¬ Y.IsRim cell path e) {i : ℕ}
    (hi : i ≤ refCount P hP cell path face e) :
    refGap P hP cell path face (Y.boundaryMate e) (refCount P hP cell path face e - i) =
      refGap P hP cell path face e i := by
  have hm : ¬ Y.IsRim cell path (Y.boundaryMate e) := mt h.isRim_boundaryMate_iff.1 he
  have hkm := h.kind_mate e hk
  have e₁ : tailGap P hP cell path face (Y.next (Y.boundaryMate e)) =
      tailGap P hP cell path face e := by rw [← turn_apply]; exact h.tailGap_turn hk he
  have e₂ : tailGap P hP cell path face (Y.next e) =
      tailGap P hP cell path face (Y.boundaryMate e) := by
    have := h.tailGap_turn (P := P) (hP := hP) hkm hm
    rwa [turn_apply, boundaryMate_boundaryMate] at this
  rw [refCount, if_neg he] at hi ⊢
  simp only [refGap, if_neg he, if_neg hm, e₁, e₂]
  rcases lt_trichotomy i (depth P hP cell path face e) with hlt | rfl | hgt
  · rw [if_pos hlt.le, if_neg (by omega)]
    congr 1
    omega
  · rw [if_pos le_rfl, if_pos (by omega), Nat.sub_self, Nat.add_sub_cancel_left, Nat.sub_self,
      levelGap, levelGap, if_pos rfl, if_pos rfl]
    exact baseGap_congr P hP ((h.sameRegion_tailGap hd hkm).symm.trans
      ((h.face_mate e hk he).symm.trans (h.sameRegion_tailGap hd hk)))
  · rw [if_neg (not_le.2 hgt), if_pos (by omega)]
    congr 1
    omega

/-- **The gaps at an edge of the rim stand for the gaps at one edge of the cell.** -/
theorem refGap_boundaryMate_of_isRim (h : IsRefinement cell path face)
    {e : Fin Y.size} (he : Y.IsRim cell path e) {i : ℕ}
    (hi : i ≤ refCount P hP cell path face e) :
    refGap P hP cell path face (Y.boundaryMate e) (refCount P hP cell path face e - i) =
      P.reverseGap X.flip P.count_flip (refGap P hP cell path face e i) := by
  obtain ⟨a, ha, hmem⟩ := he
  have ha' := (h.cell_flip a).2 ha
  have hmem' : Y.boundaryMate e ∈ path (X.flip a) := by
    rw [h.path_flip a ha, List.mem_map]
    exact ⟨e, List.mem_reverse.2 hmem, rfl⟩
  rw [h.refCount_rim ha hmem] at hi ⊢
  rw [h.refGap_rim ha hmem, h.refGap_rim ha' hmem', h.startGap_eq ha hmem,
    h.startGap_eq ha' hmem']
  have hc := P.count_flip a
  have hne := X.flip_ne a
  simp only [segDart, X.flip_flip, h.path_flip a ha, List.head?_map, List.getLast?_map,
    List.head?_reverse, List.getLast?_reverse] at hi ⊢
  have key : ∀ o : Option (Fin Y.size),
      (o.map Y.boundaryMate = some (Y.boundaryMate e)) ↔ o = some e := by
    intro o
    cases o with
    | none => simp
    | some z => simp [(Involutive.injective (boundaryMate_boundaryMate (C := Y))).eq_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : ¬ a < X.flip a := not_lt.2 hlt.le
    simp only [hlt, hlt', if_true, if_false, not_true, not_false_eq_true, or_true, or_false,
      key] at hi ⊢
    split
    · next hh =>
      rw [if_pos hh] at hi
      exact Place.ext_val rfl (by simp [Pattern.reverseGap]; omega)
    · next hh =>
      exact Place.ext_val rfl (by simp [Pattern.reverseGap]; omega)
  · have hlt' : ¬ X.flip a < a := not_lt.2 hgt.le
    simp only [hgt, hlt', if_true, if_false, not_true, not_false_eq_true, or_true, or_false,
      key] at hi ⊢
    split
    · next hh =>
      rw [if_pos hh] at hi
      exact Place.ext_val rfl (by simp [Pattern.reverseGap]; omega)
    · next hh =>
      exact Place.ext_val rfl (by simp [Pattern.reverseGap])

end NormalSurfaces.Knottedness.PatternedComplex.IsRefinement
