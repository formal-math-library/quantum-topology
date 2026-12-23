/-
The gaps of a refinement and the gaps of the cell they stand for.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.PartPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Gaps in a refinement

Let the lakes of a refinement carry the points counted by the depth of a pattern on the cell, with
the arcs of that depth. Steps along the rims of their faces and across edges off the rim keep the
face of the cell a gap stands for. Below a height every gap has a fall, and the gap before the fall
is joined to it.

## Main definitions

* `PatternedComplex.IsRefinement.IsRefinedStep`: a step inside a refined face.
* `PatternedComplex.IsRefinement.standsFor`: the gap of the cell a gap stands for.
* `PatternedComplex.IsRefinement.Setup`: a refinement with the counts and heights of a depth.

## Main results

* `PatternedComplex.IsRefinement.exists_refGap_eq`: every gap of the cell is on the rim.
* `PatternedComplex.IsRefinement.Setup.eqvGen_fallGap`: a gap is joined to its fall.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

namespace IsRefinement

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}

/-- A step inside a refined face: along the rim of a face of the refinement, or across an edge off
the rim of the cell. -/
def IsRefinedStep (Q : Y.Pattern) (cell : Fin X.size → Prop)
    (path : Fin X.size → List (Fin Y.size)) (u v : Place Q.count) : Prop :=
  Y.kind u.1 = .lake ∧ (v = Q.nextGap u ∨ (¬ Y.IsRim cell path u.1 ∧ v = Q.mateGap u))

variable {P : X.Pattern} {hP : Place P.count → ℤ} {Q : Y.Pattern}

/-- The gap of the cell a gap stands for. -/
noncomputable abbrev standsFor (P : X.Pattern) (hP : Place P.count → ℤ)
    (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (x : Place Q.count) : Place P.count :=
  refGap P hP cell path face x.1 x.2

/-- A gap of the rim on the end edge of the path of a gap of the cell, with the same number. -/
def IsLift (path : Fin X.size → List (Fin Y.size)) (K : Place P.count)
    (z : Place Q.count) : Prop :=
  segDart path K.1 = some z.1 ∧ z.2.1 = K.2.1

/-- A refinement with the counts and the heights of a depth on the cell. -/
structure Setup (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (P : X.Pattern) (hP : Place P.count → ℤ) (Q : Y.Pattern)
    (H : Place Q.count → ℤ) : Prop where
  /-- The faces of the refinement lie over the cell. -/
  refinement : IsRefinement cell path face
  /-- The depth of the pattern on the cell. -/
  isDepth : P.IsDepth hP
  /-- The counts are those of the depth. -/
  count : ∀ e, Y.kind e = .lake → Q.count e = refCount P hP cell path face e
  /-- A height. -/
  height : IsHeight H
  /-- The arcs are those of the height. -/
  arc : ∀ p, Q.arc p = height.arcFun p
  /-- In the lakes the height is that of the gap stood for. -/
  apply : ∀ x : Place Q.count, Y.kind x.1 = .lake → H x = hP (standsFor P hP cell path face x)

/-- A cell is whole regions. -/
theorem cell_of_sameRegion (h : IsRefinement cell path face) {a b : Fin X.size} (ha : cell a)
    (hab : X.SameRegion a b) : cell b := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (h.cell_next _).2 (ih ⟨n, by simp⟩)

/-- Lakes of one region are in one region of the cell. -/
theorem sameRegion_face (h : IsRefinement cell path face) {e e' : Fin Y.size}
    (he : Y.kind e = .lake) (hee : Y.SameRegion e e') : X.SameRegion (face e) (face e') := by
  obtain ⟨n, rfl⟩ := hee.exists_nat_pow_eq
  induction n with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine (ih ⟨n, by simp⟩).trans ?_
    rw [pow_succ', Perm.mul_apply]
    exact h.face_next _ ((Y.kind_eq_of_sameRegion (d := e) ⟨n, by simp⟩).trans he)

/-- The end edge of a path is in it. -/
theorem exists_segDart (h : IsRefinement cell path face) {a : Fin X.size} (ha : cell a) :
    ∃ e, segDart path a = some e ∧ e ∈ path a := by
  have hne := h.path_ne_nil a ha
  rw [segDart]
  split
  · exact ⟨_, List.head?_eq_some_head hne, List.head_mem hne⟩
  · exact ⟨_, List.getLast?_eq_some_getLast hne, List.getLast_mem hne⟩

/-- **Every gap of the cell is seen on the rim.** -/
theorem exists_refGap_eq (h : IsRefinement cell path face)
    (hcount : ∀ e, Y.kind e = .lake → Q.count e = refCount P hP cell path face e)
    {z : Place P.count} (hz : cell z.1) :
    ∃ x : Place Q.count, Y.IsRim cell path x.1 ∧ refGap P hP cell path face x.1 x.2 = z := by
  obtain ⟨e, hseg, hmem⟩ := h.exists_segDart hz
  have hc : Q.count e = P.count z.1 := by
    rw [hcount e (h.kind_path _ hz e hmem), h.refCount_rim hz hmem, if_pos hseg]
  refine ⟨⟨e, ⟨z.2.1, by rw [hc]; exact z.2.2⟩⟩, ⟨_, hz, hmem⟩, ?_⟩
  rw [h.refGap_rim hz hmem, if_pos hseg]
  exact Place.ext_val rfl (min_eq_left (Nat.le_of_lt_succ z.2.2))

namespace Setup

variable {H : Place Q.count → ℤ} (s : Setup cell path face P hP Q H)
include s

/-- The height on lakes is never negative. -/
theorem apply_nonneg {x : Place Q.count} (hx : Y.kind x.1 = .lake) : 0 ≤ H x := by
  rw [s.apply x hx]
  exact s.isDepth.nonneg _

/-- A gap stands for one in the region of its lake. -/
theorem sameRegion_standsFor {x : Place Q.count} (hx : Y.kind x.1 = .lake) :
    X.SameRegion (face x.1) (standsFor P hP cell path face x).1 :=
  s.refinement.sameRegion_refGap s.isDepth hx _ (by
    rw [← s.count _ hx]
    exact Nat.le_of_lt_succ x.2.2)

/-- A corner stands for one face. -/
theorem standsFor_corner {e : Fin Y.size} (he : Y.kind e = .lake) :
    P.faceSetoid (standsFor (Q := Q) P hP cell path face ⟨e, Fin.last _⟩)
      (standsFor (Q := Q) P hP cell path face ⟨Y.next e, 0⟩) := by
  have h₁ := s.refinement.faceSetoid_refGap_last (P := P) (hP := hP) s.isDepth he
  rw [← s.count e he] at h₁
  exact P.faceSetoid.iseqv.trans h₁
    (P.faceSetoid.iseqv.symm (s.refinement.faceSetoid_refGap_zero s.isDepth _))

/-- A point stands for one of the cell. -/
theorem standsFor_point {p : Point Q.count} (hp : Y.kind p.1 = .lake) :
    ∃ q : Point P.count,
      (P.faceSetoid (standsFor P hP cell path face p.before) q.before ∧
        P.faceSetoid (standsFor P hP cell path face p.place) q.place) ∨
      (P.faceSetoid (standsFor P hP cell path face p.place) q.before ∧
        P.faceSetoid (standsFor P hP cell path face p.before) q.place) :=
  s.refinement.exists_refGap_succ s.isDepth hp (i := p.2.1) (by
    rw [← s.count _ hp]
    exact p.2.2)

/-- An edge off the rim stands for one gap. -/
theorem standsFor_mateGap {x : Place Q.count} (hx : Y.kind x.1 = .lake)
    (hr : ¬ Y.IsRim cell path x.1) :
    standsFor P hP cell path face (Q.mateGap x) = standsFor P hP cell path face x := by
  have hle : x.2.1 ≤ refCount P hP cell path face x.1 := by
    rw [← s.count _ hx]
    exact Nat.le_of_lt_succ x.2.2
  refine Eq.trans ?_ (s.refinement.refGap_boundaryMate_of_not_isRim s.isDepth hx hr hle)
  exact congrArg₂ (refGap P hP cell path face) (Q.fst_mateGap x)
    ((Q.val_mateGap x).trans (congrArg (· - x.2.1) (s.count _ hx)))

/-- A step that stays above a value keeps the fall to it. -/
theorem isFall_succPlace {x : Place Q.count} (hx : Y.kind x.1 = .lake) {l : ℤ}
    (hl : 0 ≤ l) (h₀ : l < H x) (h₁ : l < H (succPlace Q.count x)) {r : Point P.count} :
    IsHeight.IsFall hP (standsFor P hP cell path face (succPlace Q.count x)) l r ↔
      IsHeight.IsFall hP (standsFor P hP cell path face x) l r := by
  rw [s.apply x hx] at h₀
  rw [s.apply _ (by rw [Y.kind_eq_of_sameRegion (sameRegion_succPlace x)]; exact hx)] at h₁
  rcases succPlace_eq_corner_or_place x with ⟨e, e'⟩ | ⟨p, rfl, e'⟩
  · rw [e'] at h₁ ⊢
    refine (s.isDepth.isFall_iff ?_ h₀).symm
    have := s.standsFor_corner hx
    rwa [← e] at this
  rw [e'] at h₁ ⊢
  have key : ∀ q : Point P.count, l < hP q.before → l < hP q.place →
      (IsHeight.IsFall hP q.place l r ↔ IsHeight.IsFall hP q.before l r) := by
    intro q hb hp'
    have pre : ∀ {r}, IsHeight.IsFall hP q.place l r → IsHeight.IsFall hP q.before l r :=
      fun hr => IsHeight.IsFall.prepend (m := 1) (succPlace_before q) (fun j hj => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        · exact hb
        · rw [iterate_one, succPlace_before]
          exact hp') hr
    refine ⟨pre, fun hr => ?_⟩
    obtain ⟨r', hr'⟩ := s.isDepth.exists_isFall hl hp'
    rwa [IsHeight.isFall_unique hr (pre hr')]
  obtain ⟨q, ⟨a, b⟩ | ⟨a, b⟩⟩ := s.standsFor_point (p := p) hx
  · rw [s.isDepth.isFall_iff a h₀, s.isDepth.isFall_iff b h₁]
    rw [s.isDepth.apply_eq a] at h₀
    rw [s.isDepth.apply_eq b] at h₁
    exact key q h₀ h₁
  · rw [s.isDepth.isFall_iff a h₁, s.isDepth.isFall_iff b h₀]
    rw [s.isDepth.apply_eq a] at h₁
    rw [s.isDepth.apply_eq b] at h₀
    exact (key q h₁ h₀).symm

/-- A stretch above its ends stands for one face. -/
theorem standsFor_stretch {x y : Place Q.count} {n : ℕ} (hx : Y.kind x.1 = .lake)
    (hn : (succPlace Q.count)^[n] x = y) (hy : H y = H x)
    (habove : ∀ j ≤ n, H x ≤ H ((succPlace Q.count)^[j] x)) :
    P.faceSetoid (standsFor P hP cell path face x) (standsFor P hP cell path face y) := by
  have hreg : Y.SameRegion x.1 y.1 := hn ▸ sameRegion_iterate_succPlace x n
  have hyk : Y.kind y.1 = .lake := (Y.kind_eq_of_sameRegion hreg).trans hx
  have h0 := s.apply_nonneg hx
  rcases h0.lt_or_eq with hpos | hzero
  · have key : ∀ j ≤ n, ∀ r,
        IsHeight.IsFall hP (standsFor P hP cell path face ((succPlace Q.count)^[j] x)) (H x - 1) r ↔
          IsHeight.IsFall hP (standsFor P hP cell path face x) (H x - 1) r := by
      intro j hj r
      induction j with
      | zero => rfl
      | succ j ih =>
        have a₀ := habove j (by omega)
        have a₁ := habove (j + 1) hj
        rw [iterate_succ_apply'] at a₁ ⊢
        exact (s.isFall_succPlace ((Y.kind_eq_of_sameRegion
          (sameRegion_iterate_succPlace x j)).trans hx) (by omega) (by omega) (by omega)).trans
          (ih (by omega))
    have hval := s.apply x hx
    obtain ⟨r, hr⟩ := s.isDepth.exists_isFall (x := standsFor P hP cell path face x)
      (l := H x - 1) (by omega) (by omega)
    have hr' := (key n le_rfl r).2 hr
    rw [hn] at hr'
    exact s.isDepth.faceSetoid_of_isFall hr hr' (by omega) (by rw [← s.apply y hyk]; omega)
  · refine s.isDepth.faceSetoid_of_eq_zero ?_ (by rw [← s.apply x hx]; omega)
      (by rw [← s.apply y hyk]; omega)
    exact (s.sameRegion_standsFor hx).symm.trans ((s.refinement.sameRegion_face hx hreg).trans
      (s.sameRegion_standsFor hyk))

/-- The rim of a face stands for one face. -/
theorem standsFor_nextGap {x : Place Q.count} (hx : Y.kind x.1 = .lake) :
    P.faceSetoid (standsFor P hP cell path face x)
      (standsFor P hP cell path face (Q.nextGap x)) := by
  rcases succPlace_eq_corner_or_place x with ⟨e, -⟩ | ⟨p, rfl, -⟩
  · have hn : Q.nextGap x = ⟨Y.next x.1, 0⟩ := by
      rw [Pattern.nextGap, dif_neg (by rw [e]; simp)]
    rw [hn]
    have := s.standsFor_corner hx
    rwa [← e] at this
  have hn : Q.nextGap p.before = (Q.arc p).place := dif_pos p.2.2
  rw [hn]
  obtain ⟨a, b, hp, hu, hf, ha, hb⟩ := s.height.exists_arc p
  have hv := s.height.apply_fall hf
  have hup := s.height.of_isUp hu
  have hreg := IsHeight.IsFall.sameRegion hf
  obtain ⟨m, hm, habove, -⟩ := hf
  rcases hp with hp | hp <;> subst hp <;> rw [s.arc]
  · rw [ha]
    refine s.standsFor_stretch (n := m + 2) hx ?_ (by omega) fun j hj => ?_
    · rw [iterate_succ_apply', iterate_succ_apply, succPlace_before, hm, succPlace_before]
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact le_rfl
      rcases (show j ≤ m + 1 ∨ j = m + 2 by omega) with hj' | rfl
      · rw [show j = j - 1 + 1 by omega, iterate_succ_apply, succPlace_before]
        exact (habove (j - 1) (by omega)).le
      · rw [iterate_succ_apply', iterate_succ_apply, succPlace_before, hm, succPlace_before]
        omega
  · rw [hb]
    have hak : Y.kind a.1 = .lake := (Y.kind_eq_of_sameRegion hreg.symm).trans hx
    refine P.faceSetoid.iseqv.symm (s.standsFor_stretch hak hm (by omega) fun j hj => ?_)
    have := habove j hj
    omega

/-- Steps inside refined faces keep the face. -/
theorem faceSetoid_of_eqvGen {x y : Place Q.count}
    (hxy : Relation.EqvGen (IsRefinedStep Q cell path) x y) :
    P.faceSetoid (standsFor P hP cell path face x) (standsFor P hP cell path face y) := by
  induction hxy with
  | rel u v huv =>
    obtain ⟨hu, rfl | ⟨hr, rfl⟩⟩ := huv
    · exact s.standsFor_nextGap hu
    · rw [s.standsFor_mateGap hu hr]
  | refl _ => exact P.faceSetoid.iseqv.refl _
  | symm _ _ _ ih => exact P.faceSetoid.iseqv.symm ih
  | trans _ _ _ _ _ ih ih' => exact P.faceSetoid.iseqv.trans ih ih'

omit s in
/-- The faces of a lake of the refinement are refined faces. -/
theorem eqvGen_of_faceSetoid {x y : Place Q.count} (hxy : Q.faceSetoid x y) :
    (Y.kind x.1 = .lake ↔ Y.kind y.1 = .lake) ∧
      (Y.kind x.1 = .lake → Relation.EqvGen (IsRefinedStep Q cell path) x y) := by
  induction hxy with
  | rel u v huv =>
    subst huv
    exact ⟨by rw [Q.kind_nextGap], fun hu => .rel _ _ ⟨hu, .inl rfl⟩⟩
  | refl u => exact ⟨Iff.rfl, fun _ => .refl u⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hv => .symm _ _ (ih.2 (ih.1.2 hv))⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hu => .trans _ _ _ (ih.2 hu) (ih'.2 (ih.1.1 hu))⟩

/-- Zeros of one lake are one refined face. -/
theorem eqvGen_zero_of_sameRegion {u v : Place Q.count} (hu : Y.kind u.1 = .lake)
    (hu0 : H u = 0) (hv0 : H v = 0) (huv : Y.SameRegion u.1 v.1) :
    Relation.EqvGen (IsRefinedStep Q cell path) u v := by
  obtain ⟨n, hn⟩ := exists_iterate_succPlace_eq huv
  refine (eqvGen_of_faceSetoid (s.height.faceSetoid_of_stretch s.arc hn (by omega)
    fun j _ => ?_)).2 hu
  rw [hu0]
  exact s.apply_nonneg ((Y.kind_eq_of_sameRegion (sameRegion_iterate_succPlace u j)).trans hu)

/-- The height on the tail half of an edge off the rim. -/
theorem apply_tail {e : Fin Y.size} (he : Y.kind e = .lake)
    (hr : ¬ Y.IsRim cell path e) {i : ℕ} (hi : i < Q.count e + 1)
    (hid : i ≤ depth P hP cell path face e) :
    H ⟨e, ⟨i, hi⟩⟩ = (depth P hP cell path face e : ℤ) - i := by
  rw [s.apply _ he]
  simp only [standsFor, refGap, if_neg hr, if_pos hid]
  rw [(levelGap_spec s.isDepth _ (by rw [← coe_depth s.isDepth]; omega)).1]
  omega

/-- The height on the head half of an edge off the rim. -/
theorem apply_head {e : Fin Y.size} (he : Y.kind e = .lake)
    (hr : ¬ Y.IsRim cell path e) {i : ℕ} (hi : i < Q.count e + 1)
    (hid : depth P hP cell path face e ≤ i) :
    H ⟨e, ⟨i, hi⟩⟩ = (i : ℤ) - depth P hP cell path face e := by
  rcases hid.lt_or_eq with hlt | heq
  · have hc := s.count e he
    rw [refCount, if_neg hr] at hc
    rw [s.apply _ he]
    simp only [standsFor, refGap, if_neg hr, if_neg (not_le.2 hlt)]
    rw [(levelGap_spec s.isDepth _ (by
      rw [← coe_depth s.isDepth, s.refinement.depth_next (P := P) (hP := hP) he hr]
      omega)).1]
    omega
  · rw [s.apply_tail he hr hi heq.ge]
    omega

/-- Two lakes of a refined face without heights: of one region, or joined at their zeros. -/
theorem joined_zero {e e' : Fin Y.size} (he : Y.kind e = .lake)
    (he' : Y.kind e' = .lake) (hf : X.SameRegion (face e) (face e')) :
    Y.SameRegion e e' ∨ ∃ u v : Place Q.count, Y.SameRegion e u.1 ∧ Y.SameRegion e' v.1 ∧
      Y.kind u.1 = .lake ∧ Y.kind v.1 = .lake ∧ H u = 0 ∧ H v = 0 ∧
      Relation.EqvGen (IsRefinedStep Q cell path) u v := by
  have hgen := s.refinement.face_connected e e' he he' hf
  clear hf he he'
  induction hgen with
  | rel a b hab =>
    obtain ⟨ha, rfl | ⟨hr, rfl⟩⟩ := hab
    · exact .inl ⟨1, by simp⟩
    have hc := s.count a ha
    rw [refCount, if_neg hr] at hc
    let u : Place Q.count := ⟨a, ⟨depth P hP cell path face a, by omega⟩⟩
    have hu : H u = 0 := by
      rw [s.apply_tail ha hr _ le_rfl]
      omega
    have hmk : Y.kind (Q.mateGap u).1 = .lake := by
      rw [Q.fst_mateGap]
      exact s.refinement.kind_mate _ ha
    refine .inr ⟨u, Q.mateGap u, Perm.SameCycle.refl _ _, ?_, ha, hmk, hu, ?_,
      .rel _ _ ⟨ha, .inr ⟨hr, rfl⟩⟩⟩
    · rw [Q.fst_mateGap]
      exact Perm.SameCycle.refl _ _
    · rw [s.apply _ hmk, s.standsFor_mateGap ha hr, ← s.apply u ha, hu]
  | refl a => exact .inl (Perm.SameCycle.refl _ _)
  | symm a b _ ih =>
    rcases ih with hab | ⟨u, v, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · exact .inl hab.symm
    · exact .inr ⟨v, u, h₂, h₁, h₄, h₃, h₆, h₅, .symm _ _ h₇⟩
  | trans a b c _ _ ih ih' =>
    rcases ih with hab | ⟨u, v, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · rcases ih' with hbc | ⟨u', v', h₁', h₂', rest⟩
      · exact .inl (hab.trans hbc)
      · exact .inr ⟨u', v', hab.trans h₁', h₂', rest⟩
    · rcases ih' with hbc | ⟨u', v', h₁', h₂', h₃', h₄', h₅', h₆', h₇'⟩
      · exact .inr ⟨u, v, h₁, hbc.symm.trans h₂, h₃, h₄, h₅, h₆, h₇⟩
      · exact .inr ⟨u, v', h₁, h₂', h₃, h₄', h₅, h₆',
          .trans _ _ _ h₇ (.trans _ _ _
            (s.eqvGen_zero_of_sameRegion h₄ h₆ h₅' (h₂.symm.trans h₁')) h₇')⟩

/-- Every lake of the refinement reaches zero. -/
theorem exists_zero {e : Fin Y.size} (he : Y.kind e = .lake) :
    ∃ u : Place Q.count, Y.SameRegion e u.1 ∧ H u = 0 := by
  obtain ⟨hz0, hzr⟩ := baseGap_spec (hP := hP) s.isDepth (face e)
  obtain ⟨x, hxr, hx⟩ := s.refinement.exists_refGap_eq s.count
    (s.refinement.cell_of_sameRegion (s.refinement.face_cell e he) hzr)
  have hxk := s.refinement.kind_of_isRim hxr
  have hx0 : H x = 0 := by
    rw [s.apply x hxk, standsFor, hx, hz0]
  have hreg := s.sameRegion_standsFor hxk
  rw [standsFor, hx] at hreg
  rcases s.joined_zero he hxk (hzr.trans hreg.symm) with h | ⟨u, -, hu, -, -, -, hu0, -⟩
  · exact ⟨x, h, hx0⟩
  · exact ⟨u, hu, hu0⟩

/-- Zeros of one face of the cell are one refined face. -/
theorem eqvGen_zero {x y : Place Q.count} (hx : Y.kind x.1 = .lake)
    (hy : Y.kind y.1 = .lake) (hx0 : H x = 0) (hy0 : H y = 0)
    (hf : X.SameRegion (face x.1) (face y.1)) :
    Relation.EqvGen (IsRefinedStep Q cell path) x y := by
  rcases s.joined_zero hx hy hf with h | ⟨u, v, hu, hv, -, hvk, hu0, hv0, huv⟩
  · exact s.eqvGen_zero_of_sameRegion hx hx0 hy0 h
  · exact .trans _ _ _ (s.eqvGen_zero_of_sameRegion hx hx0 hu0 hu) (.trans _ _ _ huv
      (s.eqvGen_zero_of_sameRegion hvk hv0 hy0 hv.symm))

open Classical in
/-- The gap before the fall to a value. -/
noncomputable def fallGap (_ : Setup cell path face P hP Q H) (l : ℤ)
    (x : Place Q.count) : Place Q.count :=
  if hq : ∃ q, IsHeight.IsFall H x l q then hq.choose.before else x

/-- The gap of a fall. -/
theorem fallGap_eq {l : ℤ} {x : Place Q.count} {q : Point Q.count}
    (hq : IsHeight.IsFall H x l q) : s.fallGap l x = q.before := by
  rw [fallGap, dif_pos ⟨q, hq⟩, IsHeight.isFall_unique (Exists.choose_spec ⟨q, hq⟩) hq]

/-- A gap of a lake above a value has a fall to it. -/
theorem exists_isFall {l : ℤ} (hl : 0 ≤ l) {x : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hlx : l < H x) : ∃ q, IsHeight.IsFall H x l q := by
  obtain ⟨u, hu, hu0⟩ := s.exists_zero hx
  exact s.height.exists_isFall hu hlx (by omega)

/-- A step above the value keeps the fall. -/
theorem fallGap_succPlace {l : ℤ} (hl : 0 ≤ l) {x : Place Q.count}
    (hx : Y.kind x.1 = .lake) (h₀ : l < H x) (h₁ : l < H (succPlace Q.count x)) :
    s.fallGap l (succPlace Q.count x) = s.fallGap l x := by
  obtain ⟨q, hq⟩ := s.exists_isFall hl
    ((Y.kind_eq_of_sameRegion (sameRegion_succPlace x)).trans hx) h₁
  rw [s.fallGap_eq hq, s.fallGap_eq (IsHeight.IsFall.prepend (m := 1) (iterate_one _ ▸ rfl)
    (fun j hj => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · exact h₀
      · rwa [iterate_one]) hq)]

/-- A falling gap is its own. -/
theorem fallGap_self {l : ℤ} {p : Point Q.count} (h₀ : l < H p.before)
    (h₁ : H p.place ≤ l) : s.fallGap l p.before = p.before :=
  s.fallGap_eq ⟨0, rfl, fun j hj => by
    rw [Nat.le_zero.1 hj]
    exact h₀, h₁⟩

/-- A gap just above a value is joined to the gap before its fall. -/
theorem eqvGen_fallGap {l : ℤ} (hl : 0 ≤ l) {x : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hlx : H x = l + 1) :
    Relation.EqvGen (IsRefinedStep Q cell path) x (s.fallGap l x) := by
  obtain ⟨q, hq⟩ := s.exists_isFall hl hx (by omega)
  rw [s.fallGap_eq hq]
  obtain ⟨-, hb, -⟩ := s.height.apply_fall hq
  obtain ⟨n, hn, habove, -⟩ := hq
  exact (eqvGen_of_faceSetoid (s.height.faceSetoid_of_stretch s.arc hn (by omega)
    fun j hj => by have := habove j hj; omega)).2 hx

/-- A stretch of a dart above the value keeps the fall. -/
theorem fallGap_dart {l : ℤ} (hl : 0 ≤ l) {e : Fin Y.size} (he : Y.kind e = .lake)
    {i j : ℕ} (hij : i ≤ j) (hj : j < Q.count e + 1)
    (habove : ∀ k, i ≤ k → (hk : k ≤ j) → l < H ⟨e, ⟨k, by omega⟩⟩) :
    s.fallGap l ⟨e, ⟨i, by omega⟩⟩ = s.fallGap l ⟨e, ⟨j, hj⟩⟩ := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [ih (by omega) fun k hk hk' => habove k hk (by omega)]
    have e₁ : succPlace Q.count ⟨e, ⟨j, by omega⟩⟩ = ⟨e, ⟨j + 1, hj⟩⟩ :=
      (dif_pos (show j < Q.count e by omega)).trans (Place.ext_val rfl rfl)
    have := s.fallGap_succPlace hl (x := ⟨e, ⟨j, by omega⟩⟩) he (habove j hij (by omega))
      (by rw [e₁]; exact habove (j + 1) (by omega) le_rfl)
    rw [e₁] at this
    exact this.symm

end Setup

end IsRefinement

end NormalSurfaces.Knottedness.PatternedComplex
