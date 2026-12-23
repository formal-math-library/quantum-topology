import Canon.Lemmas.Surface.DartPattern.Cut
import Mathlib.Data.Set.Card

/-!
# Loops, triangles at one vertex, and safe cuts

A dart of a dart pattern is a loop when its two ends are the same vertex.  A cut along an edge
is safe as soon as neither of the two triangles at the edge has its three corners at one vertex;
in particular a cut along an edge that is not a loop is safe.  A flip changes the set of loops
only at the flipped edge, which gives a count of loops that suitable flips decrease.
-/

namespace Surface

namespace DartPattern

variable {D : Type*} {P : DartPattern D}

/-- A corner lies in the component of the boundary dart that names its vertex. -/
theorem NoPuncture.conn_out (hP : P.NoPuncture) (d : D) : P.Conn d (P.out d) := by
  refine hP.induction (C := fun d => P.Conn d (P.out d)) (fun d hd => ?_) (fun d hd ih => ?_) d
  · rw [out_of_bdry hd]
    exact conn_refl d
  · rw [← hP.out_rot hd]
    exact ((conn_tw d).trans (conn_nx _)).trans ih

/-- A vertex between two boundary darts of one triangle has a single corner. -/
theorem NoPuncture.eq_of_out_eq_nx (hP : P.NoPuncture) {u e : D} (hu : P.tw u = u)
    (he : P.out e = P.nx u) : e = P.nx u := by
  revert he
  refine hP.induction (C := fun e => P.out e = P.nx u → e = P.nx u) (fun d hd h => ?_)
    (fun d hd ih h => ?_) e
  · rwa [out_of_bdry hd] at h
  · have h1 := ih (by rw [hP.out_rot hd]; exact h)
    have h2 : P.tw d = u := P.nx.injective h1
    have h3 := congrArg P.tw h2
    rw [P.tw_tw, hu] at h3
    exact absurd (by rw [h2, h3]) hd

variable (P) in
/-- An interior dart whose two ends are the same vertex. -/
def IsLoop (d : D) : Prop := P.tw d ≠ d ∧ P.out d = P.out (P.tw d)

/-- The twin of a loop is a loop. -/
theorem isLoop_tw {d : D} : P.IsLoop (P.tw d) ↔ P.IsLoop d := by
  simp only [IsLoop, P.tw_tw]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2.symm⟩

variable (P) in
/-- The three corners of the triangle of the dart `d` lie at one vertex. -/
def Mono (d : D) : Prop := P.out (P.nx d) = P.out d ∧ P.out (P.nx (P.nx d)) = P.out d

/-- The triangle of a dart that is not a loop has corners at two vertices. -/
theorem NoPuncture.not_mono_of_not_isLoop (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x)
    (h : ¬ P.IsLoop x) : ¬ P.Mono x := fun hm =>
  h ⟨hx, by rw [hP.out_tw hx, hm.1]⟩

/-- The triangle of the twin of a dart that is not a loop has corners at two vertices. -/
theorem NoPuncture.not_mono_tw_of_not_isLoop (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x)
    (h : ¬ P.IsLoop x) : ¬ P.Mono (P.tw x) := fun hm =>
  h ⟨hx, by rw [← hm.1]; exact (hP.out_rot hx).symm⟩

section Safe

variable [DecidableEq D]

/-- A cut along an edge is safe when each of the two triangles at the edge has corners at two
vertices. -/
theorem NoPuncture.safe_of_not_mono (hP : P.NoPuncture) (h2 : P.TwoBdry) {x : D}
    (h : ¬ P.Mono x) (h' : ¬ P.Mono (P.tw x)) : P.Safe x := by
  by_contra hs
  obtain ⟨s, hs1, hs2⟩ := h2.exists_of_not_safe hs
  have hc := hP.cut x
  have key : ∀ e, (P.cut x).Conn s e → P.out e = P.out s := by
    intro e he
    have h1 := hs2 _ (hc.tw_out e) (he.trans (hc.conn_out e))
    have h3 := hP.out_eq_of_reach_cut (hc.reach e)
    rw [h3, h1]
  have hm : P.Mono s :=
    ⟨key _ (conn_nx (P := P.cut x) s), key _ (conn_nx_nx (P := P.cut x) s)⟩
  rcases hs1 with rfl | rfl
  · exact h hm
  · exact h' hm

/-- A cut along an edge that is not a loop is safe. -/
theorem NoPuncture.safe_of_not_isLoop (hP : P.NoPuncture) (h2 : P.TwoBdry) {x : D}
    (hx : P.tw x ≠ x) (h : ¬ P.IsLoop x) : P.Safe x :=
  hP.safe_of_not_mono h2 (hP.not_mono_of_not_isLoop hx h) (hP.not_mono_tw_of_not_isLoop hx h)

/-- A cut along an interior edge is safe when each of the two triangles at the edge has another
boundary dart. -/
theorem TwoBdry.safe_of_bdry (h2 : P.TwoBdry) {s b b' : D} (hs : P.tw s ≠ s) (hb : P.tw b = b)
    (hb' : P.tw b' = b') (hc : (P.cut s).Conn s b) (hc' : (P.cut s).Conn (P.tw s) b') :
    P.Safe s := by
  intro d
  by_cases h1 : (P.cut s).Conn d s
  · refine ⟨s, b, fun h => hs ?_, cut_tw_left s, cut_tw_of_bdry hb, h1, h1.trans hc⟩
    rw [h]
    exact hb
  by_cases h3 : (P.cut s).Conn d (P.tw s)
  · refine ⟨P.tw s, b', fun h => P.tw_tw_ne hs ?_, cut_tw_right s, cut_tw_of_bdry hb', h3,
      h3.trans hc'⟩
    rw [h]
    exact hb'
  obtain ⟨b1, b2, hne, hb1, hb2, hc1, hc2⟩ := h2 d
  exact ⟨b1, b2, hne, cut_tw_of_bdry hb1, cut_tw_of_bdry hb2, hc1.cut_of_not_conn h1 h3,
    hc2.cut_of_not_conn h1 h3⟩

/-- A flip does not change which darts are loops, away from the flipped edge. -/
theorem NoPuncture.isLoop_flip_of_ne (hP : P.NoPuncture) {x e : D} (hx : P.tw x ≠ x)
    (he : e ≠ x) (he' : e ≠ P.tw x) : (P.flip x).IsLoop e ↔ P.IsLoop e := by
  have h1 : P.tw e ≠ x := fun h => he' (by rw [← h, P.tw_tw])
  have h2 : P.tw e ≠ P.tw x := fun h => he (P.tw_injective h)
  simp only [IsLoop, flip_tw, hP.out_flip_of_ne hx he he', hP.out_flip_of_ne hx h1 h2]

/-- The flipped dart is a loop after the flip when the two corners opposite to it lie at one
vertex. -/
theorem NoPuncture.isLoop_flip_self (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) :
    (P.flip x).IsLoop x ↔ P.out (P.nx (P.nx x)) = P.out (P.nx (P.nx (P.tw x))) := by
  simp only [IsLoop, flip_tw, hP.out_flip_self hx, hP.out_flip_tw hx]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

end Safe

variable (P) in
/-- The number of darts that are loops. -/
noncomputable def loopCount : ℕ := {d | P.IsLoop d}.ncard

section Count

variable [DecidableEq D]

/-- After a flip whose new edge is not a loop, every loop is an old loop. -/
theorem NoPuncture.isLoop_of_isLoop_flip (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x)
    (h : P.out (P.nx (P.nx x)) ≠ P.out (P.nx (P.nx (P.tw x)))) {e : D}
    (he : (P.flip x).IsLoop e) : P.IsLoop e ∧ e ≠ x := by
  have h1 : ¬ (P.flip x).IsLoop x := fun h' => h ((hP.isLoop_flip_self hx).1 h')
  have hx1 : e ≠ x := fun h' => h1 (h' ▸ he)
  have hx2 : e ≠ P.tw x := fun h' =>
    h1 ((isLoop_tw (P := P.flip x) (d := x)).1 (by rw [flip_tw, ← h']; exact he))
  exact ⟨(hP.isLoop_flip_of_ne hx hx1 hx2).1 he, hx1⟩

/-- A flip whose new edge is not a loop does not create loops. -/
theorem NoPuncture.loopCount_flip_le [Finite D] (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x)
    (h : P.out (P.nx (P.nx x)) ≠ P.out (P.nx (P.nx (P.tw x)))) :
    (P.flip x).loopCount ≤ P.loopCount :=
  Set.ncard_le_ncard (fun _ he => (hP.isLoop_of_isLoop_flip hx h he).1) (Set.toFinite _)

/-- A flip of a loop whose new edge is not a loop lowers the number of loops. -/
theorem NoPuncture.loopCount_flip_lt [Finite D] (hP : P.NoPuncture) {x : D} (hx : P.IsLoop x)
    (h : P.out (P.nx (P.nx x)) ≠ P.out (P.nx (P.nx (P.tw x)))) :
    (P.flip x).loopCount < P.loopCount := by
  refine Set.ncard_lt_ncard ⟨fun _ he => (hP.isLoop_of_isLoop_flip hx.1 h he).1, fun hsub => ?_⟩
    (Set.toFinite _)
  exact (hP.isLoop_of_isLoop_flip hx.1 h (hsub hx)).2 rfl

end Count

end DartPattern

end Surface
