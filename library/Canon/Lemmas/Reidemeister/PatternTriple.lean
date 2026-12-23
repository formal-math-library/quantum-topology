/-
The triple flip of a crossing pattern is a triangle move of its signed Gauss code.
-/
import Canon.Lemmas.Reidemeister.PatternCode

/-!
# The triple flip and the triangle move

When three pairwise crossing edges of a polygonal configuration pass through a common point of
the shadow, the crossing pattern changes by `Reidemeister.Pattern.TripleFlip`.  Here this change
is read on the signed Gauss codes of the two patterns (`Reidemeister.PatternCode`): the three
crossings bound a triangle of the first code, and the second code is its triangle flip, up to the
names of the crossings.

* `Reidemeister.Pattern.TripleFlip.swap_left`, `Reidemeister.Pattern.TripleFlip.swap_right`: the
  triple flip does not depend on the order in which the three edges are listed.
* `Reidemeister.GaussCode.triangleSwap_apply`: the values of the exchange of passages.
* `Reidemeister.Pattern.TripleFlip.before_tripleOther`: the order of the crossings along every
  edge is kept when the visits inside the triangle are exchanged.
* `Reidemeister.PatternCode.exists_isTriangle_of_tripleFlip`: the main result.
-/

namespace Reidemeister

namespace Pattern

variable {ι : Type*} {next : ι → ι} {P Q : Pattern ι}

/-- The triple flip of the edges `e`, `f`, `g` is the triple flip of `f`, `e`, `g`. -/
theorem TripleFlip.swap_left (hP : P.IsValid next) (hQ : Q.IsValid next) {e f g : ι}
    (h : P.TripleFlip Q e f g) : P.TripleFlip Q f e g where
  ne := ⟨h.ne.1.symm, h.ne.2.2, h.ne.2.1⟩
  cross_ef := hP.cross_symm _ _ h.cross_ef
  cross_eg := h.cross_fg
  cross_fg := h.cross_eg
  cross := h.cross
  over := h.over
  left := h.left
  flip_e := h.flip_f
  flip_f := h.flip_e
  flip_g := by
    have c1 := hP.cross_symm _ _ h.cross_eg
    have c2 := hP.cross_symm _ _ h.cross_fg
    rw [hQ.before_iff_not ((h.cross _ _).1 c2) ((h.cross _ _).1 c1) h.ne.1.symm, h.flip_g,
      ← hP.before_iff_not c1 c2 h.ne.1]
  before a b c hab hac hn := h.before a b c hab hac fun hc => hn (by tauto)
  adj_e := h.adj_f
  adj_f := h.adj_e
  adj_g d h1 h2 h3 := (h.adj_g d h1 h3 h2).symm
  acyclic :=
    ⟨fun hc => h.acyclic.2 ⟨hc.1, hc.2.2, hc.2.1⟩, fun hc => h.acyclic.1 ⟨hc.1, hc.2.2, hc.2.1⟩⟩
  side_e := h.side_f
  side_f := h.side_e
  side_g := h.side_g.symm

/-- The triple flip of the edges `e`, `f`, `g` is the triple flip of `e`, `g`, `f`. -/
theorem TripleFlip.swap_right (hP : P.IsValid next) (hQ : Q.IsValid next) {e f g : ι}
    (h : P.TripleFlip Q e f g) : P.TripleFlip Q e g f where
  ne := ⟨h.ne.2.1, h.ne.1, h.ne.2.2.symm⟩
  cross_ef := h.cross_eg
  cross_eg := h.cross_ef
  cross_fg := hP.cross_symm _ _ h.cross_fg
  cross := h.cross
  over := h.over
  left := h.left
  flip_e := by
    rw [hQ.before_iff_not ((h.cross _ _).1 h.cross_eg) ((h.cross _ _).1 h.cross_ef)
      h.ne.2.2.symm, h.flip_e, ← hP.before_iff_not h.cross_ef h.cross_eg h.ne.2.2]
  flip_f := h.flip_g
  flip_g := h.flip_f
  before a b c hab hac hn := h.before a b c hab hac fun hc => hn (by tauto)
  adj_e d h1 h2 h3 := (h.adj_e d h1 h3 h2).symm
  adj_f := h.adj_g
  adj_g := h.adj_f
  acyclic :=
    ⟨fun hc => h.acyclic.2 ⟨hc.2.2, hc.2.1, hc.1⟩, fun hc => h.acyclic.1 ⟨hc.2.2, hc.2.1, hc.1⟩⟩
  side_e := h.side_e.symm
  side_f := h.side_g
  side_g := h.side_f

/-- The visit that takes the place of the visit `(a, b)` in a triple flip of the edges `e`, `f`,
`g`: on each of the three edges the crossings with the other two are exchanged, and all other
visits stay. -/
def tripleOther [DecidableEq ι] (e f g a b : ι) : ι :=
  if a = e then Equiv.swap f g b else if a = f then Equiv.swap e g b
  else if a = g then Equiv.swap e f b else b

/-- In a triple flip the order of the crossings along every edge is kept when, on each of the
three edges, the crossings with the other two are exchanged. -/
theorem TripleFlip.before_tripleOther [DecidableEq ι] (hP : P.IsValid next)
    (hQ : Q.IsValid next) {e f g : ι} (hF : P.TripleFlip Q e f g) {a b b' : ι}
    (hb : P.cross a b) (hb' : P.cross a b') :
    P.before a b b' ↔ Q.before a (tripleOther e f g a b) (tripleOther e f g a b') := by
  obtain ⟨nef, neg, nfg⟩ := hF.ne
  have cfe := hP.cross_symm _ _ hF.cross_ef
  have cge := hP.cross_symm _ _ hF.cross_eg
  have cgf := hP.cross_symm _ _ hF.cross_fg
  by_cases ae : a = e
  · subst ae
    simp only [tripleOther, if_pos]
    refine hP.before_swap_iff hQ nfg hF.cross_ef hF.cross_eg
      (fun b h => (hF.cross _ _).1 h) hF.flip_e hF.adj_e (fun b c hb hc hn => ?_) hb hb'
    refine hF.before a b c hb hc fun hcon => hn ⟨?_, ?_⟩
    · exact hcon.2.1.resolve_left (hP.ne_of_cross hb).symm
    · exact hcon.2.2.resolve_left (hP.ne_of_cross hc).symm
  · by_cases af : a = f
    · subst af
      simp only [tripleOther, if_neg ae, if_pos]
      refine hP.before_swap_iff hQ neg cfe hF.cross_fg
        (fun b h => (hF.cross _ _).1 h) hF.flip_f hF.adj_f (fun b c hb hc hn => ?_) hb hb'
      refine hF.before a b c hb hc fun hcon => hn ⟨?_, ?_⟩
      · rcases hcon.2.1 with h | h | h
        · exact Or.inl h
        · exact absurd h (hP.ne_of_cross hb).symm
        · exact Or.inr h
      · rcases hcon.2.2 with h | h | h
        · exact Or.inl h
        · exact absurd h (hP.ne_of_cross hc).symm
        · exact Or.inr h
    · by_cases ag : a = g
      · subst ag
        simp only [tripleOther, if_neg ae, if_neg af, if_pos]
        refine hP.before_swap_iff hQ nef cge cgf
          (fun b h => (hF.cross _ _).1 h) hF.flip_g hF.adj_g (fun b c hb hc hn => ?_) hb hb'
        refine hF.before a b c hb hc fun hcon => hn ⟨?_, ?_⟩
        · rcases hcon.2.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (hP.ne_of_cross hb).symm
        · rcases hcon.2.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h (hP.ne_of_cross hc).symm
      · simp only [tripleOther, if_neg ae, if_neg af, if_neg ag]
        refine hF.before a b b' hb hb' fun hcon => ?_
        rcases hcon.1 with h | h | h
        · exact ae h
        · exact af h
        · exact ag h

end Pattern

namespace GaussCode

variable {C : Type*} [DecidableEq C]

/-- The values of the exchange of passages in a triangle move. -/
theorem triangleSwap_apply {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (q : C × Bool) :
    triangleSwap x y z q =
      if q = (x, true) then (y, true) else if q = (y, true) then (x, true)
      else if q = (x, false) then (z, true) else if q = (z, true) then (x, false)
      else if q = (y, false) then (z, false) else if q = (z, false) then (y, false) else q := by
  unfold triangleSwap
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The exchange of passages in a triangle move is an involution. -/
theorem triangleSwap_triangleSwap {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (q : C × Bool) : triangleSwap x y z (triangleSwap x y z q) = q :=
  Equiv.Perm.congr_fun (swap_mul_swap_mul_swap_mul_self (by simp [hxy, hxz, hyz])
    (by simp [hxy, hxz, hyz]) (by simp [hxy, hxz, hyz])) q

end GaussCode

/-- Two pairs of truth values differ in the same way when their equalities are equivalent. -/
theorem bne_eq_bne_of_iff {a b c d : Bool}
    (h : (a = true ↔ b = true) ↔ (c = true ↔ d = true)) : (a != b) = (c != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

namespace PatternCode

variable {K : Type*} {m : ℕ} {C C' : Type*} {P Q : Pattern (K × ZMod m)}
  {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C} {G' : GaussCode C'}
  {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}
  {next : K × ZMod m → K × ZMod m}

/-- The exchange of passages of a triangle move, read on the visits: a passage and its image lie
on the same edge, and on each of the three edges of the triangle the crossings with the other
two are exchanged. -/
theorem triangleSwap_visit [DecidableEq K] [DecidableEq C] (hP : PatternCode P θ G edge)
    (hPv : P.IsValid next)
    {e f g : K × ZMod m} (hne : e ≠ f ∧ e ≠ g ∧ f ≠ g) {x y z : C} (hx1 : edge x true = e)
    (hx2 : edge x false = f) (hy1 : edge y true = e) (hy2 : edge y false = g)
    (hz1 : edge z true = f) (hz2 : edge z false = g) (q : C × Bool) :
    edge (GaussCode.triangleSwap x y z q).1 (GaussCode.triangleSwap x y z q).2 = edge q.1 q.2 ∧
      edge (GaussCode.triangleSwap x y z q).1 (!(GaussCode.triangleSwap x y z q).2) =
        Pattern.tripleOther e f g (edge q.1 q.2) (edge q.1 (!q.2)) := by
  obtain ⟨nef, neg, nfg⟩ := hne
  have hxy : x ≠ y := by
    rintro rfl
    exact nfg (hx2.symm.trans hy2)
  have hxz : x ≠ z := by
    rintro rfl
    exact nef (hx1.symm.trans hz1)
  have hyz : y ≠ z := by
    rintro rfl
    exact nef (hy1.symm.trans hz1)
  rw [GaussCode.triangleSwap_apply hxy hxz hyz]
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1
    simp [Pattern.tripleOther, hx1, hx2, hy1, hy2]
  · subst h2
    simp [Pattern.tripleOther, hx1, hx2, hy1, hy2]
  · subst h3
    simp [Pattern.tripleOther, hx1, hx2, hz1, hz2, nef.symm]
  · subst h4
    simp [Pattern.tripleOther, hx1, hx2, hz1, hz2, nef.symm]
  · subst h5
    simp [Pattern.tripleOther, hy1, hy2, hz1, hz2, neg.symm, nfg.symm]
  · subst h6
    simp [Pattern.tripleOther, hy1, hy2, hz1, hz2, neg.symm, nfg.symm]
  · refine ⟨rfl, ?_⟩
    simp only [Pattern.tripleOther]
    split_ifs with k1 k2 k3
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hk
        exact h1 (hP.passage_ext hPv (q' := (x, true)) (k1.trans hx1.symm) (hk.trans hx2.symm))
      · intro hk
        exact h2 (hP.passage_ext hPv (q' := (y, true)) (k1.trans hy1.symm) (hk.trans hy2.symm))
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hk
        exact h3 (hP.passage_ext hPv (q' := (x, false)) (k2.trans hx2.symm) (hk.trans hx1.symm))
      · intro hk
        exact h4 (hP.passage_ext hPv (q' := (z, true)) (k2.trans hz1.symm) (hk.trans hz2.symm))
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hk
        exact h5 (hP.passage_ext hPv (q' := (y, false)) (k3.trans hy2.symm) (hk.trans hy1.symm))
      · intro hk
        exact h6 (hP.passage_ext hPv (q' := (z, false)) (k3.trans hz2.symm) (hk.trans hz1.symm))
    · rfl

/-- The triple flip of three edges listed from the highest to the lowest is a triangle move of
the codes. -/
theorem exists_isTriangle_of_tripleFlip_of_over [Finite K] [NeZero m] [DecidableEq C]
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next)
    (hQv : Q.IsValid next) {e f g : K × ZMod m} (hF : P.TripleFlip Q e f g) (hef : P.over e f)
    (heg : P.over e g) (hfg : P.over f g) :
    ∃ (x y z : C) (dT dM dB : Bool), G.IsTriangle x y z dT dM dB ∧
      ∃ ε : C ≃ C', G' = (G.triangleFlip x y z).map ε ∧ ∀ c b, edge' (ε c) b = edge c b := by
  classical
  obtain ⟨x, hx1, hx2⟩ := hP.exists_crossing e f hF.cross_ef hef
  obtain ⟨y, hy1, hy2⟩ := hP.exists_crossing e g hF.cross_eg heg
  obtain ⟨z, hz1, hz2⟩ := hP.exists_crossing f g hF.cross_fg hfg
  obtain ⟨nef, neg, nfg⟩ := hF.ne
  have hxy : x ≠ y := by
    rintro rfl
    exact nfg (hx2.symm.trans hy2)
  have hxz : x ≠ z := by
    rintro rfl
    exact nef (hx1.symm.trans hz1)
  have hyz : y ≠ z := by
    rintro rfl
    exact nef (hy1.symm.trans hz1)
  have cfe := hPv.cross_symm _ _ hF.cross_ef
  have cge := hPv.cross_symm _ _ hF.cross_eg
  have cgf := hPv.cross_symm _ _ hF.cross_fg
  refine ⟨x, y, z, decide (P.before e g f), decide (P.before f g e), decide (P.before g f e),
    ⟨hxy, hxz, hyz, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the two passages of the top edge
    simp only [decide_eq_true_eq]
    split_ifs with hd
    · exact hP.nxt_eq_of_adj hPv hy1 hy2 hx1 hx2
        (fun d h1 h2 h3 => (hF.adj_e d h1 h3 h2).symm) hd
    · exact hP.nxt_eq_of_adj hPv hx1 hx2 hy1 hy2 hF.adj_e
        ((hPv.before_iff_not hF.cross_ef hF.cross_eg nfg).2 hd)
  · -- the two passages of the middle edge
    simp only [decide_eq_true_eq]
    split_ifs with hd
    · exact hP.nxt_eq_of_adj hPv hz1 hz2 hx2 hx1
        (fun d h1 h2 h3 => (hF.adj_f d h1 h3 h2).symm) hd
    · exact hP.nxt_eq_of_adj hPv hx2 hx1 hz1 hz2 hF.adj_f
        ((hPv.before_iff_not cfe hF.cross_fg neg).2 hd)
  · -- the two passages of the bottom edge
    simp only [decide_eq_true_eq]
    split_ifs with hd
    · exact hP.nxt_eq_of_adj hPv hz2 hz1 hy2 hy1
        (fun d h1 h2 h3 => (hF.adj_g d h1 h3 h2).symm) hd
    · exact hP.nxt_eq_of_adj hPv hy2 hy1 hz2 hz1 hF.adj_g
        ((hPv.before_iff_not cge cgf nef).2 hd)
  · -- the signs of the two crossings on the top edge
    refine bne_eq_bne_of_iff ?_
    rw [hP.sgn_iff, hP.sgn_iff, hx1, hx2, hy1, hy2, decide_eq_true_iff, decide_eq_true_iff]
    have n1 := hPv.before_iff_not cfe hF.cross_fg neg
    have n2 := hPv.before_iff_not cge cgf nef
    have s1 := hF.side_e
    tauto
  · -- the signs of the two crossings on the middle edge
    refine bne_eq_bne_of_iff ?_
    rw [hP.sgn_iff, hP.sgn_iff, hx1, hx2, hz1, hz2, decide_eq_true_iff, decide_eq_true_iff]
    have n3 := hPv.before_iff_not hF.cross_ef hF.cross_eg nfg
    have n4 := hPv.left_iff e f hF.cross_ef
    have s2 := hF.side_f
    tauto
  · -- the second code is the triangle flip of the first
    obtain ⟨ε, hε⟩ := hP.exists_equiv hQ
      (fun a b h1 h2 => ⟨(hF.cross a b).1 h1, (hF.over a b h1).1 h2⟩)
      (fun a b h1 h2 => ⟨(hF.cross a b).2 h1, (hF.over a b ((hF.cross a b).2 h1)).2 h2⟩)
    have hvis := hP.triangleSwap_visit hPv hF.ne hx1 hx2 hy1 hy2 hz1 hz2
    obtain ⟨e1, e2⟩ := killList_nxt_map hP hQ hPv hQv List.nodup_nil
      (fun q => (ε (GaussCode.triangleSwap x y z q).1, (GaussCode.triangleSwap x y z q).2))
      (fun q => by simp)
      (fun c _ => ⟨(GaussCode.triangleSwap x y z).symm (ε.symm c.1, c.2), by simp⟩)
      (Pattern.tripleOther e f g)
      (fun q => by rw [hε]; exact (hvis q).1) (fun q => by rw [hε]; exact (hvis q).2)
      (fun a b b' hb hb' => hF.before_tripleOther hPv hQv hb hb')
    refine ⟨ε, GaussCode.eq_map_of_forall ε (fun q => ?_) (fun c => ?_) e2.symm, hε⟩
    · have h3 := e1 (GaussCode.triangleSwap x y z q)
      rw [GaussCode.triangleSwap_triangleSwap hxy hxz hyz] at h3
      exact h3
    · exact hP.sgn_eq_of_left_iff hQ (fun b => hε c b) (hF.left _ _ (hP.cross c))

/-- **The triple flip is a triangle move.**  Let `G` and `G'` be the codes of two valid patterns
that differ by the triple flip of three edges.  Then the three crossings of these edges bound a
triangle of `G`, and `G'` is the triangle flip of `G` up to the names of the crossings, which keeps their edges. -/
theorem exists_isTriangle_of_tripleFlip [Finite K] [NeZero m] [DecidableEq C]
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge') (hPv : P.IsValid next)
    (hQv : Q.IsValid next) {e f g : K × ZMod m} (hF : P.TripleFlip Q e f g) :
    ∃ (x y z : C) (dT dM dB : Bool), G.IsTriangle x y z dT dM dB ∧
      ∃ ε : C ≃ C', G' = (G.triangleFlip x y z).map ε ∧ ∀ c b, edge' (ε c) b = edge c b := by
  by_cases hef : P.over e f
  · by_cases heg : P.over e g
    · by_cases hfg : P.over f g
      · exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv hF hef heg hfg
      · have hgf : P.over g f := (hPv.over_iff f g hF.cross_fg).2 hfg
        exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv (hF.swap_right hPv hQv)
          heg hef hgf
    · have hge : P.over g e := (hPv.over_iff e g hF.cross_eg).2 heg
      by_cases hfg : P.over f g
      · exact absurd ⟨hef, hfg, hge⟩ hF.acyclic.1
      · have hgf : P.over g f := (hPv.over_iff f g hF.cross_fg).2 hfg
        exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv
          ((hF.swap_right hPv hQv).swap_left hPv hQv) hge hgf hef
  · have hfe : P.over f e := (hPv.over_iff e f hF.cross_ef).2 hef
    by_cases heg : P.over e g
    · by_cases hfg : P.over f g
      · exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv (hF.swap_left hPv hQv)
          hfe hfg heg
      · have hgf : P.over g f := (hPv.over_iff f g hF.cross_fg).2 hfg
        exact absurd ⟨hfe, hgf, heg⟩ hF.acyclic.2
    · have hge : P.over g e := (hPv.over_iff e g hF.cross_eg).2 heg
      by_cases hfg : P.over f g
      · exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv
          ((hF.swap_left hPv hQv).swap_right hPv hQv) hfg hfe hge
      · have hgf : P.over g f := (hPv.over_iff f g hF.cross_fg).2 hfg
        exact exists_isTriangle_of_tripleFlip_of_over hP hQ hPv hQv
          (((hF.swap_left hPv hQv).swap_right hPv hQv).swap_left hPv hQv) hgf hge hfe

end PatternCode

end Reidemeister
