/-
The end points and the end words of the framed tangles of a ribbon diagram without coupons.
-/
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.TangleBridge.Family
import Canon.Lemmas.Tangle.FramedClass

/-!
# Diagrams without coupons as framed tangles: end points and words

The end points of a tangle of a ribbon diagram without coupons between centred boundaries
correspond to the points of the bottom and of the top of the diagram: an end point on the bottom
face to a point of the bottom, an end point on the top face to a point of the top, at the place
given by the second coordinate of the point, on a ribbon of the colour of the point, with the
sign of the tangle equal to the direction of the point. So the words of the tangle are the
words of directions of the two boundaries, and the tangle has a class between these words.

## Main definitions

* `RibbonGraphB.Boundary.signs`: the directions of the points of a boundary, listed by
  increasing second coordinate.
* `RibbonGraphB.Diagram.tangleClass`: the class of the tangles of a diagram without coupons
  between centred boundaries.

## Main statements

* `RibbonGraphB.Diagram.exists_point_of_end`, `RibbonGraphB.Diagram.exists_end_of_point`: the
  correspondence between end points and points of the boundaries.
* `RibbonGraphB.Diagram.map_ends_eq_map_points`: the colours and signs of the end points of a
  face, in a listing from left to right, are the colours and directions of the points of the
  boundary, in a listing by increasing second coordinate.
* `RibbonGraphB.Diagram.IsTangle.hasEnds`: the words of a tangle of a diagram.
* `RibbonGraphB.Diagram.tangleClass_eq_of_isomorphic`: isomorphic diagrams have the same
  class; `RibbonGraphB.Diagram.tangleClass_eq_of_hasStrands`: so have the members of a smooth
  family of diagrams.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open Classical in
/-- The word of directions of a boundary: the directions of its points, listed by increasing
second coordinate, `true` for the direction `+`. For a centred boundary the second coordinates
of the points are distinct. -/
def Boundary.signs {C : Type*} (A : Boundary C) : List Bool :=
  ((A.finite.toFinset.image fun a => toLex (a.1.2, a.2.2.2)).sort).map fun p => (ofLex p).2

open Classical in
/-- The word of directions of a boundary is the list of the directions of its points in any
listing of the points by increasing second coordinate. -/
theorem Boundary.signs_eq_map {C : Type*} (A : Boundary C)
    {M : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} (hM : ∀ a, a ∈ M ↔ a ∈ A.pts)
    (hMs : M.Pairwise fun a a' => a.1.2 < a'.1.2) : A.signs = M.map fun a => a.2.2.2 := by
  obtain ⟨N, hN⟩ : ∃ N : List (Lex (ℝ × Bool)), N = M.map fun a => toLex (a.1.2, a.2.2.2) :=
    ⟨_, rfl⟩
  have hlt : N.Pairwise (· < ·) := by
    rw [hN, List.pairwise_map]
    exact hMs.imp fun {a a'} h =>
      (Prod.Lex.toLex_lt_toLex (x := (a.1.2, a.2.2.2)) (y := (a'.1.2, a'.2.2.2))).2 (Or.inl h)
  have hnodup : N.Nodup := List.nodup_iff_pairwise_ne.2 (hlt.imp fun h => ne_of_lt h)
  have hle : N.Pairwise (· ≤ ·) := hlt.imp fun h => le_of_lt h
  have hfin : (A.finite.toFinset.image fun a => toLex (a.1.2, a.2.2.2)) = N.toFinset := by
    ext p
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, List.mem_toFinset, hN, List.mem_map,
      hM]
  have hsort : N.toFinset.sort (· ≤ ·) = N := (List.toFinset_sort (· ≤ ·) hnodup).2 hle
  unfold Boundary.signs
  rw [hfin, hsort, hN, List.map_map]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
  (hB : B.IsCentred) {n c : ℕ}
  (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
  (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})

/-- The end points of the arcs of a tangle of a diagram are the rotated bases of its ribbons:
the initial point is the base at which the ribbon ends and the final point the base at which it
starts, because the ribbons are run against their directions. -/
theorem endPoint_tangleVia (e : Fin n × Bool) :
    (D.tangleVia h0 hA hB ea ec).endPoint e =
      toBox (D.strand (ea e.1).1 (level (xor e.2 (D.graph.dir (ea e.1).1)))) := by
  obtain ⟨i, b⟩ := e
  cases b
  · show toBox (D.strand _ (dirParam _ 0)) = _
    rw [dirParam_zero, Bool.not_not, Bool.false_xor]
  · show toBox (D.strand _ (dirParam _ 1)) = _
    rw [dirParam_one, Bool.true_xor]

/-- **The point of an end.** Every end point of a tangle of a diagram without coupons between
centred boundaries lies over a point of the bottom, on the bottom face, or of the top, on the
top face: its first coordinate is the second coordinate of the point, the colour of its ribbon
is the colour of the point, and the sign of the tangle there is the direction of the point. -/
theorem exists_point_of_end (e : Fin n × Bool) :
    ∃ top, ∃ a ∈ (if top then B else A).pts,
      (D.tangleVia h0 hA hB ea ec).endPoint e = (a.1.2, 0, level top) ∧
      D.colouring.ribbon (ea e.1).1 = a.2.2.1 ∧
      (D.tangleVia h0 hA hB ea ec).endSign e = a.2.2.2 ∧
      ((D.tangleVia h0 hA hB ea ec).IsTopEnd e ↔ top = true) := by
  obtain ⟨top, a, ha, hcol, hdir, h1, -⟩ := D.free_end (_, xor e.2 (D.graph.dir (ea e.1).1))
    (D.isFree_of_coupons_eq_zero h0 (ea e.1).2 _)
  have hc : a.1.1 = 1 / 2 := by
    cases top
    · exact (hA a ha).1
    · exact (hB a ha).1
  have hpt : (D.tangleVia h0 hA hB ea ec).endPoint e = (a.1.2, 0, level top) := by
    rw [endPoint_tangleVia, h1, hc]
    simp [toBox]
  have htop : (D.tangleVia h0 hA hB ea ec).IsTopEnd e ↔ top = true := by
    rw [TangleB.IsTopEnd, hpt]
    show level top = 1 ↔ _
    cases top <;> simp [level]
  refine ⟨top, a, ha, hpt, hcol, ?_, htop⟩
  rw [hdir]
  simp only [TangleB.endSign, RibbonGraphB.upward, htop]
  cases e.2 <;> cases D.graph.dir (ea e.1).1 <;> cases top <;> simp

/-- Every point of the bottom or of the top of a diagram without coupons between centred
boundaries is an end point of its tangles. -/
theorem exists_end_of_point (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then B else A).pts) :
    ∃ e, (D.tangleVia h0 hA hB ea ec).endPoint e = (a.1.2, 0, level top) ∧
      D.colouring.ribbon (ea e.1).1 = a.2.2.1 ∧
      (D.tangleVia h0 hA hB ea ec).endSign e = a.2.2.2 ∧
      ((D.tangleVia h0 hA hB ea ec).IsTopEnd e ↔ top = true) := by
  obtain ⟨b, hb, hs⟩ := D.boundary_covered top a ha
  have hc : ∀ a' ∈ (if top then B else A).pts, a'.1.1 = 1 / 2 := by
    intro a' ha'
    cases top
    · exact (hA a' ha').1
    · exact (hB a' ha').1
  obtain ⟨i, hi⟩ : ∃ i, (ea i).1 = b.1 := ⟨ea.symm ⟨b.1, hb.1⟩, by simp⟩
  have hpt : (D.tangleVia h0 hA hB ea ec).endPoint (i, xor b.2 (D.graph.dir b.1)) =
      (a.1.2, 0, level top) := by
    rw [endPoint_tangleVia]
    simp only [hi]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hs, hc a ha]
    simp [toBox]
  obtain ⟨top', a', ha', hpt', hcol, hsign, htop⟩ :=
    D.exists_point_of_end h0 hA hB ea ec (i, xor b.2 (D.graph.dir b.1))
  rw [hpt] at hpt'
  have e1 : a.1.2 = a'.1.2 := congrArg Prod.fst hpt'
  have e2 : level top = level top' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt'
  have e3 : top' = top := by
    cases top <;> cases top' <;> simp [level] at e2 ⊢
  subst e3
  have e4 : a' = a := (if top' then B else A).position_injective a' ha' a ha
    (Prod.ext ((hc a' ha').trans (hc a ha).symm) e1.symm)
  subst e4
  exact ⟨_, hpt, hcol, hsign, htop⟩

open Classical in
/-- **The words of the tangles of a diagram.** The word of signs of a tangle of a diagram
without coupons between centred boundaries, on the bottom or on the top face, is the word of
directions of the bottom or of the top of the diagram. -/
theorem faceWord_tangleVia (top : Bool) :
    (D.tangleVia h0 hA hB ea ec).faceWord top = (if top then B else A).signs := by
  have hfin : ((Finset.univ.filter fun e : Fin n × Bool =>
      (D.tangleVia h0 hA hB ea ec).IsTopEnd e ↔ top = true).image fun e =>
        toLex (((D.tangleVia h0 hA hB ea ec).endPoint e).1,
          (D.tangleVia h0 hA hB ea ec).endSign e)) =
      ((if top then B else A).finite.toFinset.image fun a => toLex (a.1.2, a.2.2.2)) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨top', a, ha, hpt, -, hsign, htop⟩ := D.exists_point_of_end h0 hA hB ea ec e
      have e3 : top' = top := by
        have := htop.symm.trans he
        cases top <;> cases top' <;> simp at this ⊢
      subst e3
      exact ⟨a, ha, by rw [hpt, hsign]⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, hpt, -, hsign, htop⟩ := D.exists_end_of_point h0 hA hB ea ec top ha
      exact ⟨e, htop, by rw [hpt, hsign]⟩
  unfold TangleB.faceWord Boundary.signs
  rw [hfin]

/-- **The coloured words of the tangles of a diagram.** List the end points of a tangle of a
diagram without coupons between centred boundaries on one face from left to right, and list the
points of the boundary of that face by increasing second coordinate. Then the colours of the
ribbons and the signs of the tangle at the end points are the colours and the directions of the
points, in order. -/
theorem map_ends_eq_map_points (top : Bool) {L : List (Fin n × Bool)}
    (hL : ∀ e, e ∈ L ↔ ((D.tangleVia h0 hA hB ea ec).IsTopEnd e ↔ top = true))
    (hLs : L.Pairwise fun e e' => ((D.tangleVia h0 hA hB ea ec).endPoint e).1 <
      ((D.tangleVia h0 hA hB ea ec).endPoint e').1)
    {M : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} (hM : ∀ a, a ∈ M ↔ a ∈ (if top then B else A).pts)
    (hMs : M.Pairwise fun a a' => a.1.2 < a'.1.2) :
    L.map (fun e => (D.colouring.ribbon (ea e.1).1, (D.tangleVia h0 hA hB ea ec).endSign e)) =
      M.map fun a => (a.2.2.1, a.2.2.2) := by
  have : Std.Irrefl fun x y : ℝ × C × Bool => x.1 < y.1 := ⟨fun x => lt_irrefl _⟩
  have : Std.Antisymm fun x y : ℝ × C × Bool => x.1 < y.1 :=
    ⟨fun x y h h' => absurd h (lt_asymm h')⟩
  have key : L.map (fun e => (((D.tangleVia h0 hA hB ea ec).endPoint e).1,
      D.colouring.ribbon (ea e.1).1, (D.tangleVia h0 hA hB ea ec).endSign e)) =
      M.map fun a => (a.1.2, a.2.2.1, a.2.2.2) := by
    refine List.Pairwise.eq_of_mem_iff (r := fun x y : ℝ × C × Bool => x.1 < y.1)
      (List.pairwise_map.2 hLs) (List.pairwise_map.2 hMs) fun x => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨top', a, ha, hpt, hcol, hsign, htop⟩ := D.exists_point_of_end h0 hA hB ea ec e
      have e3 : top' = top := by
        have := htop.symm.trans ((hL e).1 he)
        cases top <;> cases top' <;> simp at this ⊢
      subst e3
      exact ⟨a, (hM a).2 ha, by rw [hpt, hcol, hsign]⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, hpt, hcol, hsign, htop⟩ :=
        D.exists_end_of_point h0 hA hB ea ec top ((hM a).1 ha)
      exact ⟨e, (hL e).2 htop, by rw [hpt, hcol, hsign]⟩
  have := congrArg (List.map fun x : ℝ × C × Bool => x.2) key
  rw [List.map_map, List.map_map] at this
  exact this

/-- The tangles of a diagram without coupons between centred boundaries, for all numberings of
its ribbons, go from the word of directions of the bottom to that of the top. -/
theorem hasEnds_tangleVia : (D.tangleVia h0 hA hB ea ec).HasEnds A.signs B.signs :=
  ⟨D.faceWord_tangleVia h0 hA hB ea ec false, D.faceWord_tangleVia h0 hA hB ea ec true⟩

/-- The class of the tangles of a ribbon diagram without coupons between centred boundaries, a
class of framed tangles from the word of directions of the bottom to that of the top. -/
def tangleClass : TangleB.FramedHom A.signs B.signs :=
  TangleB.FramedHom.mk (D.tangle h0 hA hB) (D.hasEnds_tangleVia h0 hA hB _ _)

variable {D}

include h0 hA hB in
/-- Every tangle of a diagram without coupons between centred boundaries goes from the word of
directions of the bottom to that of the top. -/
theorem IsTangle.hasEnds {a c : ℕ} {T : FramedTangleB a c} (hT : D.IsTangle T) :
    T.HasEnds A.signs B.signs := by
  have hT' := D.isTangle_tangle h0 hA hB
  obtain ⟨rfl, rfl⟩ := hT.components_eq hT'
  have hiso := (hT.fixedEndIsotopic hT').isotopic.freeEndIsotopic
  have h := D.hasEnds_tangleVia h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
  exact ⟨hiso.botWord_eq.trans h.1, hiso.topWord_eq.trans h.2⟩

/-- Every tangle of a diagram is a member of the class of its tangles. -/
theorem IsTangle.isClassOf {a c : ℕ} {T : FramedTangleB a c} (hT : D.IsTangle T) :
    (D.tangleClass h0 hA hB).IsClassOf T := by
  have hT' := D.isTangle_tangle h0 hA hB
  obtain ⟨rfl, rfl⟩ := hT.components_eq hT'
  exact (TangleB.FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
    (hT'.fixedEndIsotopic hT).isotopic.freeEndIsotopic

/-- Every tangle of a diagram that is isotopic to a diagram `D` is a member of the class of the
tangles of `D`. -/
theorem IsTangle.isClassOf_of_isIsotopy {D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : D.IsIsotopy H D') {a c : ℕ} {T' : FramedTangleB a c} (hT' : D'.IsTangle T') :
    (D.tangleClass h0 hA hB).IsClassOf T' := by
  have hT := D.isTangle_tangle h0 hA hB
  obtain ⟨rfl, rfl⟩ := hT.components_eq_of_isIsotopy hH hT'
  exact (TangleB.FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
    (hT.fixedEndIsotopic_of_isIsotopy hH hT').isotopic.freeEndIsotopic

/-- A diagram has no coupons exactly when the set of the coupons of its figure is empty. -/
theorem coupons_eq_zero_iff_figure (E : Diagram A B) : E.graph.coupons = 0 ↔ E.figure.2 = ∅ := by
  constructor
  · intro h
    have hE : IsEmpty (Fin E.graph.coupons) := by
      rw [h]
      infer_instance
    exact range_eq_empty _
  · intro h
    have := E.isEmpty_coupons_of_figure h
    exact Nat.eq_zero_of_not_pos fun hpos => this.elim ⟨0, hpos⟩

/-- An isotopy carries a diagram without coupons to a diagram without coupons, and only such a
diagram. -/
theorem coupons_eq_zero_iff_of_isIsotopy {D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : D.IsIsotopy H D') : D.graph.coupons = 0 ↔ D'.graph.coupons = 0 := by
  rw [coupons_eq_zero_iff_figure, coupons_eq_zero_iff_figure, ← snd_forgetParameters_eq_empty_iff
    (T := D'.figure), hH.2.2.2.2, snd_forgetParameters_eq_empty_iff]
  exact image_eq_empty.symm

/-- **Isotopic diagrams without coupons have the same class of tangles.** -/
theorem tangleClass_eq_of_isIsotopy {D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : D.IsIsotopy H D') (h0' : D'.graph.coupons = 0) :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB :=
  (IsTangle.isClassOf_of_isIsotopy h0 hA hB hH (D'.isTangle_tangle h0' hA hB)).eq
    (TangleB.FramedHom.isClassOf_mk _ _)

/-- **The members of a smooth family of diagrams without coupons have the same class of
tangles.** Let `Γ` be a ribbon graph without coupons, and let the curves `γ r (s, ·)` and the
vector fields `ν r (s, ·)` be jointly smooth for the parameter `s` in an open interval. If for
every `s` in the interval some ribbon diagram between the centred boundaries `A` and `B` has
the graph `Γ`, these curves as ribbons and these vector fields as framings, then the diagrams of
any two parameters of the interval have the same class of tangles. -/
theorem tangleClass_eq_of_hasStrands {D' : Diagram A B} (h0' : D'.graph.coupons = 0)
    {Γ : RibbonGraphB} {a b : ℝ} {γ ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hE : ∀ s ∈ Ioo a b, ∃ E : Diagram A B,
      E.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b)
    (hD : D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    (hD' : D'.HasStrands Γ (fun r t => γ r (s', t)) fun r t => ν r (s', t)) :
    D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  have hΓ : Γ.coupons = 0 := by
    rw [← hD.1]
    exact h0
  have hT := D.isTangle_tangleVia h0 hA hB (Γ.arcEquiv.trans (ribbonsCongr hD.1 false))
    (Γ.circleEquiv.trans (ribbonsCongr hD.1 true))
  have hT' := D'.isTangle_tangleVia h0' hA hB (Γ.arcEquiv.trans (ribbonsCongr hD'.1 false))
    (Γ.circleEquiv.trans (ribbonsCongr hD'.1 true))
  have hiso := IsTangle.fixedEndIsotopic_of_hasStrands hΓ hA hB hγ hν hE hs hs' hD hD' hT hT'
  exact ((hT.isClassOf h0 hA hB).of_freeEndIsotopic hiso.isotopic.freeEndIsotopic).eq
    (hT'.isClassOf h0' hA hB)

/-- **Diagrams without coupons with the same ribbon points have the same class of tangles.**
The class depends only on the figure of the diagram: not on the numbering, the directions of
parametrisation or the parametrisations of its ribbons, and not on its framing vectors beyond
their classes. -/
theorem tangleClass_eq_of_figure_eq {D' : Diagram A B} (h : D.figure.1 = D'.figure.1)
    (h0' : D'.graph.coupons = 0) : D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  have hT := D.isTangle_tangle h0 hA hB
  have hT' : D'.IsTangle (D.tangle h0 hA hB) := ⟨hT.1, hT.2.1, h ▸ hT.2.2.1, h ▸ hT.2.2.2⟩
  exact ((hT'.isClassOf h0' hA hB).eq (TangleB.FramedHom.isClassOf_mk _ _)).symm

/-- The ends of a deformation without coupons have the same class of tangles. -/
theorem tangleClass_eq_of_isDeformationStep {D' : Diagram A B} (h : D.IsDeformationStep D')
    (h0' : D'.graph.coupons = 0) : D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  obtain ⟨F, rfl, rfl⟩ := h.exists_family
  have hF : ∀ t, (F.diagram t (mem_univ t)).HasStrands F.graph (fun r s => F.strand r (t, s))
      fun r s => F.framing r (t, s) := fun t => ⟨rfl, fun r s => ⟨rfl, rfl⟩⟩
  exact tangleClass_eq_of_hasStrands h0 hA hB h0' (a := -1) (b := 2)
    (fun r => (F.strand_contDiffOn r).mono (prod_mono (subset_univ _) subset_rfl))
    (fun r => (F.framing_contDiffOn r).mono (prod_mono (subset_univ _) subset_rfl))
    (fun t _ => ⟨_, hF t⟩) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (hF 0) (hF 1)

/-- Isotopic diagrams are both without coupons or both with coupons. -/
theorem coupons_eq_zero_iff_of_isotopicB {D' : Diagram A B} (h : D.IsotopicB D') :
    D.graph.coupons = 0 ↔ D'.graph.coupons = 0 := by
  obtain ⟨H, hH⟩ | ⟨E, E', hE, h, hE'⟩ := h
  · exact coupons_eq_zero_iff_of_isIsotopy hH
  · rw [coupons_eq_zero_iff_figure, coupons_eq_zero_iff_figure, ← hE, ← hE',
      ← coupons_eq_zero_iff_figure, ← coupons_eq_zero_iff_figure]
    obtain ⟨F, rfl, rfl⟩ := h.exists_family
    exact Iff.rfl

/-- Isomorphic diagrams are both without coupons or both with coupons. -/
theorem coupons_eq_zero_iff_of_isomorphic {D' : Diagram A B} (h : D.Isomorphic D') :
    D.graph.coupons = 0 ↔ D'.graph.coupons = 0 := by
  induction h with
  | rel x y h => exact coupons_eq_zero_iff_of_isotopicB h
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Isomorphic diagrams without coupons have the same class of tangles.** -/
theorem tangleClass_eq_of_isomorphic {D' : Diagram A B} (h : D.Isomorphic D')
    (h0' : D'.graph.coupons = 0) : D.tangleClass h0 hA hB = D'.tangleClass h0' hA hB := by
  induction h with
  | rel x y h =>
    obtain ⟨H, hH⟩ | ⟨E, E', hE, h, hE'⟩ := h
    · exact tangleClass_eq_of_isIsotopy h0 hA hB hH h0'
    · have hE0 : E.graph.coupons = 0 := by
        rwa [coupons_eq_zero_iff_figure, hE, ← coupons_eq_zero_iff_figure]
      have hE0' : E'.graph.coupons = 0 := by
        rwa [coupons_eq_zero_iff_figure, hE', ← coupons_eq_zero_iff_figure]
      exact (tangleClass_eq_of_figure_eq h0 hA hB (congrArg Prod.fst hE.symm) hE0).trans
        ((tangleClass_eq_of_isDeformationStep hE0 hA hB h hE0').trans
          (tangleClass_eq_of_figure_eq hE0' hA hB (congrArg Prod.fst hE') h0'))
  | refl x => rfl
  | symm x y _ ih => exact (ih h0' h0).symm
  | trans x y z h1 _ ih1 ih2 =>
    have hy : y.graph.coupons = 0 := (coupons_eq_zero_iff_of_isomorphic h1).1 h0
    exact (ih1 h0 hy).trans (ih2 hy h0')

end Diagram

end RibbonGraphB

end
