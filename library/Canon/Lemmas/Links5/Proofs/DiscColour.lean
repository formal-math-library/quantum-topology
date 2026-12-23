/-
A disc bounded by a curve drawn on the boundary of a complex is one side of the curve.
-/
import Canon.Lemmas.Links5.Proofs.FlagPotential
import Canon.Lemmas.Links5.Proofs.TrivialSides
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.Published5.DiscSides

/-!
# Discs bounded by a curve on the boundary

A disc on the boundary of a complex whose circle is the curve made of the arcs of a surface consists
of whole pieces of the lakes, and is a side of a colouring. So the boundary of a surface is trivial
in the complex exactly when the curve has a trivial side, and a complex is useful when its discs
have trivial sides. The useful boundary patterns of `Canon/Published5/BoundaryPattern.lean` ask this
of all properly embedded discs of a 3-manifold, useful complexes of the discs in general position
with respect to the cells.

## Main results

* `Links5.exists_isColouring`: a disc is a side.
* `Links5.hasTrivialBoundary_iff`, `Links5.isUseful_iff`.
-/

open Equiv Set Topology StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {hsep : C.HasSeparateCaps}

/-- The centre of the piece of a flag. -/
noncomputable def pieceCentre (hsep : C.HasSeparateCaps) (φ : LakeSide P × Bool) :
    DrawnSurface P hsep :=
  .point _ φ (stdSimplex.vertex 2)

/-- The points of a triangle off the curve are on one side of it. -/
theorem mem_iff_pieceCentre_mem {E : Set (DrawnSurface P hsep)}
    (hE : MarkedSurface.IsDisk E (rimSet P hsep)) {φ : LakeSide P × Bool}
    {z : stdSimplex ℝ (Fin 3)} (hz : FlagSpace.point _ φ z ∉ rimSet P hsep) :
    .point _ φ z ∈ E ↔ pieceCentre hsep φ ∈ E := by
  have hEo := Published5.isOpen_diff_of_isDisk (exists_chart_drawn (P := P) hsep) hE
  have hEc : IsClosed E := by
    obtain ⟨f, hf, rfl, -⟩ := hE
    exact (isCompact_range hf.continuous).isClosed
  let γ := (FlagSpace.wayFrom 2 z).map (FlagSpace.continuous_point (s := drawnChanges hsep) φ)
  have hγ : range γ ⊆ (E \ rimSet P hsep) ∪ Eᶜ := by
    rintro _ ⟨c, rfl⟩
    by_cases hE : γ c ∈ E
    · refine .inl ⟨hE, fun hr => ?_⟩
      rcases eq_or_ne c 1 with rfl | hc1
      · exact hz (γ.target ▸ hr)
      · obtain ⟨ψ, -, w, hw, e⟩ := hr
        rw [(FlagSpace.point_eq_point_iff.1 e).1] at hw
        have h2 := z.2.1 2
        have h3 := c.2.1
        have h4 : (c : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hc1
        have h5 : (FlagSpace.wayFrom 2 z c).1 2 = c * z.1 2 + (1 - c) := by
          show (FlagSpace.toward 2 z (unitInterval.symm c)).1 2 = _
          simp [FlagSpace.toward]
        nlinarith [mul_nonneg h3 h2]
    · exact .inr hE
  have h0 : γ 0 = pieceCentre hsep φ := γ.source
  have h1 : γ 1 = .point _ φ z := γ.target
  have hp : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  rcases hp.subset_or_subset hEo hEc.isOpen_compl
    (disjoint_compl_right.mono_left sdiff_subset) hγ with h | h
  · exact iff_of_true (h1 ▸ h ⟨1, rfl⟩).1 (h0 ▸ h ⟨0, rfl⟩).1
  · exact iff_of_false (h1 ▸ h ⟨1, rfl⟩) (h0 ▸ h ⟨0, rfl⟩)

/-- All sides of a piece have one centre. -/
theorem pieceCentre_eq (u : LakeSide P) (b : Bool) :
    pieceCentre hsep (u, b) = pieceCentre hsep (u, false) := by
  cases b
  · rfl
  · exact FlagSpace.point_step (s := drawnChanges hsep) (i := 0) (by simp) (u, false)

/-- All sides of a piece have one centre. -/
theorem pieceCentre_nextLake (u : LakeSide P) :
    pieceCentre hsep (nextLake u, false) = pieceCentre hsep (u, false) :=
  (FlagSpace.point_step (s := drawnChanges hsep) (i := 1) (by simp) (u, true)).trans
    (pieceCentre_eq u true)

/-- The pieces beside a segment are on one side of the curve. -/
theorem pieceCentre_mateLake_mem_iff {E : Set (DrawnSurface P hsep)}
    (hE : MarkedSurface.IsDisk E (rimSet P hsep)) {u : LakeSide P} {x : Place P.count}
    (hu : u.1 = .seg x) : pieceCentre hsep (mateLake hsep u, false) ∈ E ↔
      pieceCentre hsep (u, false) ∈ E := by
  have h1 := edgeArc_notMem_rimSet hsep (φ := (u, false)) hu
    (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 by norm_num)
  rw [edgeArc, if_pos le_rfl] at h1
  have e := FlagSpace.point_step (s := drawnChanges hsep) (i := 2) (z := sidePoint 0 1)
    (by simp [sidePoint]) (u, false)
  rw [drawnChanges_two] at e
  rw [← pieceCentre_eq (mateLake hsep u) true, ← mem_iff_pieceCentre_mem hE h1,
    ← mem_iff_pieceCentre_mem hE (e ▸ h1)]
  exact Iff.of_eq (congrArg (· ∈ E) e)

/-- **A disc bounded by the curve is one of its sides.** -/
theorem exists_isColouring {E : Set (DrawnSurface P hsep)}
    (hE : MarkedSurface.IsDisk E (rimSet P hsep)) :
    ∃ col, P.IsColouring col ∧ sideSet hsep col = E := by
  classical
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  let c : LakeSide P → Prop := fun u => pieceCentre hsep (u, false) ∈ E
  have hnext : ∀ u, c (nextLake u) ↔ c u := fun u =>
    Iff.of_eq (congrArg (· ∈ E) (pieceCentre_nextLake u))
  let col : Place P.count → Bool := fun x =>
    decide (∃ (y : Place P.count) (h : C.kind y.1 = .lake), P.gapSetoid x y ∧ c ⟨.seg y, h⟩)
  have hcol : ∀ (x : Place P.count) (h : C.kind x.1 = .lake),
      col x = true ↔ c ⟨.seg x, h⟩ := fun x h => by
    refine decide_eq_true_iff.trans ⟨?_, fun h' => ⟨x, h, Setoid.refl' _ _, h'⟩⟩
    rintro ⟨y, hy, hxy, hc⟩
    obtain rfl | rfl := (P.gapSetoid_iff_mateGap (hne h) (hne hy)).1 hxy
    · exact hc
    · exact (pieceCentre_mateLake_mem_iff hE (u := ⟨.seg x, h⟩) rfl).1 hc
  have hcol' : ∀ {x y : Place P.count} (hx : C.kind x.1 = .lake) (hy : C.kind y.1 = .lake),
      (c ⟨.seg x, hx⟩ ↔ c ⟨.seg y, hy⟩) → col x = col y := fun hx hy h =>
    Bool.eq_iff_iff.2 (((hcol _ hx).trans h).trans (hcol _ hy).symm)
  have hbefore : ∀ (p : Point P.count) (h : C.kind p.1 = .lake),
      c ⟨.along p, h⟩ ↔ c ⟨.seg (P.gapBefore p), h⟩ := fun p h => by
    have e : nextLake ⟨.seg (P.gapBefore p), h⟩ = ⟨.along p, h⟩ :=
      Subtype.ext ((val_nextLake _).trans (show P.cutNext _ = _ from dif_pos p.2.2))
    rw [← e]
    exact hnext _
  have hmate : ∀ {x : Place P.count} (h : C.kind x.1 = .lake)
      (h' : C.kind (P.mateGap x).1 = .lake),
      c ⟨.seg (P.mateGap x), h'⟩ ↔ c ⟨.seg x, h⟩ := fun h h' =>
    pieceCentre_mateLake_mem_iff hE (u := ⟨.seg _, h⟩) rfl
  have hpoint : ∀ (p : Point P.count) (h : C.kind p.1 = .lake),
      ¬ (c ⟨.seg p.place, h⟩ ↔ c ⟨.seg (P.gapBefore p), h⟩) := by
    intro p hp h
    let φ : LakeSide P × Bool := (⟨.along p, hp⟩, false)
    have hr : .point _ φ (sidePoint 0 0) ∈ rimSet P hsep :=
      ⟨φ, ⟨p, rfl⟩, _, by simp [sidePoint], rfl⟩
    have key : ∀ ψ : LakeSide P × Bool, SharesCells (drawnChanges hsep) (sidePoint 0 0).1 φ ψ →
        (c ψ.1 ↔ c ⟨.seg p.place, hp⟩) := by
      intro ψ h'
      obtain ⟨u, hu, hw⟩ : ∃ u : LakeSide P, (c u ↔ c ψ.1) ∧ tailPlace u.1 = vertexPlace ψ := by
        refine ⟨if ψ.2 then nextLake ψ.1 else ψ.1, ?_, rfl⟩
        split_ifs
        exacts [hnext _, Iff.rfl]
      have h' := (sameCycle_turnPlace_point (hne hp)).1 ((sharesVertex_iff hsep).1 h')
      rw [← hw] at h'
      rw [← hu]
      obtain ⟨x | q | q, hq⟩ := u
      · obtain rfl | h' : x = p.place ∨ x = (P.matePoint p).place := h'
        · exact Iff.rfl
        · obtain rfl : x = P.mateGap (P.gapBefore p) := h'.trans (P.mateGap_gapBefore (hne hp)).symm
          exact (hmate hp hq).trans h.symm
      · refine (hbefore q hq).trans ?_
        obtain h' | h' : q.place = p.place ∨ q.place = (P.matePoint p).place := h'
        · obtain rfl := Pattern.place_injective h'
          exact h.symm
        · obtain rfl := Pattern.place_injective h'
          have e := P.mateGap_place (hne hp)
          simp only [← e] at *
          exact hmate hp _
      · exact hq.elim
    -- near the point all pieces are on one side
    have hU := FlagSpace.isOpen_star (s := drawnChanges hsep) (sidePoint 0 0).1 φ
    have hφU := FlagSpace.point_mem_star (s := drawnChanges hsep) φ (sidePoint 0 0)
    have hside : ∀ q ∈ FlagSpace.star (drawnChanges hsep) (sidePoint 0 0).1 φ, q ∉ rimSet P hsep →
        (q ∈ E ↔ c ⟨.seg p.place, hp⟩) := by
      rintro _ ⟨ψ, e, hψ, -⟩ hq
      rw [e] at hq ⊢
      refine (mem_iff_pieceCentre_mem hE hq).trans (Iff.trans ?_ (key ψ hψ))
      exact Iff.of_eq (congrArg (· ∈ E) (pieceCentre_eq ψ.1 ψ.2))
    by_cases hc : c ⟨.seg p.place, hp⟩
    · obtain ⟨e, he⟩ := exists_chart_drawn hsep (.point _ φ (sidePoint 0 0))
      refine hE.notMem_interior_of_mem_circle hr e he (mem_interior.2 ⟨_, fun q hq => ?_, hU, hφU⟩)
      by_cases hqr : q ∈ rimSet P hsep
      · exact hE.circle_subset_disc hqr
      · exact (hside q hq hqr).2 hc
    · obtain ⟨q, hq, hqE, hqr⟩ := mem_closure_iff.1 (hE.circle_subset_closure_diff hr) _ hU hφU
      exact hc ((hside q hq hqr).1 hqE)
  have hC : P.IsColouring col := {
    segment := fun x y h => by
      refine decide_eq_decide.2 ⟨?_, ?_⟩
      · rintro ⟨z, hz, h', hc⟩
        exact ⟨z, hz, Setoid.trans' _ (Setoid.symm' _ h) h', hc⟩
      · rintro ⟨z, hz, h', hc⟩
        exact ⟨z, hz, Setoid.trans' _ h h', hc⟩
    corner := fun d hd => by
      refine hcol' ((C.kind_next d).trans hd) hd ?_
      have e : nextLake ⟨.seg ⟨d, Fin.last _⟩, hd⟩ =
          ⟨.seg ⟨C.next d, 0⟩, (C.kind_next d).trans hd⟩ :=
        Subtype.ext ((val_nextLake _).trans (show P.cutNext _ = _ from dif_neg (lt_irrefl _)))
      rw [← e]
      exact hnext _
    point := fun p hp => by
      exact Bool.eq_not.2 fun e => hpoint p hp
        ((hcol _ hp).symm.trans ((Bool.eq_iff_iff.1 e).trans (hcol _ hp)))
    arc := fun p hp => by
      refine hcol' ((P.kind_arc p).trans hp) hp (Iff.trans ?_ (hbefore p hp))
      exact (Iff.of_eq (congrArg c (Subtype.ext (val_nextLake _)))).symm.trans
        (hnext ⟨.along p, hp⟩) }
  have hcol2 : ∀ u : LakeSide P, InColour P col u.1 ↔ c u := by
    rintro ⟨x | p | p, h⟩
    · exact (and_iff_right h).trans (hcol x h)
    · exact (and_iff_right h).trans ((hcol (P.gapBefore p) h).trans (hbefore p h).symm)
    · exact h.elim
  refine ⟨col, hC, ext fun q => ?_⟩
  by_cases hq : q ∈ rimSet P hsep
  · exact iff_of_true ((sideSet_inter hC).ge hq).1 (hE.circle_subset_disc hq)
  · obtain ⟨φ, z, rfl⟩ := FlagSpace.exists_point q
    rw [mem_iff_pieceCentre_mem hE hq, pieceCentre_eq φ.1 φ.2]
    refine Iff.trans ⟨?_, fun h => ⟨φ, h, z, rfl⟩⟩ (hcol2 φ.1)
    rintro ⟨ψ, hψ, w, e⟩
    obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 e.symm
    exact ((inColour_iff_or_mem_rimSet hC h).resolve_right hq).2 hψ

/-- **The boundary of a surface is trivial** when the curve has a trivial side. -/
theorem hasTrivialBoundary_iff (hreg : C.HasRegularVertices)
    (hm : Published5.IsBoundaryPattern (markSet P hsep)) {p : Point P.count}
    (hp : C.kind p.1 = .lake) (hcr : P.crossings ≤ 3) : P.HasTrivialBoundary ↔
      ∃ E, Published5.IsTrivialSide (markSet P hsep) (rimSet P hsep) E := by
  refine ⟨fun ⟨col, h⟩ => ⟨_, (isTrivialSide_iff hreg h.isColouring hm hp hcr).1 h⟩, ?_⟩
  rintro ⟨E, h⟩
  obtain ⟨f, -, hf, hfE, hfC, -⟩ := id h
  obtain ⟨col, hcol, rfl⟩ := exists_isColouring ⟨f, hf, hfE, hfC⟩
  exact ⟨col, (isTrivialSide_iff hreg hcol hm hp hcr).2 h⟩

/-- **Useful complexes.** A complex whose marked edges are a boundary pattern is useful when every
disc in it that crosses them at most three times has a trivial side on the boundary. -/
theorem isUseful_iff (hreg : C.HasRegularVertices) (hsep : C.HasSeparateCaps)
    (hm : ∀ d, C.kind d = .lake → C.mark d = true →
      Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} = 2 ∨
        Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} = 3) :
    C.IsUseful ↔ ∀ P : C.Pattern, P.IsDisc → P.crossings ≤ 3 →
      ∃ E, Published5.IsTrivialSide (markSet P hsep) (rimSet P hsep) E :=
  forall_congr' fun _ => forall_congr' fun hP => forall_congr' fun hcr =>
    hasTrivialBoundary_iff hreg ((isBoundaryPattern_markSet_iff hsep hreg).2 hm)
      hP.2.2.choose_spec hcr

end Links5
