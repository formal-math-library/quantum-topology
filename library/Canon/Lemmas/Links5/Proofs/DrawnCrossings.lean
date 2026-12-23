/-
The crossings of the marked edges and a curve drawn on the boundary of a complex.
-/
import Canon.Lemmas.Links5.Proofs.DrawnMarks
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.Surface.CrossingOrPush

/-!
# The crossings of the marked edges and a curve

The curve made of the arcs of a surface meets the marked edges of a complex at the points of the
surface on these edges, and crosses them there from one side to the other.

## Main results

* `Links5.encard_markSet_inter_rimSet`: the number of the crossings.
* `Links5.transverse_markSet_rimSet`.
-/

open Equiv Set Topology StateCircles FlagSurface Published5
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} (hsep : C.HasSeparateCaps)

/-- The points of the surface in the lakes on marked edges. -/
abbrev MarkPoint (P : C.Pattern) : Type :=
  {p : Point P.count // C.kind p.1 = .lake ∧ C.mark p.1 = true}

/-- A point of the surface on the boundary. -/
noncomputable def crossingPoint (p : MarkPoint P) : DrawnSurface P hsep :=
  .point _ (⟨.along p.1, p.2.1⟩, false) (sidePoint 0 0)

/-- Points are on the boundary once for each edge. -/
theorem crossingPoint_eq_iff {p q : MarkPoint P} :
    crossingPoint hsep p = crossingPoint hsep q ↔ q.1 = p.1 ∨ q.1 = P.matePoint p.1 := by
  rw [crossingPoint, crossingPoint, FlagSpace.point_eq_point_iff]
  refine (and_iff_right rfl).trans ((sharesVertex_iff hsep).trans ?_)
  refine (sameCycle_turnPlace_point (by rw [p.2.1]; decide)).trans ?_
  exact or_congr Pattern.place_injective.eq_iff Pattern.place_injective.eq_iff

/-- The flags of a marked edge are not those of an arc. -/
theorem edgeArc_notMem_rimSet {φ : LakeSide P × Bool} {x : Place P.count} (hφ : φ.1.1 = .seg x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) : edgeArc (drawnChanges hsep) φ t ∉ rimSet P hsep := by
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  rintro ⟨ψ, ⟨p, hp⟩, z, hz, e⟩
  obtain ⟨hz1, e'⟩ := exists_edgeArc_eq (s := drawnChanges hsep) (x := ψ) hz
  have key : ψ.1 = φ.1 ∨ ψ.1 = mateLake hsep φ.1 := by
    obtain ⟨h | h, -⟩ | ⟨h | h, -⟩ := edgeArc_eq_edgeArc (changes_changes hb) hb.comm ht
      ⟨hz1.1, hz1.2.trans one_le_two⟩ (e.symm.trans e')
    · exact .inl (congrArg Prod.fst h)
    · exact .inr (congrArg Prod.fst (h.trans (drawnChanges_two hsep φ)))
    · exact .inl (by rw [h]; rfl)
    · exact .inr (congrArg Prod.fst (h.trans (drawnChanges_two hsep _)))
  rcases key with h | h
  · have h := hp.symm.trans ((congrArg Subtype.val h).trans hφ)
    cases h
  · have h := congrArg Subtype.val h
    rw [hp, val_mateLake, hφ] at h
    cases h

/-- **The curve meets the marked edges at points of the surface.** -/
theorem markSet_inter_rimSet :
    markSet P hsep ∩ rimSet P hsep = range (crossingPoint (P := P) hsep) := by
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  ext q
  constructor
  · rintro ⟨⟨φ, ⟨x, hx, hm⟩, z, hz, rfl⟩, hr⟩
    have hz1 : z.1 1 = 0 := by
      by_contra hz1
      obtain ⟨h, e⟩ := exists_edgeArc_eq (s := drawnChanges hsep) (x := φ) hz
      exact edgeArc_notMem_rimSet hsep hx ⟨h.1.lt_of_ne' hz1, h.2.trans_lt one_lt_two⟩ (e ▸ hr)
    obtain rfl : z = sidePoint 0 0 := by rw [← hz1]; exact eq_sidePoint hz
    obtain ⟨⟨u, hu⟩, hM, e⟩ := exists_tail_at_vertex hsep (A := markSides P)
      (fun u => drawnMate_mem_markSides) ⟨x, hx, hm⟩
    obtain ⟨y, hy, hm'⟩ := hM
    obtain rfl : u = .seg y := hy
    rw [e] at hr ⊢
    obtain ⟨ψ, hψ, w, -, e'⟩ := hr
    obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 e'
    obtain ⟨⟨v, hv⟩, ⟨p, hp⟩, e''⟩ := exists_tail_at_vertex hsep (A := {u | ∃ p, u = .along p})
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) hψ
    obtain rfl : v = .along p := hp
    have h' := (sharesVertex_iff hsep).1 (FlagSpace.point_eq_point_iff.1 (e''.symm.trans e')).2
    obtain rfl | rfl := (sameCycle_turnPlace_point (hne hv)).1 h'
    · exact ⟨⟨p, hv, hm'⟩, e''.symm.trans e'⟩
    · rw [show (P.matePoint p).place.1 = C.boundaryMate p.1 from P.fst_matePoint p,
        mark_boundaryMate] at hm'
      exact ⟨⟨p, hv, hm'⟩, e''.symm.trans e'⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨(⟨.seg p.1.place, p.2.1⟩, false), ⟨_, rfl, p.2.2⟩, sidePoint 0 0, by simp [sidePoint],
      ?_⟩, ⟨_, ⟨p.1, rfl⟩, sidePoint 0 0, by simp [sidePoint], rfl⟩⟩
    exact FlagSpace.point_eq_point_iff.2 ⟨rfl, (sharesVertex_iff hsep).2 (.refl _ _)⟩

/-- **The number of the crossings.** -/
theorem encard_markSet_inter_rimSet :
    (markSet P hsep ∩ rimSet P hsep).encard = P.crossings := by
  have hg : ∀ p : MarkPoint P, C.kind p.1.1 ≠ .glued := fun p => by rw [p.2.1]; decide
  have hk : ∀ d, C.kind (C.boundaryMate d) = .lake ↔ C.kind d = .lake := fun d =>
    ⟨fun h => by have := hsep _ h; rwa [boundaryMate_boundaryMate] at this, fun h => hsep _ h⟩
  let f : Perm (MarkPoint P) := P.matePoint.subtypePerm fun p => by
    rw [fst_matePoint, mark_boundaryMate, hk]
  have hf : ∀ p, f (f p) = p := fun p => Subtype.ext (P.matePoint_matePoint p.1)
  have hf' : ∀ p, f p ≠ p := fun p e => boundaryMate_ne (hg p)
    ((P.fst_matePoint p.1).symm.trans (congrArg (fun p : MarkPoint P => p.1.1) e))
  have hcard : Nat.card (Quotient (Perm.SameCycle.setoid f)) =
      Nat.card (range (crossingPoint (P := P) hsep)) := by
    have hiff : ∀ p q, f.SameCycle p q ↔ crossingPoint hsep p = crossingPoint hsep q := fun p q =>
      (sameCycle_iff_of_involutive hf).trans ((or_congr Subtype.ext_iff Subtype.ext_iff).trans
        (crossingPoint_eq_iff hsep).symm)
    refine Nat.card_eq_of_bijective (Quotient.lift (fun p => ⟨crossingPoint hsep p, p, rfl⟩)
      fun p q h => Subtype.ext ((hiff p q).1 h)) ⟨fun p q e => ?_, fun ⟨_, p, hp⟩ => ?_⟩
    · induction p using Quotient.inductionOn with | _ p => ?_
      induction q using Quotient.inductionOn with | _ q => ?_
      exact Quotient.sound ((hiff p q).2 (congrArg Subtype.val e))
    · exact ⟨Quotient.mk _ p, Subtype.ext hp⟩
  have hsum : Nat.card (MarkPoint P) = ∑ d with C.mark d ∧ C.kind d = .lake, P.count d := by
    have e : ({p | C.kind p.1 = .lake ∧ C.mark p.1 = true} : Finset (Point P.count)) =
        ({d | C.mark d ∧ C.kind d = .lake} : Finset (Fin C.size)).sigma fun _ => .univ := by
      ext p
      simp [and_comm]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, e, Finset.card_sigma]
    simp
  have h2 := two_mul_card_cycles_of_involutive hf hf'
  rw [markSet_inter_rimSet, ← (toFinite _).cast_ncard_eq, crossings, ← hsum, ← h2, hcard]
  simp [Nat.card_coe_set_eq]

/-- The two marked segments at a crossing are on different sides of the curve. -/
theorem exists_segment_near {col : Place P.count → Bool} (hcol : P.IsColouring col)
    (p : MarkPoint P) : ∃ φ : LakeSide P × Bool, φ.1.1 ∈ markSides P ∧ InColour P col φ.1.1 ∧
      edgeArc (drawnChanges hsep) φ 0 = crossingPoint hsep p := by
  have hg : C.kind p.1.1 ≠ .glued := by rw [p.2.1]; decide
  have key : ∀ x : Place P.count, C.kind x.1 = .lake ∧ C.mark x.1 = true → col x = true →
      (turnPlace P).SameCycle p.1.place x → ∃ φ : LakeSide P × Bool, φ.1.1 ∈ markSides P ∧
        InColour P col φ.1.1 ∧ edgeArc (drawnChanges hsep) φ 0 = crossingPoint hsep p :=
    fun x hx hc h => by
      refine ⟨(⟨.seg x, hx.1⟩, false), ⟨x, rfl, hx.2⟩, ⟨hx.1, hc⟩, ?_⟩
      rw [edgeArc, if_pos zero_le_one]
      exact FlagSpace.point_eq_point_iff.2 ⟨rfl, (sharesVertex_iff hsep).2 h.symm⟩
  by_cases hc : col p.1.place = true
  · exact key _ p.2 hc (.refl _ _)
  · refine key (P.matePoint p.1).place ?_ (by rw [hcol.apply_place_matePoint p.2.1]; simpa using hc)
      ((sameCycle_turnPlace_point hg).2 (.inr rfl))
    rw [show (P.matePoint p.1).place.1 = C.boundaryMate p.1.1 from P.fst_matePoint p.1,
      mark_boundaryMate]
    exact ⟨hsep _ p.2.1, p.2.2⟩

/-- **The curve crosses the marked edges.** -/
theorem transverse_markSet_rimSet {col : Place P.count → Bool} (hcol : P.IsColouring col)
    (hm : IsBoundaryPattern (markSet P hsep)) :
    MarkedSurface.Transverse ∅ (markSet P hsep) (rimSet P hsep) := by
  have hS := exists_chart_drawn (P := P) hsep
  set V := vertices (markSet P hsep)
  have hVc : IsClosed V := hm.finite_vertices.isClosed
  have hV : ∀ {x}, HasValence (markSet P hsep) x 2 → x ∉ V := fun h hx =>
    hx.2 ((hasValence_two_iff hS).1 h)
  have hpV : ∀ q : MarkPoint P, crossingPoint hsep q ∉ V := fun q =>
    hV (hasValence_markSet_point hsep q.2.1 q.2.2 rfl)
  have hrV : ∀ x ∈ rimSet P hsep, x ∉ V := fun x hx hxV => by
    obtain ⟨q, rfl⟩ := (markSet_inter_rimSet hsep).le ⟨hxV.1, hx⟩
    exact hpV q hxV
  refine MarkedSurface.transverse_comm.1 (MarkedSurface.Transverse.congr_of_isClosed
    (L := markSet P hsep \ V) ?_ hVc hrV fun x hx => ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩)
  refine ⟨fun p hp _ => ?_, fun p _ h => h.elim⟩
  have hfin : (rimSet P hsep ∩ (markSet P hsep \ V)).Finite :=
    (toFinite (range (crossingPoint (P := P) hsep))).subset fun x hx =>
      (markSet_inter_rimSet hsep).le ⟨hx.2.1, hx.1⟩
  rcases Surface.crossing_or_exists_fewer (A := rimSet P hsep) (B := markSet P hsep \ V) (C := ∅)
    (fun x hx => (hasValence_rimSet hsep hx).planarAt_line hS)
    (fun x hx => (not_not.1 fun h => hx.2 ⟨hx.1, h⟩ :
      MarkedSurface.PlanarAt (markSet P hsep) x {z | z.im = 0}).of_inter_eq hVc.isOpen_compl hx.2
        (by ext y; simp)) hfin isClosed_empty hp (notMem_empty p) with h | ⟨⟨e, hpe, hp0,
          hball, hA, hB⟩, -⟩
  · exact h
  obtain ⟨q, rfl⟩ := (markSet_inter_rimSet hsep).le ⟨hp.2.1, hp.1⟩
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  have key : ∀ {col}, P.IsColouring col → ∃ x ∈ sideSet hsep col \ rimSet P hsep,
      x ∈ e.source ∧ e x ∈ Metric.ball 0 1 ∧ 0 < (e x).im := by
    intro col hcol
    obtain ⟨φ, hφM, hφ, h0⟩ := exists_segment_near hsep hcol q
    have hW : ∀ᶠ t in 𝓝[>] (0 : ℝ), edgeArc (drawnChanges hsep) φ t ∈
        e.source ∩ e ⁻¹' Metric.ball 0 1 :=
      ((continuous_edgeArc φ).continuousAt.continuousWithinAt.eventually_mem
        ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          (by rw [h0]; exact ⟨hpe, by simp [hp0]⟩)))
    obtain ⟨t, ⟨hts, htb⟩, ht⟩ := (hW.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num))).exists
    obtain ⟨x, hx, -⟩ := id hφM
    have hr := edgeArc_notMem_rimSet hsep hx ht
    have hm : edgeArc (drawnChanges hsep) φ t ∈ markSet P hsep := by
      refine edgeArc_mem_edgeSet (s := drawnChanges hsep) ?_ ?_ t <;> exact hφM
    have him : 0 ≤ (e (edgeArc (drawnChanges hsep) φ t)).im := hB _
      ⟨hm, hV (hasValence_edgeArc (changes_changes hb) hb.comm hb.ne₀
        hb.ne₀₂ (G := {φ | φ.1.1 ∈ markSides P}) (fun φ h => h) hφM ht)⟩ hts
          (Metric.ball_subset_closedBall htb)
    refine ⟨_, ⟨?_, hr⟩, hts, htb, him.lt_of_ne' fun h => hr ((hA _ hts).2 h)⟩
    rw [edgeArc]
    split_ifs
    exacts [⟨φ, hφ, _, rfl⟩, ⟨drawnChanges hsep 0 φ, hφ, _, rfl⟩]
  obtain ⟨x, hx, hxs, hxb, hxi⟩ := key hcol
  obtain ⟨y, hy, hys, hyb, hyi⟩ := key hcol.not
  have hZ : IsPreconnected (e.symm '' (Metric.ball 0 1 ∩ {w | 0 < w.im})) :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (e.continuousOn_symm.mono fun w hw => hball (Metric.ball_subset_closedBall hw.1))
  have hd : Disjoint (sideSet hsep col \ rimSet P hsep)
      (sideSet hsep (fun x => !col x) \ rimSet P hsep) :=
    disjoint_left.2 fun x hx hx' => hx.2 ((sideSet_inter (hsep := hsep) hcol).le ⟨hx.1, hx'.1⟩)
  have hZu : e.symm '' (Metric.ball 0 1 ∩ {w | 0 < w.im}) ⊆
      (sideSet hsep col \ rimSet P hsep) ∪ (sideSet hsep (fun x => !col x) \ rimSet P hsep) := by
    rintro _ ⟨w, ⟨hwb, hwi⟩, rfl⟩
    have hwt := hball (Metric.ball_subset_closedBall hwb)
    have hr : e.symm w ∉ rimSet P hsep := fun h => by
      have := (hA _ (e.map_target hwt)).1 h
      rw [e.right_inv hwt] at this
      exact hwi.ne' this
    rcases sideSet_union (hsep := hsep) (col := col) ▸ mem_univ (e.symm w) with h | h
    exacts [.inl ⟨h, hr⟩, .inr ⟨h, hr⟩]
  exact disjoint_left.1 hd (hZ.subset_left_of_subset_union (isOpen_sideSet_diff hcol)
    (isOpen_sideSet_diff hcol.not) hd hZu ⟨x, ⟨e x, ⟨hxb, hxi⟩, e.left_inv hxs⟩, hx⟩
      ⟨e y, ⟨hyb, hyi⟩, e.left_inv hys⟩) hy |>.elim

end Links5
