/-
The marked edges and a curve drawn on the boundary of a complex.
-/
import Canon.Lemmas.Links5.Proofs.DrawnCurve

/-!
# The marked edges and a curve on the boundary

The marked edges of a complex are a boundary pattern when two or three of them meet at each vertex
on them. The curve made of the arcs of a surface crosses them at the points of the surface.

## Main definitions

* `Links5.markSides`: the sides of the marked edges.
* `Links5.cornerFlag`: a flag at the tail of a dart.

## Main results

* `Links5.hasValence_drawn`: the number of edges at a vertex.
* `Links5.isBoundaryPattern_markSet_iff`: when the marked edges are a boundary pattern.
-/

open Equiv Set StateCircles FlagSurface Published5
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

/-- A set has one valence at a point of a surface. -/
theorem hasValence_unique {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {K : Set S} {x : S} {m n : ℕ}
    (hm : HasValence K x m) (hn : HasValence K x n) : m = n := by
  obtain ⟨D, rfl, hD, e, he, he0, heK⟩ := hm.exists_star hS
  obtain ⟨D', rfl, hD', e', he', he0', heK'⟩ := hn.exists_star hS
  exact MarkedSurface.card_eq_of_charts hD hD' e e' he he0 heK he' he0' heK'

variable {C : PatternedComplex} {P : C.Pattern} (hsep : C.HasSeparateCaps)

/-- The boundary with a curve drawn on it has charts from the plane. -/
theorem exists_chart_drawn (x : DrawnSurface P hsep) :
    ∃ e : OpenPartialHomeomorph (DrawnSurface P hsep) ℂ, x ∈ e.source := by
  have := Fintype.ofFinite (LakeSide P × Bool)
  exact exists_chart_flagSpace (isFlagSurface_drawn hsep) x

/-- A graph on the boundary has the valence at a vertex that its sides tell. -/
theorem hasValence_drawn {A : Set P.CutDart} (hA : ∀ u ∈ A, drawnMate P u ∈ A)
    (φ : LakeSide P × Bool) {n : ℕ}
    (hn : Nat.card {u : LakeSide P // u.1 ∈ A ∧
      (turnPlace P).SameCycle (vertexPlace φ) (tailPlace u.1)} = n) :
    HasValence (edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A}) (.point _ φ (sidePoint 0 0)) n := by
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  have : Finite {u : LakeSide P // u.1 ∈ A ∧
      (turnPlace P).SameCycle (vertexPlace φ) (tailPlace u.1)} := inferInstance
  refine hasValence_vertex (changes_changes hb) hb.comm hb.ne₀ hb.ne₀₂ (fun φ h => h) hn
    (f := fun u => (u.1, false)) (fun u => u.2.1) (fun u => (sharesVertex_iff hsep).2 u.2.2)
    (fun u v h => ?_) fun ψ hψ h => ?_
  · rcases h with h | h
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact absurd (congrArg Prod.snd (h.trans (mateChange_mateLake hsep _))) Bool.false_ne_true
  · obtain ⟨u, _ | _⟩ := ψ
    · exact ⟨⟨u, hψ, (sharesVertex_iff hsep).1 h⟩, .inl rfl⟩
    · have h' : (turnPlace P).SameCycle (vertexPlace φ)
          (vertexPlace (drawnChanges hsep 2 (u, true))) := (sharesVertex_iff hsep).1
        (h.trans (.step (i := 2) (by simp [sidePoint]) (u, true)))
      rw [drawnChanges_two] at h'
      refine ⟨⟨mateLake hsep u, hA _ hψ, h'⟩, .inr ?_⟩
      exact ((mateChange_mateLake hsep _).trans (by simp [mateLake_mateLake])).symm

/-- At a vertex of a graph on the boundary one of its sides begins. -/
theorem exists_tail_at_vertex {A : Set P.CutDart} (hA : ∀ u ∈ A, drawnMate P u ∈ A)
    {φ : LakeSide P × Bool} (hφ : φ.1.1 ∈ A) :
    ∃ u : LakeSide P, u.1 ∈ A ∧ FlagSpace.point (drawnChanges hsep) φ (sidePoint 0 0) =
      .point _ (u, false) (sidePoint 0 0) := by
  obtain ⟨u, _ | _⟩ := φ
  · exact ⟨u, hφ, rfl⟩
  · refine ⟨mateLake hsep u, hA _ hφ, ?_⟩
    rw [← FlagSpace.point_step (s := drawnChanges hsep) (i := 2) (by simp [sidePoint]) (u, true),
      drawnChanges_two]
    rfl

/-- A graph on the boundary has valence two at the inner points of its edges. -/
theorem hasValence_drawn_edge {A : Set P.CutDart} {φ : LakeSide P × Bool} (hφ : φ.1.1 ∈ A)
    {z : stdSimplex ℝ (Fin 3)} (hz : z.1 2 = 0) (hz' : z.1 1 ≠ 0) :
    HasValence (edgeSet (drawnChanges hsep) {ψ | ψ.1.1 ∈ A}) (.point _ φ z) 2 := by
  have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
  obtain ⟨h, e⟩ := exists_edgeArc_eq (s := drawnChanges hsep) (x := φ) hz
  rw [e]
  exact hasValence_edgeArc (changes_changes hb) hb.comm hb.ne₀ hb.ne₀₂ (fun φ h => h) hφ
    ⟨h.1.lt_of_ne' hz', h.2.trans_lt one_lt_two⟩

include hsep in
/-- The two sides of one kind at a point of the surface. -/
theorem card_sides_point {A : Set P.CutDart} {p : Point P.count} (hp : C.kind p.1 = .lake)
    {f : Point P.count → P.CutDart} (hf : ∀ q, tailPlace (f q) = q.place)
    (hfl : ∀ q, C.kind q.1 = .lake → InLake P (f q)) (hfA : f p ∈ A) (hfA' : f (P.matePoint p) ∈ A)
    (hA : ∀ u ∈ A, ∀ q : Point P.count, tailPlace u = q.place → u = f q) :
    Nat.card {u : LakeSide P // u.1 ∈ A ∧ (turnPlace P).SameCycle p.place (tailPlace u.1)} = 2 := by
  have hg : C.kind p.1 ≠ .glued := by rw [hp]; decide
  have hk : C.kind (P.matePoint p).1 = .lake := by rw [fst_matePoint]; exact hsep _ hp
  refine Nat.card_eq_two_iff.2 ⟨⟨⟨f p, hfl p hp⟩, hfA, by rw [hf]⟩, ⟨⟨f (P.matePoint p), hfl _ hk⟩,
    hfA', by rw [hf]; exact (sameCycle_turnPlace_point hg).2 (.inr rfl)⟩, ?_, ?_⟩
  · intro e
    have e := congrArg (fun u => tailPlace u.1.1) e
    simp only [hf] at e
    exact boundaryMate_ne hg ((congrArg Sigma.fst (Pattern.place_injective e)).trans
      (P.fst_matePoint p)).symm
  · refine eq_univ_of_forall fun ⟨⟨u, hu⟩, huA, h⟩ => ?_
    rcases (sameCycle_turnPlace_point hg).1 h with h | h
    · exact .inl (Subtype.ext (Subtype.ext (hA u huA _ h)))
    · exact .inr (Subtype.ext (Subtype.ext (hA u huA _ h)))

/-- **The curve has valence two.** -/
theorem hasValence_rimSet {x : DrawnSurface P hsep} (hx : x ∈ rimSet P hsep) :
    HasValence (rimSet P hsep) x 2 := by
  obtain ⟨φ, ⟨p, hp⟩, z, hz, rfl⟩ := hx
  by_cases hz' : z.1 1 = 0
  · rw [eq_sidePoint hz, hz']
    refine hasValence_drawn hsep (A := {u | ∃ p, u = .along p}) ?_ φ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨q, hq, e⟩ : ∃ q : Point P.count, C.kind q.1 = .lake ∧ vertexPlace φ = q.place := by
      obtain ⟨⟨_, h⟩, _ | _⟩ := φ
      · obtain rfl := hp
        exact ⟨p, h, rfl⟩
      · obtain rfl := hp
        refine ⟨P.arc p, (P.kind_arc p).trans h, ?_⟩
        show tailPlace (nextLake _).1 = _
        rw [val_nextLake]
        rfl
    rw [e]
    exact card_sides_point hsep hq (f := .along) (fun _ => rfl) (fun _ h => h) ⟨_, rfl⟩ ⟨_, rfl⟩
      fun u ⟨p, hp⟩ q h => by
        subst hp
        exact congrArg CutDart.along (Pattern.place_injective h)
  · exact hasValence_drawn_edge hsep (A := {u | ∃ p, u = .along p}) ⟨p, hp⟩ hz hz'

/-- The sides of the marked edges. -/
def markSides (P : C.Pattern) : Set P.CutDart := {u | ∃ x, u = .seg x ∧ C.mark x.1 = true}

/-- The other side of a marked edge is marked. -/
theorem drawnMate_mem_markSides {u : P.CutDart} (h : u ∈ markSides P) :
    drawnMate P u ∈ markSides P := by
  obtain ⟨x, rfl, h⟩ := h
  exact ⟨_, rfl, by rw [fst_mateGap, mark_boundaryMate, h]⟩

/-- The vertex of the complex at the tail of a dart of a lake. -/
def cornerFlag {d : Fin C.size} (h : C.kind d = .lake) : LakeSide P × Bool :=
  (⟨.seg ⟨d, 0⟩, h⟩, false)

/-- **The marked edges at a vertex of the complex.** -/
theorem hasValence_markSet_corner (hreg : C.HasRegularVertices) {d : Fin C.size}
    (hd : C.kind d = .lake) :
    HasValence (markSet P hsep) (.point _ (cornerFlag hd) (sidePoint 0 0))
      (Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e}) := by
  refine hasValence_drawn hsep (A := markSides P) (fun u => drawnMate_mem_markSides) _ ?_
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  refine (Nat.card_congr (Equiv.ofBijective (fun e => ⟨⟨.seg ⟨e.1, 0⟩, e.2.2.1⟩, ⟨_, rfl, e.2.1⟩,
    sameCycle_turnPlace_corner.2 ⟨e.1, (vertexSetoid_iff_sameCycle hreg (hne hd)
      (hne e.2.2.1)).1 e.2.2.2, rfl⟩⟩) ⟨fun e e' h => ?_, ?_⟩)).symm
  · exact Subtype.ext (congrArg Sigma.fst (CutDart.seg.inj (congrArg (fun u => u.1.1) h)))
  · rintro ⟨⟨u, hu⟩, hM, h⟩
    obtain ⟨x, hx', hx⟩ := id hM
    obtain rfl : u = .seg x := hx'
    obtain ⟨e, he, rfl⟩ := sameCycle_turnPlace_corner.1 h
    exact ⟨⟨e, hx, hu, (vertexSetoid_iff_sameCycle hreg (hne hd) (hne hu)).2 he⟩, rfl⟩

/-- **A marked edge goes straight through a point of the surface.** -/
theorem hasValence_markSet_point {p : Point P.count} (hp : C.kind p.1 = .lake)
    (hm : C.mark p.1 = true) {φ : LakeSide P × Bool} (hφ : vertexPlace φ = p.place) :
    HasValence (markSet P hsep) (.point _ φ (sidePoint 0 0)) 2 := by
  refine hasValence_drawn hsep (A := markSides P) (fun u => drawnMate_mem_markSides) φ ?_
  rw [hφ]
  refine card_sides_point hsep hp (f := fun q => .seg q.place) (fun _ => rfl) (fun _ h => h)
    ⟨_, rfl, hm⟩ ⟨_, rfl, ?_⟩ ?_
  · show C.mark (P.matePoint p).1 = true
    rw [fst_matePoint, mark_boundaryMate, hm]
  · rintro _ ⟨x, rfl, -⟩ q h
    exact congrArg CutDart.seg h

/-- **The marked edges are a boundary pattern** when two or three of them meet at each vertex. -/
theorem isBoundaryPattern_markSet_iff (hreg : C.HasRegularVertices) :
    IsBoundaryPattern (markSet P hsep) ↔ ∀ d, C.kind d = .lake → C.mark d = true →
      Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} = 2 ∨
        Nat.card {e // C.mark e = true ∧ C.kind e = .lake ∧ C.vertexSetoid d e} = 3 := by
  have hS := exists_chart_drawn (P := P) hsep
  rw [isBoundaryPattern_iff_hasValence hS]
  constructor
  · intro h d hd hm
    have hx : .point _ (cornerFlag hd) (sidePoint 0 0) ∈ markSet P hsep :=
      ⟨_, ⟨_, rfl, hm⟩, _, by simp [sidePoint], rfl⟩
    have hv := hasValence_markSet_corner (P := P) hsep hreg hd
    exact (h.2 _ hx).imp (hasValence_unique hS hv) (hasValence_unique hS hv)
  · refine fun h => ⟨isCompact_edgeSet _, ?_⟩
    have key : ∀ (u : LakeSide P), u.1 ∈ markSides P →
        HasValence (markSet P hsep) (.point _ (u, false) (sidePoint 0 0)) 2 ∨
          HasValence (markSet P hsep) (.point _ (u, false) (sidePoint 0 0)) 3 := by
      rintro ⟨u, hu⟩ ⟨x, hx', hx⟩
      obtain rfl : u = .seg x := hx'
      obtain ⟨d, rfl⟩ | ⟨p, rfl⟩ := corner_or_point x
      · have hv := hasValence_markSet_corner (P := P) hsep hreg hu
        rcases h d hu hx with e | e <;> rw [e] at hv
        exacts [.inl hv, .inr hv]
      · exact .inl (hasValence_markSet_point hsep hu hx rfl)
    rintro _ ⟨φ, hφ, z, hz, rfl⟩
    by_cases hz' : z.1 1 = 0
    · rw [eq_sidePoint hz, hz']
      obtain ⟨u, hu, e⟩ := exists_tail_at_vertex hsep (A := markSides P)
        (fun u => drawnMate_mem_markSides) hφ
      rw [e]
      exact key u hu
    · exact .inl (hasValence_drawn_edge hsep (A := markSides P) hφ hz hz')

end Links5
