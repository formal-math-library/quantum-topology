/-
Cutting a smooth triangulated surface along an interior edge, and the chain of self-gluings that
builds every smooth triangulated surface from triangles.
-/
import Canon.Lemmas.Surface.Cut.Smooth
import Canon.QuantumTrace.Gluing
import Mathlib.Data.Countable.Small
import Mathlib.Data.Set.Card

/-!
# Cutting a smooth triangulated surface along an interior edge

Let `lam` be a smooth ideal triangulation of an oriented surface `S` over the half-plane, and
let `p` and `p'` be two different sides of faces lying on the same edge `e`, an interior edge.
Giving the side `p` a new label cuts the surface open along `e`.  The cut surface is a smooth
oriented surface over the half-plane in the universe of `S`, triangulated by the faces of `lam`,
and `(S, lam)` is recovered from it by gluing the two boundary edges that lie over `e`.

## Main definitions

* `Surface.IdealTriangulation.cutSide`: the ungluing of `lam` that gives the side `p` the new
  label `none`.
* `Surface.IdealTriangulation.cutSelfGluing`: the self-gluing of the cut triangulation into
  `lam`.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_selfGluing`: a smooth ideal triangulation with two
  different sides on the same edge is a self-gluing, by a smooth orientation preserving map, of
  a smooth ideal triangulation with the same faces in which these two sides lie on two boundary
  edges.
* `Surface.IdealTriangulation.induction_selfGluing`: a property of smooth triangulated surfaces
  holds for all of them if it holds when no two sides are glued, and passes to self-gluings
  along smooth orientation preserving maps.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace Surface

namespace IdealTriangulation

attribute [local instance] Ungluing.chartedSpace

section Cut

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  (lam : IdealTriangulation S F E) [Small.{u} F]

open scoped Classical in
/-- The ungluing of an ideal triangulation that cuts the side `p` of a face loose: this side
gets the new label `none` and every other side keeps its label, now written `some e`.  The
triangles of the cut surface are indexed by the copy of the set of faces in the universe of the
surface. -/
def cutSide (p : F × Fin 3) : Ungluing lam (Shrink.{u} F) (Option E) where
  side f k :=
    if ((equivShrink F).symm f, k) = p then none else some (lam.side ((equivShrink F).symm f) k)
  face := (equivShrink F).symm
  edge a := a.getD (lam.side p.1 p.2)
  side_face f k := by
    split_ifs with hp
    · rw [← hp]
      rfl
    · rfl

/-- The label that the ungluing `Surface.IdealTriangulation.cutSide` gives to the side `p`. -/
theorem cutSide_side_self (p : F × Fin 3) :
    (lam.cutSide p).side (equivShrink F p.1) p.2 = none := by
  simp [cutSide]

/-- The label that the ungluing `Surface.IdealTriangulation.cutSide` gives to a side other than
`p`. -/
theorem cutSide_side_of_ne {p q : F × Fin 3} (hq : q ≠ p) :
    (lam.cutSide p).side (equivShrink F q.1) q.2 = some (lam.side q.1 q.2) := by
  simp [cutSide, hq]

variable {lam}

/-- When the side `p` shares its label with another side, every label of the ungluing
`Surface.IdealTriangulation.cutSide` is carried by a side. -/
theorem cutSide_side_surjective {p p' : F × Fin 3} (hne : p ≠ p')
    (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2) (e : Option E) :
    ∃ f k, (lam.cutSide p).side f k = e := by
  cases e with
  | none => exact ⟨equivShrink F p.1, p.2, lam.cutSide_side_self p⟩
  | some e =>
    obtain ⟨f, k, he⟩ := lam.side_surjective e
    by_cases hfk : (f, k) = p
    · refine ⟨equivShrink F p'.1, p'.2, ?_⟩
      rw [lam.cutSide_side_of_ne (Ne.symm hne), ← hside, ← hfk, he]
    · exact ⟨equivShrink F f, k, by rw [lam.cutSide_side_of_ne (q := (f, k)) hfk, he]⟩

/-- The self-gluing that recovers an ideal triangulation from the triangulation cut open along
the side `p`, when `p` shares its label with another side `p'`: the two boundary edges `none`,
carried by `p`, and `some e`, now carried by `p'` alone, are glued back to the edge `e`. -/
def cutSelfGluing {p p' : F × Fin 3} (hne : p ≠ p')
    (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2) :
    SelfGluing ((lam.cutSide p).triangulation (cutSide_side_surjective hne hside)) lam where
  edge₁ := none
  edge₂ := some (lam.side p.1 p.2)
  faceMap := id
  edgeMap := (lam.cutSide p).edge
  map := (lam.cutSide p).proj
  edge_ne := by simp
  faceMap_bijective := Function.bijective_id
  side_faceMap f k := by
    have := (lam.cutSide p).side_face ((lam.cutSide p).face.symm f) k
    rwa [Equiv.apply_symm_apply] at this
  edgeMap_eq_iff a b := by
    cases a <;> cases b <;> simp [cutSide, eq_comm]
  isBoundaryEdge₁ := by
    refine ⟨p, lam.cutSide_side_self p, fun q hq => ?_⟩
    by_contra hqp
    have := lam.cutSide_side_of_ne hqp
    exact Option.some_ne_none _ (this.symm.trans hq)
  isBoundaryEdge₂ := by
    refine ⟨p', ?_, fun q hq => ?_⟩
    · exact (lam.cutSide_side_of_ne (Ne.symm hne)).trans (congrArg some hside.symm)
    · have hqp : q ≠ p := by
        rintro rfl
        exact Option.some_ne_none _ (hq.symm.trans (lam.cutSide_side_self q))
      have hq' : lam.side q.1 q.2 = lam.side p.1 p.2 :=
        Option.some_injective _ ((lam.cutSide_side_of_ne hqp).symm.trans hq)
      rcases lam.side_le_two q p p' hq' hside with e | e | e
      · exact absurd e hqp
      · exact absurd e hne
      · exact e
  map_faceMap := (lam.cutSide p).proj_triangulation_faceMap _

end Cut

/-- **Cutting along an interior edge.**  Let `lam` be a smooth ideal triangulation of an oriented
surface `S` in which the two different sides `p` and `p'` of faces lie on the same edge.  Then
`(S, lam)` is obtained from a smooth triangulated oriented surface `(S₁, lam₁)` with the same
faces by gluing two boundary edges: there is a self-gluing `G` of `lam₁` into `lam` that does not
move the faces, whose map `S₁ → S` is smooth and preserves the orientations.  The edges of `lam₁`
are labelled by `Option E`: the side `p` lies on the new edge `none`, every other side keeps its
label. -/
theorem IsSmooth.exists_selfGluing {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) {p p' : F × Fin 3}
    (hne : p ≠ p') (hside : lam.side p.1 p.2 = lam.side p'.1 p'.2) :
    ∃ (S₁ : Type u) (_ : TopologicalSpace S₁) (_ : ChartedSpace (EuclideanHalfSpace 2) S₁)
      (_ : IsManifold (𝓡∂ 2) ∞ S₁) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (lam₁ : IdealTriangulation S₁ F (Option E)) (G : SelfGluing lam₁ lam),
      lam₁.IsSmooth (𝓡∂ 2) o₁ ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map ∧ o₁.Preserves o G.map ∧
        G.faceMap = id ∧ G.edge₁ = none ∧ G.edge₂ = some (lam.side p.1 p.2) ∧
        lam₁.side p.1 p.2 = none ∧
        ∀ q : F × Fin 3, q ≠ p → lam₁.side q.1 q.2 = some (lam.side q.1 q.2) := by
  have := lam.finite_faces
  have : Small.{u} F := Countable.toSmall F
  have := (lam.cutSide p).isManifold h
  exact ⟨IdealRealization (lam.cutSide p).side, inferInstance, (lam.cutSide p).chartedSpace,
    (lam.cutSide p).isManifold h, (lam.cutSide p).orientation h,
    (lam.cutSide p).triangulation (cutSide_side_surjective hne hside), cutSelfGluing hne hside,
    (lam.cutSide p).isSmooth_triangulation h _, (lam.cutSide p).contMDiff_proj h,
    (lam.cutSide p).preserves_proj h, rfl, rfl, rfl, lam.cutSide_side_self p,
    fun _ hq => lam.cutSide_side_of_ne hq⟩

/-- **The chain of self-gluings.**  A property of smooth triangulated oriented surfaces holds for
all of them as soon as it holds for those in which no two sides are glued (the disjoint unions
of triangles, the empty one included) and passes from `(S₁, lam₁)` to `(S, lam)` whenever
`(S, lam)` is a self-gluing of `(S₁, lam₁)` by a smooth map that preserves the orientations.  All
the surfaces of the chain lie in the universes of the given one. -/
theorem induction_selfGluing
    {P : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type w)
      [Fintype F] (lam : IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o → Prop}
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type w)
      [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
      Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2) → P S o F E lam h)
    (step : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F : Type v) (E₁ E : Type w) [Fintype F₁]
      [Fintype F] (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E)
      (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o) (G : SelfGluing lam₁ lam),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
      P S₁ o₁ F₁ E₁ lam₁ h₁ → P S o F E lam h)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type w)
    [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    P S o F E lam h := by
  have key : ∀ (n : ℕ) (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w) (lam : IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o),
      Set.ncard {q : (F × Fin 3) × (F × Fin 3) |
        q.1 ≠ q.2 ∧ lam.side q.1.1 q.1.2 = lam.side q.2.1 q.2.2} = n → P S o F E lam h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S _ _ _ o E lam h hn
      by_cases hinj : Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2)
      · exact base S o F E lam h hinj
      · obtain ⟨p, p', hside, hne⟩ :
            ∃ p p' : F × Fin 3, lam.side p.1 p.2 = lam.side p'.1 p'.2 ∧ p ≠ p' := by
          simpa [Function.Injective] using hinj
        obtain ⟨S₁, _, _, _, o₁, lam₁, G, h₁, hG, hG', -, -, -, hp, hq⟩ :=
          h.exists_selfGluing hne hside
        refine step S₁ S o₁ o F F (Option E) E lam₁ lam h₁ h G hG hG'
          (ih _ ?_ S₁ o₁ (Option E) lam₁ h₁ rfl)
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun q hq' => ?_, fun hsub => ?_⟩
        · obtain ⟨hq1, hq2⟩ := hq'
          have h1 : q.1 ≠ p := by
            intro e
            rw [e, hp] at hq2
            by_cases h2 : q.2 = p
            · exact hq1 (e.trans h2.symm)
            · rw [hq q.2 h2] at hq2
              exact Option.some_ne_none _ hq2.symm
          have h2 : q.2 ≠ p := by
            intro e
            rw [e, hp, hq q.1 h1] at hq2
            exact Option.some_ne_none _ hq2
          rw [hq q.1 h1, hq q.2 h2] at hq2
          exact ⟨hq1, Option.some_injective _ hq2⟩
        · have hmem := hsub (show (p, p') ∈ _ from ⟨hne, hside⟩)
          have h3 := hmem.2
          rw [hp, hq p' (Ne.symm hne)] at h3
          exact Option.some_ne_none _ h3.symm
  exact key _ S o E lam h rfl

end IdealTriangulation

end Surface
