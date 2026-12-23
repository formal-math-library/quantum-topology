/-
The disc of a surface cut along a spine, as slides take it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendTwo
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PairEdges
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.SpineDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarSlide

/-!
# Slides take the disc of a spine

A surface cut along a full spine of its sphere is the image of a disc.  If the spine consists of
steps of paths and of edges on the circles, which are the rim of a planar model, this disc has
what a slide of one of the paths asks for.

## Main results

* `IsCutRim.slide_data`: the data of a slide.
* `eq_range_bendIn`: the ends of a bordism are the end of the bent one.
-/

open Set Function Manifold TuraevViro BordismB AbstractSimplicialComplex
open PreAbstractSimplicialComplex ShortProofs.TuraevViro
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {Rm : Type} [Finite Rm]
  {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {ν : Equiv.Perm Rm}

open Classical in
/-- **The data of a slide.**  With the disc cut open, every step of a path is a side of the rim,
a side is a step or lies on the rim of the model, the rim holds the circles and its sides are
the spine. -/
theorem IsCutRim.slide_data [Nonempty ι]
    (h : IsCutRim T.closure.toMap (range Sum.inl) Γ j ν)
    (hf : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ) (b₀ : Rm) {k' : ℕ}
    {κ : S.carrier → ℂ} {cen rad : Fin k' → ℝ}
    (hκ : rimPoints κ cen rad = range fun y => S.outCollar (⟨0, le_rfl⟩, y)) {N' : ℕ}
    {m : Fin N' → ℕ} {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
    (hve : ∀ l (a : Fin (m l)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ Γ ∧ d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      (∃ l, ∃ a : Fin (m l),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2}) :
    let π := h.cutBelow
    let w := h.cutRimList b₀
    Disc w h.cutTriangles ∧ IsImmersed π w h.cutTriangles ∧
      (∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ h.cutTriangles, s ⊆ t.image π) ∧
      (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
      (∃ s ∈ sides w, ∀ s' ∈ sides w,
        ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} →
          s' = s) ∧
      (∀ x ∈ rimPoints κ cen rad, ∃ s ∈ sides w, x ∈ T.triangulation.simplex {π s.1, π s.2}) ∧
      (∀ l (a : Fin (m l)), ∃ s ∈ sides w,
        ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∧
      (∀ s ∈ sides w, (∃ l, ∃ a : Fin (m l),
          ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
        T.triangulation.simplex {π s.1, π s.2} ⊆ rimPoints κ cen rad) ∧
      rimImage π w = {x | OnSpine T.closure.toMap Γ x} ∧
      pairEdges T.triangulation.complex.toPreAbstractSimplicialComplex (sides (w.map π)) = Γ := by
  intro π w
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hdisc : T.closure.toMap.face (T.closure.discBase i) ∉ range (Sum.inl (β := ι)) := by
    rintro ⟨t, ht⟩
    exact Sum.inl_ne_inr (ht.trans (T.closure.face_discBase i))
  refine ⟨h.disc_cut hf hs b₀, h.isImmersed_cut hf hs b₀,
    fun s => h.mem_faces_iff_cutTriangles,
    fun a b c hab hbc => h.cutBelow_ne_of_sides hf hs b₀ hab hbc,
    h.exists_side_once hf hs b₀ hdisc, fun x hx => ?_, fun l a => ?_, fun s hs' => ?_,
    h.rimImage_cut hf hs b₀, ?_⟩
  · rw [hκ] at hx
    obtain ⟨y, rfl⟩ := hx
    exact h.exists_side_outCollar hf hs b₀ y
  · obtain ⟨d, hd, e⟩ := hve l a
    obtain ⟨q, hq, hqe⟩ := h.exists_side_of_dart hf hs b₀ hd
    refine ⟨q, hq, hqe.trans ?_⟩
    show ({d.1.1, d.1.2} : Finset _) = _
    rw [e]
  · obtain ⟨c, rfl⟩ := (h.mem_sides_cutRimList hs).1 hs'
    have e : ({π (h.cutMap.vert (.inr (ν c))), π (h.cutMap.vert (.inr c))} : Finset _) =
        {(j c).1.1, (j c).1.2} := by
      show ({h.cutBelow _, h.cutBelow _} : Finset _) = _
      rw [(h.cutBelow_rim_ends c).1, (h.cutBelow_rim_ends c).2]
      rfl
    simp only [e]
    refine (hcov (j c) (h.edge_rim c)).imp_right fun hc => ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := exists_isCirclePoint_of_onCircles hc ⟨x.1, hx.1⟩ fun z hz => hx.2 z hz
    rw [hκ]
    exact ⟨y, he.symm⟩
  · ext e
    obtain ⟨d, rfl⟩ := Dart.edge_surjective e
    rw [edge_mem_pairEdges]
    have hside : ∀ q, q ∈ sides w →
        ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.1 = (π q.1, π q.2) → d.edge ∈ Γ := fun q hq d e => by
      obtain ⟨c, rfl⟩ := (h.mem_sides_cutRimList hs).1 hq
      obtain rfl : d = j c := Subtype.ext (e.trans (Prod.ext (h.cutBelow_rim_ends c).1
        (h.cutBelow_rim_ends c).2))
      exact h.edge_rim c
    constructor
    · rintro (hd | hd) <;> rw [sides_map, List.mem_map] at hd <;> obtain ⟨q, hq, e⟩ := hd
      · exact hside q hq d e.symm
      · rw [(Dart.edge_eq_iff d d.swap).2 (Or.inr rfl)]
        exact hside q hq d.swap e.symm
    · intro hd
      obtain ⟨q, hq, e⟩ := h.exists_side_of_dart hf hs b₀ hd
      have e' : ({π q.1, π q.2} : Set (Fin T.triangulation.numVertices)) = {d.1.1, d.1.2} := by
        have e₂ := Finset.coe_inj.2 e
        simp only [Finset.coe_insert, Finset.coe_singleton] at e₂
        exact e₂
      rw [sides_map, List.mem_map, List.mem_map]
      rcases Set.pair_eq_pair_iff.1 e' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [Or.inl ⟨q, hq, Prod.ext h₁ h₂⟩, Or.inr ⟨q, hq, Prod.ext h₁ h₂⟩]

/-- The points of the two ends are those of the end of the bent bordism. -/
theorem eq_range_bendIn {M₁ M₂ : ClosedOrientedManifold 1} {B : BordismB M₁ M₂} {R : Set B.carrier}
    (h : ∀ x, x ∈ R ↔ (∃ y, x = B.inCollar (halfLineMk 0, y)) ∨
      ∃ w, x = B.outCollar (halfLineMk 0, w)) :
    R = range fun y => B.bendIn.outCollar (⟨0, le_rfl⟩, y) := by
  have h0 : halfLineMk 0 = (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) :=
    Subtype.ext (by ext l; simp [halfLineMk])
  ext x
  rw [h, h0]
  constructor
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    exacts [⟨Sum.inr y, rfl⟩, ⟨Sum.inl y, rfl⟩]
  · rintro ⟨y | y, rfl⟩
    exacts [Or.inr ⟨y, rfl⟩, Or.inl ⟨y, rfl⟩]

end ShortProofs.TuraevViroExtended
