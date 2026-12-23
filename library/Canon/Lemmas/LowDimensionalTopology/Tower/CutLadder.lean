/-
Ladders of cuts of polyhedra of space, read in a common target.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron

/-!
# Ladders of cuts

A cut of a polyhedron `X` is a polyhedron `X₁` with a map back onto `X` that only identifies points
of the frontier, namely those with the same image in the target under the new map of the frontier
followed by the gluing of the target.  A ladder is a sequence of cuts that ends in balls.  Two
polyhedra with ladders over the same targets and gluings are homeomorphic, level by level.

## Main definitions

* `LowDimensionalTopology.Tower.IsCutOver`: one cut.
* `LowDimensionalTopology.Tower.IsBallsOver`: the last level.
* `LowDimensionalTopology.Tower.HasCutLadder`: the ladder.

## Main results

* `LowDimensionalTopology.Tower.IsCutOver.exists_homeomorph`: maps of the cut polyhedra descend.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} {L : ℕ} {B : Set V} {p : V → V}
  {X X₁ : Set (EuclideanSpace ℝ (Fin 3))} {g g₁ : EuclideanSpace ℝ (Fin 3) → V}
  {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- `X₁` with the map `q` is a cut of `X`: points of `X₁` are identified exactly when they are on
the frontier and `p ∘ g₁` does not tell them apart, and `g` is `p ∘ g₁` on the frontier of `X`,
whose points are those going to `B`. -/
structure IsCutOver (L : ℕ) (B : Set V) (p : V → V) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → V) (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
    (g₁ : EuclideanSpace ℝ (Fin 3) → V) (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  isPolyhedronWith : IsPolyhedronWith L X₁
  pieces : HasPiecesOn L q X₁
  continuousOn : ContinuousOn q X₁
  mapsTo : MapsTo q X₁ X
  eq_iff : ∀ x ∈ X₁, ∀ y ∈ X₁,
    q x = q y ↔ x = y ∨ (x ∈ frontier X₁ ∧ y ∈ frontier X₁ ∧ p (g₁ x) = p (g₁ y))
  mem_frontier : ∀ x ∈ X₁, q x ∈ frontier X → x ∈ frontier X₁
  mem_iff : ∀ x ∈ frontier X₁, q x ∈ frontier X ↔ p (g₁ x) ∈ B
  map_eq : ∀ x ∈ frontier X₁, q x ∈ frontier X → g (q x) = p (g₁ x)
  exists_section : ∃ e, HasPiecesOn L e X ∧ MapsTo e X X₁ ∧ ∀ x ∈ X, q (e x) = x

/-- `X` is a union of at most `L` simplices, its components are balls, and `g` carries their
spheres one to one onto `B` with at most `L` pieces. -/
structure IsBallsOver [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℕ) (B : Set V)
    (X : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → V) : Prop where
  isPolyhedronWith : IsPolyhedronWith L X
  interior_nonempty : ∀ x ∈ X, (interior (connectedComponentIn X x)).Nonempty
  sphere : ∀ x ∈ X, Nonempty (frontier (connectedComponentIn X x) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  pieces : HasPiecesOn L g (frontier X)
  continuousOn : ContinuousOn g (frontier X)
  bijOn : BijOn g (frontier X) B

/-- `e` cuts over the targets `B i` glued by `p i` lead from `X` to balls, every step with at most
`L` simplices and pieces. -/
def HasCutLadder [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℕ) :
    ℕ → (ℕ → Set V) → (ℕ → V → V) → Set (EuclideanSpace ℝ (Fin 3)) →
      (EuclideanSpace ℝ (Fin 3) → V) → Prop
  | 0, B, _, X, g => IsBallsOver L (B 0) X g
  | e + 1, B, p, X, g => ∃ X₁ g₁ q, IsCutOver L (B 0) (p 0) X g X₁ g₁ q ∧
      HasCutLadder L e (fun i => B (i + 1)) (fun i => p (i + 1)) X₁ g₁

/-- **Maps of cuts descend.**  A map of one cut polyhedron onto another that respects frontiers and
the maps to the target gives one of the polyhedra, with `L * K * L` pieces. -/
theorem IsCutOver.exists_homeomorph {K : ℕ} {X' X₁' : Set (EuclideanSpace ℝ (Fin 3))}
    {g' g₁' : EuclideanSpace ℝ (Fin 3) → V}
    {q' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsCutOver L B p X g X₁ g₁ q) (h' : IsCutOver L B p X' g' X₁' g₁' q')
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG : HasPiecesOn K G X₁)
    (hGc : ContinuousOn G X₁) (hGb : BijOn G X₁ X₁')
    (hGfr : BijOn G (frontier X₁) (frontier X₁')) (hGg : EqOn (g₁' ∘ G) g₁ (frontier X₁))
    (hX : IsClosed X) (hX' : IsClosed X') :
    ∃ f, HasPiecesOn (L * K * L) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      BijOn f (frontier X) (frontier X') ∧ EqOn (g' ∘ f) g (frontier X) := by
  classical
  obtain ⟨e, he, hem, hqe⟩ := h.exists_section
  obtain ⟨e', -, hem', hqe'⟩ := h'.exists_section
  set f := q' ∘ G ∘ e
  -- identified points stay identified
  have hiff : ∀ z ∈ X₁, ∀ w ∈ X₁, q z = q w ↔ q' (G z) = q' (G w) := fun z hz w hw => by
    rw [h.eq_iff z hz w hw, h'.eq_iff _ (hGb.mapsTo hz) _ (hGb.mapsTo hw)]
    constructor
    · rintro (rfl | ⟨hz', hw', he⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hGfr.mapsTo hz', hGfr.mapsTo hw', by
          rw [show g₁' (G z) = g₁ z from hGg hz', show g₁' (G w) = g₁ w from hGg hw', he]⟩
    · rintro (he | ⟨hz', hw', he⟩)
      · exact Or.inl (hGb.injOn hz hw he)
      · obtain ⟨a, ha, hae⟩ := hGfr.surjOn hz'
        obtain ⟨b, hb, hbe⟩ := hGfr.surjOn hw'
        obtain rfl := hGb.injOn (h.isPolyhedronWith.isClosed.frontier_subset ha) hz hae
        obtain rfl := hGb.injOn (h.isPolyhedronWith.isClosed.frontier_subset hb) hw hbe
        exact Or.inr ⟨ha, hb, by
          rwa [show g₁' (G a) = g₁ a from hGg ha, show g₁' (G b) = g₁ b from hGg hb] at he⟩
  have hfq : ∀ z ∈ X₁, f (q z) = q' (G z) := fun z hz =>
    (hiff _ (hem (h.mapsTo hz)) z hz).1 (hqe _ (h.mapsTo hz))
  have hback : ∀ y ∈ X', ∃ z ∈ X₁, q' (G z) = y := fun y hy => by
    obtain ⟨z, hz, hze⟩ := hGb.surjOn (hem' hy)
    exact ⟨z, hz, by rw [hze, hqe' y hy]⟩
  -- the points over the frontier
  have hfront : ∀ z ∈ frontier X₁, q z ∈ frontier X ↔ q' (G z) ∈ frontier X' := fun z hz => by
    rw [h.mem_iff z hz, h'.mem_iff _ (hGfr.mapsTo hz), show g₁' (G z) = g₁ z from hGg hz]
  have hbij : BijOn f X X' := by
    refine ⟨fun x hx => h'.mapsTo (hGb.mapsTo (hem hx)), fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · have := (hiff _ (hem hx) _ (hem hy)).2 hxy
      rwa [hqe x hx, hqe y hy] at this
    · obtain ⟨z, hz, rfl⟩ := hback y hy
      exact ⟨q z, h.mapsTo hz, hfq z hz⟩
  refine ⟨f, (h'.pieces.comp (hG.comp he hem) (hGb.mapsTo.comp hem)).mono
    (mul_assoc L K L).ge, ?_, hbij, ⟨fun x hx => ?_, hbij.injOn.mono hX.frontier_subset,
      fun y hy => ?_⟩, fun x hx => ?_⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    have hpre : IsClosed (X₁ ∩ (fun z => q' (G z)) ⁻¹' C) :=
      (h'.continuousOn.comp hGc hGb.mapsTo).preimage_isClosed_of_isClosed
        h.isPolyhedronWith.isClosed hC
    refine ⟨q '' (X₁ ∩ (fun z => q' (G z)) ⁻¹' C), ((h.isPolyhedronWith.isCompact.of_isClosed_subset
      hpre inter_subset_left).image_of_continuousOn
        (h.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxC, hx⟩
      exact ⟨⟨e x, ⟨hem hx, hxC⟩, hqe x hx⟩, hx⟩
    · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hx⟩
      exact ⟨by rw [mem_preimage, hfq z hz]; exact hzC, hx⟩
  · have hx' := hX.frontier_subset hx
    exact (hfront _ (h.mem_frontier _ (hem hx') (by rwa [hqe x hx']))).1 (by rwa [hqe x hx'])
  · obtain ⟨z, hz, hze⟩ := hback y (hX'.frontier_subset hy)
    obtain ⟨a, ha, hae⟩ := hGfr.surjOn
      (h'.mem_frontier _ (hGb.mapsTo hz) (by rwa [hze]))
    obtain rfl := hGb.injOn (h.isPolyhedronWith.isClosed.frontier_subset ha) hz hae
    exact ⟨q a, (hfront a ha).2 (by rwa [hze]), (hfq a hz).trans hze⟩
  · have hx' := hX.frontier_subset hx
    have hex : e x ∈ frontier X₁ := h.mem_frontier _ (hem hx') (by rwa [hqe x hx'])
    have hfx : q' (G (e x)) ∈ frontier X' := (hfront _ hex).1 (by rwa [hqe x hx'])
    show g' (q' (G (e x))) = g x
    rw [h'.map_eq _ (hGfr.mapsTo hex) hfx, show g₁' (G (e x)) = g₁ (e x) from hGg hex,
      ← h.map_eq _ hex (by rwa [hqe x hx']), hqe x hx']

end LowDimensionalTopology.Tower
