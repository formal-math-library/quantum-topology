/-
The surface of the flags carried onto the discs over the two trees.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Patchwork
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlagLifts

/-!
# The patched surface

The refined flags are the glued triangles of the two trees, so the surface of the flags is carried
onto the few triangles of the discs over them.  A point of a side goes to its place on the
stretch.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.exists_baseChart`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

/-- Every flag is cut into three triangles. -/
theorem ncard_refinedFaces_le [Fintype Φ] [DecidableEq B.Point] [DecidableEq B.Spot]
    (T F : Set (B.Cell 1)) : (B.refinedFaces T F).ncard ≤ 3 * Fintype.card Φ := by
  classical
  refine le_trans (Set.ncard_le_ncard (t := range fun p : Φ × Fin 3 =>
    (![{B.outerSpot T p.1, B.pairSpot T p.1, (B.cornerMid p.1).1},
      {B.pairSpot T p.1, (B.cornerMid p.1).1, B.oppSpot T p.1},
      {B.pairSpot T p.1, (B.edgePoint none p.1).1, B.oppSpot T p.1}] :
      Fin 3 → Finset B.Spot) p.2) ?_ (Set.finite_range _)) ?_
  · intro s hs
    obtain ⟨φ, hs⟩ := mem_iUnion.1 hs
    rw [image_flagTriangles] at hs
    rcases hs with rfl | rfl | rfl
    exacts [⟨(φ, 0), rfl⟩, ⟨(φ, 1), rfl⟩, ⟨(φ, 2), rfl⟩]
  · rw [← image_univ]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    simp [Set.ncard_univ, mul_comm]

namespace SplitForests

variable (S : B.SplitForests) [Fintype Φ] [Fintype B.CellPoint] [DecidableEq B.CellPoint]
  [Fintype B.Spot] [DecidableEq B.Spot] [Fintype B.Point] [DecidableEq B.Point]
  [Fintype (Bool × B.Component)] [DecidableEq (Bool × B.Component)]

/-- **The patched surface.** -/
theorem exists_baseChart {l : Bool × B.Component → List B.Point} {P : Set B.Spot}
    (h : IsPatchwork Prod.fst S.treeTriangles l P) :
    ∃ (pos : B.Spot → B.Spot → ℝ) (place : Bool × B.Component → B.Point → B.Point → ℝ)
      (f : Bool × B.Component → (B.Point → ℝ) → Option B.Point ⊕ B.Point → ℝ)
      (m : (B.CellPoint → ℝ) → ((Bool × B.Component) × Option B.Point) ⊕ B.Spot → ℝ)
      (mi : (((Bool × B.Component) × Option B.Point) ⊕ B.Spot → ℝ) → B.CellPoint → ℝ)
      (Lt : Bool × B.Component → ℕ) (K : ℕ),
      IsPlacing Prod.fst l P pos place ∧
      (∀ t, Lt t ≤ ((S.treeTriangles t).ncard + 1) * ((l t).length + 1) *
        (3 * (corners Prod.fst l P t).length + 1)) ∧
      K ≤ (3 * Fintype.card Φ + 1) * ((∑ t, ((S.treeTriangles t).ncard +
        (ringTriangles (corners Prod.fst l P t)).card)) * ∑ t, Lt t) ∧
      BijOn m (trianglesSpace (range B.flagCells)) (trianglesSpace ↑(patchTriangles Prod.fst l P)) ∧
      InvOn mi m (trianglesSpace (range B.flagCells))
        (trianglesSpace ↑(patchTriangles Prod.fst l P)) ∧
      ContinuousOn m (trianglesSpace (range B.flagCells)) ∧
      ContinuousOn mi (trianglesSpace ↑(patchTriangles Prod.fst l P)) ∧
      HasPiecesOn K m (trianglesSpace (range B.flagCells)) ∧
      HasPiecesOn K mi (trianglesSpace ↑(patchTriangles Prod.fst l P)) ∧
      (∀ t, BijOn (f t) (trianglesSpace (S.treeTriangles t))
        (trianglesSpace ↑(ringTriangles (corners Prod.fst l P t)))) ∧
      (∀ t, ContinuousOn (f t) (trianglesSpace (S.treeTriangles t))) ∧
      (∀ t, EqOn (f t)
        (fun x => Sum.elim (0 : Option B.Point → ℝ) (Fintype.linearCombination ℝ (place t) x))
        (trianglesSpace (closedEdges (l t)))) ∧
      (∀ t, ∀ x ∈ trianglesSpace (S.treeTriangles t),
        m (B.spotMap (pushWeights Prod.fst x)) = pushWeights (ringEmb Prod.fst t) (f t x)) ∧
      ∀ s ∈ geoSides Prod.fst l, ∀ z ∈ weightsOn s,
        m (B.spotMap z) = Sum.elim (0 : (Bool × B.Component) × Option B.Point → ℝ)
          (Fintype.linearCombination ℝ pos z) := by
  classical
  obtain ⟨pos, place, hp⟩ := h.glued.exists_isPlacing
  obtain ⟨f, g, Lt, hd⟩ := h.exists_discMaps hp
  obtain ⟨F, Fi, C, hC, hbij, hinv, hFc, hFic, hFp, hFip, hF⟩ :=
    h.exists_patchMap hp (fun t => (hd t).2.1) (fun t => (hd t).2.2.1) (fun t => (hd t).2.2.2.1)
      (fun t => (hd t).2.2.2.2.1) (fun t => (hd t).2.2.2.2.2.1) (fun t => (hd t).2.2.2.2.2.2.1)
      (fun t => (hd t).2.2.2.2.2.2.2)
  rw [S.patchFaces_treeTriangles] at hbij hinv hFc hFp
  have hs := bijOn_spotMap B S.T S.F
  let si := Function.invFunOn B.spotMap (trianglesSpace (B.refinedFaces S.T S.F))
  have hsi : InvOn si B.spotMap (trianglesSpace (B.refinedFaces S.T S.F))
      (trianglesSpace (range B.flagCells)) := hs.invOn_invFunOn
  have hsc : ContinuousOn si (trianglesSpace (range B.flagCells)) := by
    rw [← hs.image_eq]
    exact continuousOn_leftInverse B.spotMap.continuous_of_finiteDimensional hsi.1
  have hsp : HasPiecesOn (3 * Fintype.card Φ + 1) si (trianglesSpace (range B.flagCells)) := by
    rw [← hs.image_eq]
    exact (hasPiecesOn_leftInverse B.spotMap.toAffineMap hsi.1).mono
      (le_add_right (ncard_refinedFaces_le S.T S.F))
  have hsib := hs.symm hsi.symm
  refine ⟨pos, place, f, F ∘ si, B.spotMap ∘ Fi, Lt, (3 * Fintype.card Φ + 1) * C, hp,
    fun t => (hd t).1, Nat.mul_le_mul_left _ hC, hbij.comp hsib, ⟨fun x hx => ?_, fun y hy => ?_⟩,
    hFc.comp hsc hsib.mapsTo, B.spotMap.continuous_of_finiteDimensional.comp_continuousOn hFic,
    ((hFp.comp hsp hsib.mapsTo).mono (le_of_eq (by ring))),
    ((hasPiecesOn_affine B.spotMap.toAffineMap univ).comp hFip (mapsTo_univ _ _)).mono
      (by rw [one_mul]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    fun t => (hd t).2.1, fun t => (hd t).2.2.2.1, fun t => (hd t).2.2.2.2.2.2.2, fun t x hx => ?_,
    fun s hs' z hz => ?_⟩
  · simp only [Function.comp_apply]
    rw [hinv.1 (hsib.mapsTo hx), hsi.2 hx]
  · simp only [Function.comp_apply]
    rw [hsi.1 ((hbij.symm hinv.symm).mapsTo hy), hinv.2 hy]
  · have hmem : pushWeights Prod.fst x ∈ trianglesSpace (B.refinedFaces S.T S.F) := by
      rw [← S.patchFaces_treeTriangles]
      obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨_, ⟨t, σ, hσ, rfl⟩, pushWeights_mem _ hxσ⟩
    rw [Function.comp_apply, hsi.1 hmem, hF t x hx]
  · obtain ⟨t, a, b, hab, rfl⟩ := hs'
    have hinj : InjOn Prod.fst (({a, b} : Finset B.Point) : Set B.Point) := by
      have := h.glued.ne t a b hab
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [rfl, absurd huv this, absurd huv.symm this, rfl]
    rw [show ({a.1, b.1} : Finset B.Spot) = ({a, b} : Finset B.Point).image Prod.fst by simp] at hz
    have hx := liftWeights_mem hinj hz
    have hpx := push_liftWeights hinj hz.2.2
    set x := liftWeights Prod.fst ({a, b} : Finset B.Point) z
    obtain ⟨e, he, hee⟩ := hab
    have hxl : x ∈ trianglesSpace (closedEdges (l t)) := by
      refine mem_trianglesSpace_closedEdges.2 ⟨e, he, ?_⟩
      rcases Sym2.eq_iff.1 hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx
      · rwa [Finset.pair_comm]
    have hxK : x ∈ trianglesSpace (S.treeTriangles t) := by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxl
      obtain ⟨σ, hσ, hcσ⟩ := h.edge t c hc
      exact IsPolygonChart.weightsOn_subset hcσ hσ hxc
    rw [← hpx, Function.comp_apply, hsi.1 (by
      rw [← S.patchFaces_treeTriangles]
      obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hxK
      exact mem_iUnion₂.2 ⟨_, ⟨t, σ, hσ, rfl⟩, pushWeights_mem _ hxσ⟩), hF t x hxK,
      (hd t).2.2.2.2.2.2.2 hxl, push_ringEmb_elim, push_placeMap h.glued hp hxl]

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
