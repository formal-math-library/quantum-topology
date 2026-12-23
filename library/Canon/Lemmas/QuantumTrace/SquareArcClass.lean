/-
Vertical arcs between two sides of a smooth ideal square have one isotopy class.
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.FlatComparison.SplitSquare
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.TopManifold.Boundary

/-!
# Arcs of a smooth ideal square

Let `lam` be a smooth ideal triangulation of a surface with exactly two faces `f₁ ≠ f₂`, glued
along the side `k₁` of `f₁` and the side `k₂` of `f₂` only, so that the surface is an ideal
square with one of its diagonals.  A vertical arc
(`Skein.StatedSurfaceTangle.IsVerticalArc`) which runs from the side `k₁ + 1` of `f₁` to one of
the three other sides of the square is determined, up to isotopy of stated tangles, by that side
and the two states.

The proof reads the square as a smooth ideal triangle without the midpoint of a side
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_splitDomain`), in the plane coordinates
of the triangle: the square becomes the plane triangle minus its vertices and minus the midpoint
of its side `0`, the side `k₁ + 1` of `f₁` becomes the side `2` of the triangle, and the three
other sides of the square become the two halves of the side `0` and the side `1`.  Vertical arcs
between convex pieces of two different sides of the plane triangle are isotopic
(`Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc`).

## Main definitions and statements

* `Surface.squarePlaneDomain`: the plane triangle without its vertices and the midpoint of its
  side `0`.
* `Surface.IdealTriangulation.IsSmooth.exists_isPlaneCoordinates_of_isSquareTable`: the global
  plane coordinates of a smooth ideal square, with the positions of its diagonal and its sides.
* `Skein.StatedTangle.class_eq_of_squareArc`: two vertical arcs from the side `k₁ + 1` of `f₁`
  to the same other side of the square, with the same states, are isotopic.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- The plane triangle without its vertices and without the midpoint of its side `0`: the points
of the plane whose barycentric coordinates are those of a point of the ideal triangle other than
that midpoint. -/
def squarePlaneDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | planeToTriangle p ∈ idealTriangle ∧ planeToTriangle p ≠ splitPoint}

/-- The open plane triangle lies in the plane triangle without the midpoint of its side `0`. -/
theorem openPlaneTriangle_subset_squarePlaneDomain : openPlaneTriangle ⊆ squarePlaneDomain :=
  fun p hp => ⟨openPlaneTriangle_subset hp, fun h => (hp 2).ne' (by rw [h]; rfl)⟩

/-- **The diagonal, in barycentric coordinates.**  The common side of the two halves of the triangle
is the line of the points whose coordinates `0` and `1` are equal. -/
theorem mem_edgeSet_splitTriangulation_diagonal_iff {D F E : Type*} [TopologicalSpace D]
    {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3} (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (u : splitDomain e) :
    u ∈ (splitTriangulation e h).edgeSet (side f₁ k₁) ↔
      (e.symm (u : D) : Fin 3 → ℝ) 0 = (e.symm (u : D) : Fin 3 → ℝ) 1 := by
  constructor
  · rintro ⟨f, k, x, hfk, hx, rfl⟩
    rw [symm_splitTriangulation_faceMap]
    obtain ⟨rfl, rfl⟩ | ⟨hf, rfl⟩ : (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
      rcases h.eq_of_side_eq (f, k) (f₁, k₁) hfk with e' | ⟨-, e'⟩ | ⟨e', -⟩
      · exact Or.inl (Prod.mk.inj e')
      · exact absurd (congrArg Prod.fst e') h.ne
      · exact Or.inr (Prod.mk.inj e')
    · rw [splitMap_self]
      show (x : Fin 3 → ℝ) (k + 2) + (x : Fin 3 → ℝ) k / 2 = (x : Fin 3 → ℝ) k / 2
      rw [hx, zero_add]
    · rw [splitMap_of_ne (hf ▸ h.ne.symm)]
      show (x : Fin 3 → ℝ) (k + 1) / 2 = (x : Fin 3 → ℝ) (k + 1) / 2 + (x : Fin 3 → ℝ) (k + 2)
      rw [hx, add_zero]
  · intro hu
    set w := (e.symm (u : D) : Fin 3 → ℝ) with hw
    have hwm : w ∈ idealTriangle := (e.symm (u : D)).2
    have hs := idealTriangle_sum_three hwm
    have h1 := idealTriangle_nonneg hwm 1
    have h2 : w 2 ≠ 0 := fun h2 => (mem_splitDomain_iff e _).1 u.2 (by
      funext j
      fin_cases j
      · show w 0 = 1 / 2
        linarith
      · show w 1 = 1 / 2
        linarith
      · exact h2)
    have hx : cyclicPoint k₁ (2 * w 1) (w 2) 0 ∈ idealTriangle :=
      cyclicPoint_mem_idealTriangle k₁ (by linarith) (idealTriangle_nonneg hwm 2) le_rfl
        (by linarith) (fun e' => h2 (by linarith)) (hwm.2 2) zero_ne_one
    refine ⟨f₁, k₁, ⟨_, hx⟩, rfl, cyclicPoint_add_two _ _ _ _,
      splitTriangulation_faceMap_eq e h f₁ _ ?_⟩
    rw [splitMap_self, ← hw]
    funext j
    fin_cases j
    · show w 0 = cyclicPoint k₁ (2 * w 1) (w 2) 0 (k₁ + 2) + cyclicPoint k₁ (2 * w 1) (w 2) 0 k₁ / 2
      rw [cyclicPoint_add_two, cyclicPoint_self]
      linarith
    · show w 1 = cyclicPoint k₁ (2 * w 1) (w 2) 0 k₁ / 2
      rw [cyclicPoint_self]
      ring
    · show w 2 = cyclicPoint k₁ (2 * w 1) (w 2) 0 (k₁ + 1)
      rw [cyclicPoint_add_one]

namespace IsSquareTable

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- In an ideal square the edge of a side off the diagonal is a boundary edge. -/
theorem isBoundaryEdge (h : IsSquareTable lam.side f₁ k₁ f₂ k₂) {g : F} {l : Fin 3}
    (h₁ : (g, l) ≠ (f₁, k₁)) (h₂ : (g, l) ≠ (f₂, k₂)) : lam.IsBoundaryEdge (lam.side g l) :=
  ⟨(g, l), rfl, fun _ hp =>
    Prod.ext (h.eq_of_side_eq_of_ne hp h₁ h₂).1 (h.eq_of_side_eq_of_ne hp h₁ h₂).2⟩

end IsSquareTable

namespace IdealTriangulation

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] {o : Manifold.Orientation (𝓡∂ 2) Q} {F E : Type*}
  {lam : IdealTriangulation Q F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The plane coordinates of a smooth ideal square.**  Let `lam` be a smooth ideal
triangulation with exactly two faces, glued along the side `k₁` of `f₁` and the side `k₂` of
`f₂` only.  Then the surface has global plane coordinates whose domain is the plane triangle
without its vertices and the midpoint of its side `0`, and whose interior region is the open
plane triangle.  In these coordinates the diagonal is the line from this midpoint to the opposite
vertex, the side `k₁ + 1` of `f₁` is the side `2` of the triangle, the side `k₁ + 2` of `f₁` the
first half of the side `0`, the side `k₂ + 1` of `f₂` the second half of the side `0`, and the
side `k₂ + 2` of `f₂` the side `1`. -/
theorem IsSmooth.exists_isPlaneCoordinates_of_isSquareTable (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsq : IsSquareTable lam.side f₁ k₁ f₂ k₂) :
    ∃ (par : EuclideanSpace ℝ (Fin 2) → Q) (pl : Q → EuclideanSpace ℝ (Fin 2)),
      Skein.IsPlaneCoordinates openPlaneTriangle squarePlaneDomain par pl ∧
      (∀ s, s ∈ lam.edgeSet (lam.side f₁ k₁) ↔
        planeToTriangle (pl s) 0 = planeToTriangle (pl s) 1) ∧
      (∀ s, s ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)) ↔ planeToTriangle (pl s) 1 = 0) ∧
      (∀ s, s ∈ lam.edgeSet (lam.side f₁ (k₁ + 2)) ↔
        planeToTriangle (pl s) 2 = 0 ∧ planeToTriangle (pl s) 1 < planeToTriangle (pl s) 0) ∧
      (∀ s, s ∈ lam.edgeSet (lam.side f₂ (k₂ + 1)) ↔
        planeToTriangle (pl s) 2 = 0 ∧ planeToTriangle (pl s) 0 < planeToTriangle (pl s) 1) ∧
      ∀ s, s ∈ lam.edgeSet (lam.side f₂ (k₂ + 2)) ↔ planeToTriangle (pl s) 0 = 0 := by
  let τ := Surface.ModelTriangle.triangulation.{0}
  let e : idealTriangle ≃ₜ Surface.ModelTriangle.{0} :=
    (IdealTriangulation.isHomeomorph_faceMap_unit τ).homeomorph (τ.faceMap ())
  have hτ : τ.IsSmooth (𝓡∂ 2) Surface.ModelTriangle.orientation :=
    Surface.ModelTriangle.isSmooth_triangulation.{0}
  obtain ⟨Φ, -, hside⟩ := h.exists_diffeomorph_splitDomain hsq e (hdim := hτ.1) (hτ.2 ())
  obtain ⟨parM, plM, hcM, hplx, -⟩ :=
    hτ.exists_isPlaneChart () (IdealTriangulation.side_unit_injective τ)
  -- the barycentric coordinates of a point of the triangle, read in the plane
  have hbary : ∀ d : Surface.ModelTriangle.{0},
      planeToTriangle (plM d) = (e.symm d : Fin 3 → ℝ) := by
    intro d
    obtain ⟨x, rfl⟩ := e.surjective d
    rw [e.symm_apply_apply]
    show planeToTriangle (plM (τ.faceMap () x)) = x
    rw [hplx, planeToTriangle_triangleToPlane x.2]
  have hmemD : ∀ p ∈ squarePlaneDomain, parM p ∈ splitDomain e := by
    intro p hp
    rw [mem_splitDomain_iff, ← hbary, hcM.pl_par p hp.1]
    exact hp.2
  -- the edges of the square, read in the triangle
  have hedge : ∀ (a : E) (s : Q), s ∈ lam.edgeSet a ↔
      Φ s ∈ (splitTriangulation e hsq).edgeSet a := by
    refine fun a s => ⟨?_, ?_⟩
    · rintro ⟨f, k, x, hfa, hx, rfl⟩
      exact ⟨f, k, x, hfa, hx, (hside f (k + 2) x hx).symm⟩
    · rintro ⟨f, k, x, hfa, hx, hs⟩
      exact ⟨f, k, x, hfa, hx, Φ.injective ((hside f (k + 2) x hx).trans hs)⟩
  classical
  let G : EuclideanSpace ℝ (Fin 2) → splitDomain e := fun p =>
    if hp : parM p ∈ splitDomain e then ⟨parM p, hp⟩
    else Φ (lam.faceMap f₁ IdealRealization.centre)
  have hG : ∀ p ∈ squarePlaneDomain, ((G p : splitDomain e) : Surface.ModelTriangle.{0}) =
      parM p := fun p hp => by
    simp only [G, dif_pos (hmemD p hp)]
  have hGsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G squarePlaneDomain := by
    intro p hp
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact ((hcM.contMDiffOn_par.mono fun q hq => hq.1) p hp).congr (fun q hq => hG q hq)
      (hG p hp)
  have hpl : ∀ y : Q, planeToTriangle (plM ((Φ y : splitDomain e) : Surface.ModelTriangle.{0})) =
      (e.symm ((Φ y : splitDomain e) : Surface.ModelTriangle.{0}) : Fin 3 → ℝ) := fun y =>
    hbary _
  refine ⟨fun p => Φ.symm (G p),
    fun y => plM ((Φ y : splitDomain e) : Surface.ModelTriangle.{0}),
    ⟨isOpen_openPlaneTriangle, openPlaneTriangle_subset_squarePlaneDomain,
      Φ.symm.contMDiff.comp_contMDiffOn hGsm,
      hcM.contMDiff_pl.comp (contMDiff_subtype_val.comp Φ.contMDiff), fun p hp => ?_,
      fun y => ?_, fun y => ?_, fun y => ?_⟩, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_⟩
  · show plM ((Φ (Φ.symm (G p)) : splitDomain e) : Surface.ModelTriangle.{0}) = p
    rw [Φ.apply_symm_apply, hG p hp, hcM.pl_par p hp.1]
  · show Φ.symm (G (plM ((Φ y : splitDomain e) : Surface.ModelTriangle.{0}))) = y
    have hy : parM (plM ((Φ y : splitDomain e) : Surface.ModelTriangle.{0})) ∈ splitDomain e := by
      rw [hcM.par_pl]
      exact (Φ y).2
    have e1 : G (plM ((Φ y : splitDomain e) : Surface.ModelTriangle.{0})) = Φ y := by
      apply Subtype.ext
      simp only [G, dif_pos hy]
      exact hcM.par_pl _
    rw [e1, Φ.symm_apply_apply]
  · refine ⟨hcM.pl_mem _, ?_⟩
    rw [hpl y]
    exact (mem_splitDomain_iff e _).1 (Φ y).2
  · rw [← TopManifold.boundary_eq_modelBoundary,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2)
        ((splitDomain e).2.isOpenEmbedding_subtypeVal.comp Φ.toHomeomorph.isOpenEmbedding) y,
      TopManifold.boundary_eq_modelBoundary]
    exact hcM.mem_boundary_iff _
  · rw [hpl s, hedge]
    exact mem_edgeSet_splitTriangulation_diagonal_iff e hsq _
  · rw [hpl s, hedge]
    exact mem_edgeSet_splitTriangulation_left_add_one_iff e hsq _
  · rw [hpl s, hedge]
    exact mem_edgeSet_splitTriangulation_left_add_two_iff e hsq _
  · rw [hpl s, hedge]
    exact mem_edgeSet_splitTriangulation_right_add_one_iff e hsq _
  · rw [hpl s, hedge]
    exact mem_edgeSet_splitTriangulation_right_add_two_iff e hsq _

omit [IsManifold (𝓡∂ 2) ∞ Q] in
/-- Points of two different boundary edges lie in different components of the boundary. -/
theorem connectedComponentIn_boundary_ne_of_ne {e e' : E} (he : lam.IsBoundaryEdge e)
    (he' : lam.IsBoundaryEdge e') (hne : e ≠ e') {s s' : Q} (hs : s ∈ lam.edgeSet e)
    (hs' : s' ∈ lam.edgeSet e') :
    connectedComponentIn ((𝓡∂ 2).boundary Q) s ≠ connectedComponentIn ((𝓡∂ 2).boundary Q) s' := by
  rw [connectedComponentIn_boundary_eq he hs, connectedComponentIn_boundary_eq he' hs']
  intro h
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hs (h ▸ hs)

end IdealTriangulation

end Surface

namespace Skein

open Surface Surface.IdealTriangulation

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] {o : Manifold.Orientation (𝓡∂ 2) Q} {F E : Type*}
  {lam : IdealTriangulation Q F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **Arcs of a square are unique up to isotopy.**  Let `lam` be a smooth ideal triangulation
with exactly two faces, glued along the side `k₁` of `f₁` and the side `k₂` of `f₂` only.  Two
vertical arcs which run from the edge of the side `k₁ + 1` of `f₁` to the edge `e` of one of the
three other sides of the square, with the same states at their ends, are isotopic stated
tangles.  The arcs may cross the diagonal any number of times, they may be tangent to the sides
at their ends, and their end points and heights are arbitrary. -/
theorem StatedTangle.class_eq_of_squareArc (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsq : IsSquareTable lam.side f₁ k₁ f₂ k₂) {e : E}
    (he : e = lam.side f₁ (k₁ + 2) ∨ e = lam.side f₂ (k₂ + 1) ∨ e = lam.side f₂ (k₂ + 2))
    {K K' : StatedSurfaceTangle (𝓡∂ 2) Q} {p₁ p₂ q₁ q₂ : Q × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hK' : K'.IsVerticalArc q₁ q₂ ε ε')
    (hp₁ : p₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)))
    (hq₁ : q₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)))
    (hp₂ : p₂.1 ∈ lam.edgeSet e) (hq₂ : q₂.1 ∈ lam.edgeSet e) :
    (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary Q) ℤˣ) = Quot.mk _ K' := by
  obtain ⟨par, pl, hc, -, ha, hb, hc', hd⟩ := h.exists_isPlaneCoordinates_of_isSquareTable hsq
  have hk1 : k₁ + 1 ≠ k₁ := by fin_cases k₁ <;> decide
  have hk2 : k₁ + 2 ≠ k₁ := by fin_cases k₁ <;> decide
  have hk12 : k₁ + 1 ≠ k₁ + 2 := by fin_cases k₁ <;> decide
  have hl1 : k₂ + 1 ≠ k₂ := by fin_cases k₂ <;> decide
  have hl2 : k₂ + 2 ≠ k₂ := by fin_cases k₂ <;> decide
  have hBa : lam.IsBoundaryEdge (lam.side f₁ (k₁ + 1)) :=
    hsq.isBoundaryEdge (fun e' => hk1 (congrArg Prod.snd e'))
      fun e' => hsq.ne (congrArg Prod.fst e')
  have hBb : lam.IsBoundaryEdge (lam.side f₁ (k₁ + 2)) :=
    hsq.isBoundaryEdge (fun e' => hk2 (congrArg Prod.snd e'))
      fun e' => hsq.ne (congrArg Prod.fst e')
  have hBc : lam.IsBoundaryEdge (lam.side f₂ (k₂ + 1)) :=
    hsq.isBoundaryEdge (fun e' => hsq.ne (congrArg Prod.fst e').symm)
      fun e' => hl1 (congrArg Prod.snd e')
  have hBd : lam.IsBoundaryEdge (lam.side f₂ (k₂ + 2)) :=
    hsq.isBoundaryEdge (fun e' => hsq.ne (congrArg Prod.fst e').symm)
      fun e' => hl2 (congrArg Prod.snd e')
  have hab : lam.side f₁ (k₁ + 1) ≠ lam.side f₁ (k₁ + 2) := fun e' =>
    hk12 (hsq.eq_of_side_eq_of_ne e' (fun e'' => hk2 (congrArg Prod.snd e''))
      fun e'' => hsq.ne (congrArg Prod.fst e'')).2
  have hac : lam.side f₁ (k₁ + 1) ≠ lam.side f₂ (k₂ + 1) := fun e' =>
    hsq.ne (hsq.eq_of_side_eq_of_ne e' (fun e'' => hsq.ne (congrArg Prod.fst e'').symm)
      fun e'' => hl1 (congrArg Prod.snd e'')).1
  have had : lam.side f₁ (k₁ + 1) ≠ lam.side f₂ (k₂ + 2) := fun e' =>
    hsq.ne (hsq.eq_of_side_eq_of_ne e' (fun e'' => hsq.ne (congrArg Prod.fst e'').symm)
      fun e'' => hl2 (congrArg Prod.snd e'')).1
  -- the side `2` of the plane triangle
  have hA : Convex ℝ {x | OnPlaneSide 2 x} :=
    fun _ hx _ hy _ _ ha' hb' hab' => OnPlaneSide.combo hx hy ha' hb' hab'
  have hAD : {x | OnPlaneSide 2 x} ⊆ squarePlaneDomain := fun x hx =>
    ⟨hx.1, fun e' => by
      have h2 : planeToTriangle x 1 = 0 := hx.2
      rw [e'] at h2
      norm_num [splitPoint] at h2⟩
  have hpA : OnPlaneSide 2 (pl p₁.1) := ⟨(hc.pl_mem _).1, (ha _).1 hp₁⟩
  have hqA : OnPlaneSide 2 (pl q₁.1) := ⟨(hc.pl_mem _).1, (ha _).1 hq₁⟩
  have key : ∀ (j : Fin 3) (B : Set (EuclideanSpace ℝ (Fin 2))), (2 : Fin 3) ≠ j →
      Convex ℝ B → B ⊆ squarePlaneDomain → (∀ x ∈ B, OnPlaneSide j x) → pl p₂.1 ∈ B →
      pl q₂.1 ∈ B →
      connectedComponentIn ((𝓡∂ 2).boundary Q) p₁.1 ≠
        connectedComponentIn ((𝓡∂ 2).boundary Q) p₂.1 →
      (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary Q) ℤˣ) = Quot.mk _ K' :=
    fun j B hj hB hBD hBj hp hq hne =>
      hc.class_eq_of_isVerticalArc hj hA hB hAD hBD (fun _ hx => hx) hBj hK hK' hpA hqA hp hq hne
  rcases he with rfl | rfl | rfl
  · refine key 0 {x | OnPlaneSide 0 x ∧ planeToTriangle x 1 < planeToTriangle x 0} (by decide)
      (fun x hx y hy a b ha' hb' hab' => ⟨OnPlaneSide.combo hx.1 hy.1 ha' hb' hab', ?_⟩)
      (fun x hx => ⟨hx.1.1, fun e' => ?_⟩) (fun _ hx => hx.1)
      ⟨⟨(hc.pl_mem _).1, ((hb _).1 hp₂).1⟩, ((hb _).1 hp₂).2⟩
      ⟨⟨(hc.pl_mem _).1, ((hb _).1 hq₂).1⟩, ((hb _).1 hq₂).2⟩
      (connectedComponentIn_boundary_ne_of_ne hBa hBb hab hp₁ hp₂)
    · rw [planeToTriangle_combo x y hab', planeToTriangle_combo x y hab']
      have h1 := hx.2
      have h2 := hy.2
      rcases ha'.eq_or_lt with rfl | ha''
      · rw [zero_add] at hab'
        subst hab'
        linarith
      · nlinarith [mul_pos ha'' (sub_pos.2 h1), mul_nonneg hb' (sub_pos.2 h2).le]
    · have h2 := hx.2
      rw [e'] at h2
      norm_num [splitPoint] at h2
  · refine key 0 {x | OnPlaneSide 0 x ∧ planeToTriangle x 0 < planeToTriangle x 1} (by decide)
      (fun x hx y hy a b ha' hb' hab' => ⟨OnPlaneSide.combo hx.1 hy.1 ha' hb' hab', ?_⟩)
      (fun x hx => ⟨hx.1.1, fun e' => ?_⟩) (fun _ hx => hx.1)
      ⟨⟨(hc.pl_mem _).1, ((hc' _).1 hp₂).1⟩, ((hc' _).1 hp₂).2⟩
      ⟨⟨(hc.pl_mem _).1, ((hc' _).1 hq₂).1⟩, ((hc' _).1 hq₂).2⟩
      (connectedComponentIn_boundary_ne_of_ne hBa hBc hac hp₁ hp₂)
    · rw [planeToTriangle_combo x y hab', planeToTriangle_combo x y hab']
      have h1 := hx.2
      have h2 := hy.2
      rcases ha'.eq_or_lt with rfl | ha''
      · rw [zero_add] at hab'
        subst hab'
        linarith
      · nlinarith [mul_pos ha'' (sub_pos.2 h1), mul_nonneg hb' (sub_pos.2 h2).le]
    · have h2 := hx.2
      rw [e'] at h2
      norm_num [splitPoint] at h2
  · refine key 1 {x | OnPlaneSide 1 x} (by decide)
      (fun _ hx _ hy _ _ ha' hb' hab' => OnPlaneSide.combo hx hy ha' hb' hab')
      (fun x hx => ⟨hx.1, fun e' => ?_⟩) (fun _ hx => hx)
      ⟨(hc.pl_mem _).1, (hd _).1 hp₂⟩ ⟨(hc.pl_mem _).1, (hd _).1 hq₂⟩
      (connectedComponentIn_boundary_ne_of_ne hBa hBd had hp₁ hp₂)
    have h2 : planeToTriangle x 0 = 0 := hx.2
    rw [e'] at h2
    norm_num [splitPoint] at h2

end Skein
