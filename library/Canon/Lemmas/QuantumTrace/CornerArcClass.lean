/-
Vertical arcs between two sides of a smooth ideal triangle have one isotopy class.
-/
import Canon.Lemmas.Skein.DiscArc.Convex
import Canon.Lemmas.Skein.PlaneChartBand
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Skein.Stated
import Canon.Skein.VerticalArc

/-!
# Corner arcs of a smooth ideal triangle

Let `T` be a smooth ideal triangulation of a surface with one face whose three sides lie on three
different edges, so that the surface is an ideal triangle.  A vertical arc
(`Skein.StatedSurfaceTangle.IsVerticalArc`) which runs between two different sides of the
triangle is determined, up to isotopy of stated tangles, by the two sides and the two states:
this is the uniqueness of the corner arcs of the triangle.

The proof reads the triangle in its plane coordinates
(`Surface.IdealTriangulation.IsSmooth.exists_contMDiff_planeChart`), where it is the plane
triangle minus its vertices, a convex region, and applies the classification of vertical planar
bands of a convex region (`Skein.DiscArc.IsPathInvariant.eq_of_vertical`): both arcs are isotopic
to the standard band over the straight chord between their end points, and the chords are moved
into each other by sliding their ends along the two sides.

## Main definitions and statements

* `Surface.openPlaneTriangle`, `Surface.OnPlaneSide k`: the open plane triangle and the points of
  the side `k` of the plane triangle.
* `Surface.IdealTriangulation.IsSmooth.exists_isPlaneChart`: the plane coordinates of a smooth
  triangle are global plane coordinates in the sense of `Skein.IsPlaneCoordinates`.
* `Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc`: in plane coordinates whose interior
  region is the open plane triangle, two vertical arcs between two convex pieces of two
  different sides with the same states are isotopic.
* `Skein.StatedTangle.class_eq_of_cornerArc`: two vertical arcs between the same two different
  sides with the same states are isotopic.
* `Skein.StatedSkein.mk_eq_of_isVerticalArc`: they have the same class in the stated skein
  module.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Surface

/-! ### The plane triangle -/

/-- The open plane triangle: the points of the plane whose three barycentric coordinates are
positive. -/
def openPlaneTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i, 0 < planeToTriangle p i}

theorem isOpen_openPlaneTriangle : IsOpen openPlaneTriangle :=
  isOpen_planeToTriangle_pos

theorem openPlaneTriangle_subset : openPlaneTriangle ⊆ planeToTriangle ⁻¹' idealTriangle :=
  fun _ hp => planeToTriangle_mem_of_pos hp

/-- The barycentric coordinates are affine functions of the plane coordinates. -/
theorem planeToTriangle_combo (p q : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a + b = 1)
    (i : Fin 3) :
    planeToTriangle (a • p + b • q) i = a * planeToTriangle p i + b * planeToTriangle q i := by
  fin_cases i
  · change 1 - (a • p + b • q) 0 - (a • p + b • q) 1
      = a * (1 - p 0 - p 1) + b * (1 - q 0 - q 1)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-1 : ℝ) * hab
  · change (a • p + b • q) 0 = a * p 0 + b * q 0
    simp
  · change (a • p + b • q) 1 = a * p 1 + b * q 1
    simp

theorem convex_openPlaneTriangle : Convex ℝ openPlaneTriangle := by
  intro p hp q hq a b ha hb hab i
  rw [planeToTriangle_combo p q hab]
  rcases ha.lt_or_eq with ha' | rfl
  · have := mul_pos ha' (hp i)
    have := mul_nonneg hb (hq i).le
    linarith
  · rw [zero_add] at hab
    subst hab
    simpa using hq i

/-- The gradient of the barycentric coordinate `i` in the plane coordinates. -/
def coordGrad (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-1, -1], !₂[1, 0], !₂[0, 1]] i

theorem inner_coordGrad (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪coordGrad i, x - y⟫_ℝ = planeToTriangle x i - planeToTriangle y i := by
  fin_cases i
  · change ⟪(!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)), x - y⟫_ℝ
      = (1 - x 0 - x 1) - (1 - y 0 - y 1)
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · change ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), x - y⟫_ℝ = x 0 - y 0
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · change ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), x - y⟫_ℝ = x 1 - y 1
    simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The point `p` of the plane lies on the side `k` of the plane triangle: it is a point of the
triangle, not a vertex, whose barycentric coordinate at the vertex opposite to the side `k`
vanishes. -/
def OnPlaneSide (k : Fin 3) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  planeToTriangle p ∈ idealTriangle ∧ planeToTriangle p (k + 2) = 0

namespace OnPlaneSide

variable {k l : Fin 3} {p q : EuclideanSpace ℝ (Fin 2)}

theorem notMem (h : OnPlaneSide k p) : p ∉ openPlaneTriangle :=
  fun hp => (hp (k + 2)).ne' h.2

theorem nonneg (h : OnPlaneSide k p) (i : Fin 3) : 0 ≤ planeToTriangle p i :=
  idealTriangle_nonneg h.1 i

/-- On a side only the coordinate at the opposite vertex vanishes. -/
theorem pos (h : OnPlaneSide k p) {i : Fin 3} (hi : i ≠ k + 2) : 0 < planeToTriangle p i := by
  obtain ⟨h1, h2⟩ := idealTriangle_pos_of_side h.1 h.2
  have : i = k ∨ i = k + 1 := by
    revert hi
    fin_cases i <;> fin_cases k <;> decide
  rcases this with rfl | rfl
  · exact h1
  · exact h2

/-- The segment between two points of a side lies in that side. -/
theorem combo (hp : OnPlaneSide k p) (hq : OnPlaneSide k q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : OnPlaneSide k (a • p + b • q) :=
  ⟨convex_planeTriangle hp.1 hq.1 ha hb hab, by
    rw [planeToTriangle_combo p q hab, hp.2, hq.2, mul_zero, mul_zero, add_zero]⟩

/-- The open chord between points of two different sides lies in the open triangle. -/
theorem chordArc_mem (hp : OnPlaneSide k p) (hq : OnPlaneSide l q) (hkl : k ≠ l) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : Skein.DiscArc.chordArc p q t ∈ openPlaneTriangle := by
  intro i
  have e : Skein.DiscArc.chordArc p q t = (1 - t) • p + t • q := by
    simp only [Skein.DiscArc.chordArc, smul_sub, sub_smul, one_smul]
    abel
  rw [e, planeToTriangle_combo p q (by ring)]
  have h1 : 0 < 1 - t := by linarith [ht.2]
  by_cases hi : i = k + 2
  · have hi' : i ≠ l + 2 := fun h => hkl (add_right_cancel (hi.symm.trans h))
    have := mul_pos ht.1 (hq.pos hi')
    have := mul_nonneg h1.le (hp.nonneg i)
    linarith
  · have := mul_pos h1 (hp.pos hi)
    have := mul_nonneg ht.1.le (hq.nonneg i)
    linarith

theorem ne (hp : OnPlaneSide k p) (hq : OnPlaneSide l q) (hkl : k ≠ l) : p ≠ q := by
  rintro rfl
  have hi' : k + 2 ≠ l + 2 := fun h => hkl (add_right_cancel h)
  exact (hq.pos hi').ne' hp.2

end OnPlaneSide

end Surface

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-! ### The plane coordinates of a smooth triangle -/

/-- In a triangulation with one face whose three sides lie on three different edges, every side
of the face is a boundary edge. -/
theorem isBoundaryEdge_side_of_injective [Subsingleton F] (T : IdealTriangulation S F E) (f : F)
    (hf : Function.Injective (T.side f)) (k : Fin 3) : T.IsBoundaryEdge (T.side f k) := by
  refine ⟨(f, k), rfl, fun p hp => Prod.ext (Subsingleton.elim _ _) (hf ?_)⟩
  rw [← hp, Subsingleton.elim p.1 f]

/-- In a triangulation with one face whose three sides lie on three different edges, the points
of the face which lie on the edge of the side `k` are the points of the side `k`. -/
theorem faceMap_mem_edgeSet_side_iff [Subsingleton F] (T : IdealTriangulation S F E) (f : F)
    (hf : Function.Injective (T.side f)) (k : Fin 3) (x : idealTriangle) :
    T.faceMap f x ∈ T.edgeSet (T.side f k) ↔ (x : Fin 3 → ℝ) (k + 2) = 0 := by
  rw [faceMap_mem_edgeSet_iff_of_isBoundaryEdge (T.isBoundaryEdge_side_of_injective f hf k)]
  simp

/-- Points of two different sides of a triangle lie in different components of the boundary. -/
theorem connectedComponentIn_boundary_ne [Subsingleton F]
    [ChartedSpace (EuclideanHalfSpace 2) S] (T : IdealTriangulation S F E) (f : F)
    (hf : Function.Injective (T.side f)) {i j : Fin 3} (hij : i ≠ j) {s s' : S}
    (hs : s ∈ T.edgeSet (T.side f i)) (hs' : s' ∈ T.edgeSet (T.side f j)) :
    connectedComponentIn ((𝓡∂ 2).boundary S) s ≠ connectedComponentIn ((𝓡∂ 2).boundary S) s' := by
  rw [connectedComponentIn_boundary_eq (T.isBoundaryEdge_side_of_injective f hf i) hs,
    connectedComponentIn_boundary_eq (T.isBoundaryEdge_side_of_injective f hf j) hs']
  intro h
  exact Set.disjoint_left.1 (T.edgeSet_disjoint (hf.ne hij)) hs (h ▸ hs)

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The plane coordinates of a smooth triangle are global plane coordinates.**  Let `T` be a
smooth ideal triangulation with one face whose three sides lie on three different edges.  The
parametrisation of the surface by the plane triangle minus its vertices and the plane
coordinates are inverse to each other and smooth, the interior points of the surface are the
points with coordinates in the open plane triangle, and the points of the edge of the side `k`
are the points with coordinates on the side `k` of the plane triangle. -/
theorem IsSmooth.exists_isPlaneChart [Subsingleton F] {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : IdealTriangulation S F E} (h : T.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (T.side f)) :
    ∃ (par : EuclideanSpace ℝ (Fin 2) → S) (pl : S → EuclideanSpace ℝ (Fin 2)),
      Skein.IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl ∧
      (∀ x : idealTriangle, pl (T.faceMap f x) = triangleToPlane x) ∧
      (∀ (k : Fin 3) (s : S), s ∈ T.edgeSet (T.side f k) ↔ OnPlaneSide k (pl s)) := by
  obtain ⟨pl, hpl, hplx⟩ := h.exists_contMDiff_planeChart f hf
  obtain ⟨hdim, hsm⟩ := h
  obtain ⟨g, hg, hgs, hgb⟩ := hsm f
  have hsurj : ∀ y : S, ∃ x : idealTriangle, T.faceMap f x = y :=
    (T.isHomeomorph_faceMap_of_injective f hf).surjective
  have hcoord : ∀ x : idealTriangle, planeToTriangle (pl (T.faceMap f x)) = x := fun x => by
    rw [hplx, planeToTriangle_triangleToPlane x.2]
  have hplmem : ∀ y, planeToTriangle (pl y) ∈ idealTriangle := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hcoord]
    exact x.2
  have hparpl : ∀ y, g (pl y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hg _ (hplmem _)]
    exact congrArg (T.faceMap f) (Subtype.ext (hcoord x))
  have hplpar : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, pl (g p) = p := by
    intro p hp
    rw [hg p hp, hplx]
    exact triangleToPlane_planeToTriangle p
  refine ⟨g, pl, ⟨isOpen_openPlaneTriangle, openPlaneTriangle_subset, hgs, hpl, hplpar, hparpl,
    hplmem, fun y => ?_⟩, hplx, fun k s => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [mem_boundary_iff (T := T)]
    constructor
    · rintro ⟨e, -, hx⟩ hK
      obtain ⟨f', k, rfl⟩ := T.side_surjective e
      obtain rfl := Subsingleton.elim f f'
      rw [T.faceMap_mem_edgeSet_side_iff f hf] at hx
      have := hK (k + 2)
      rw [hcoord] at this
      exact this.ne' hx
    · intro hK
      have : ∃ i, (x : Fin 3 → ℝ) i = 0 := by
        by_contra hne
        push Not at hne
        refine hK fun i => ?_
        rw [hcoord]
        exact lt_of_le_of_ne (idealTriangle_nonneg x.2 i) (hne i).symm
      obtain ⟨i, hi⟩ := this
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
      exact ⟨T.side f k, T.isBoundaryEdge_side_of_injective f hf k, T.faceMap_mem_edgeSet hk⟩
  · obtain ⟨x, rfl⟩ := hsurj s
    rw [T.faceMap_mem_edgeSet_side_iff f hf, OnPlaneSide, hcoord]
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩

end Surface.IdealTriangulation

namespace Skein

open Surface Surface.IdealTriangulation DiscArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-! ### Corner arcs -/

/-- The straight chord is injective. -/
theorem DiscArc.injOn_chordArc {P Q : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) (s : Set ℝ) :
    InjOn (chordArc P Q) s := by
  intro t _ t' _ h
  simp only [chordArc, add_right_inj] at h
  exact smul_left_injective ℝ (sub_ne_zero.2 hPQ.symm) h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- In global plane coordinates whose interior region is the open plane triangle, the image of a
convex set of points of one side of the plane triangle lies in one component of the boundary. -/
theorem IsPlaneCoordinates.connectedComponentIn_par_eq
    {D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
    {pl : S → EuclideanSpace ℝ (Fin 2)} (hc : IsPlaneCoordinates openPlaneTriangle D par pl)
    {i : Fin 3} {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A) (hAD : A ⊆ D)
    (hAi : ∀ x ∈ A, OnPlaneSide i x) {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hy : y ∈ A) :
    connectedComponentIn ((𝓡∂ 2).boundary S) (par x) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (par y) := by
  have hsub : par '' A ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hc.mem_boundary_iff, hc.pl_par z (hAD hz)]
    exact (hAi z hz).notMem
  have hpre : IsPreconnected (par '' A) :=
    hA.isPreconnected.image par (hc.contMDiffOn_par.continuousOn.mono hAD)
  exact connectedComponentIn_eq
    (hpre.subset_connectedComponentIn (mem_image_of_mem par hx) hsub (mem_image_of_mem par hy))

/-- A vertical arc between points of two different sides of the plane triangle, in global plane
coordinates whose interior region is the open plane triangle, with its ends in two different
components of the boundary, has the class of the standard band over the straight chord between
the plane coordinates of its end points. -/
theorem IsPlaneCoordinates.bandClass_chordArc_of_isVerticalArc
    {D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
    {pl : S → EuclideanSpace ℝ (Fin 2)} (hc : IsPlaneCoordinates openPlaneTriangle D par pl)
    {i j : Fin 3} (hij : i ≠ j) {K : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ : S × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hp₁ : OnPlaneSide i (pl p₁.1))
    (hp₂ : OnPlaneSide j (pl p₂.1))
    (hne : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 ≠
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1) :
    IsPlaneCoordinates.bandClass par ((𝓡∂ 2).boundary S) ε ε'
      (fun p => chordArc (pl p₁.1) (pl p₂.1) p.1) (fun p => 0 * p.1 + 1 * p.2) =
        some (Quot.mk _ K) := by
  obtain ⟨a, ha, hT, hvert, -, hinj, h0, h1⟩ := hK
  obtain rfl : K = arcTangle ha ε ε' := Subtype.ext hT
  subst h0 h1
  set P := pl (a (0, 0)).1 with hP_def
  set Q := pl (a (1, 0)).1 with hQ_def
  have hP : OnPlaneSide i P := hp₁
  have hQ : OnPlaneSide j Q := hp₂
  have hPD : P ∈ D := hc.pl_mem _
  have hQD : Q ∈ D := hc.pl_mem _
  have hPQ : P ≠ Q := hP.ne hQ hij
  have hb := hc.isPlanarBand_of_isTangleParam ha
  have hb' : IsPlanarBand openPlaneTriangle P Q (fun p => chordArc P Q p.1)
      (fun p => 0 * p.1 + 1 * p.2) :=
    isPlanarBand_chordArc 0 hPQ one_pos fun t ht => hP.chordArc_mem hQ hij ht
  have hplinj : Function.Injective pl := fun y y' e => by
    rw [← hc.par_pl y, ← hc.par_pl y', e]
  have hnord : ¬ (connectedComponentIn ((𝓡∂ 2).boundary S) (par P) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (par Q)) := by
    rw [hP_def, hQ_def, hc.par_pl, hc.par_pl]
    exact hne
  have hinv : IsPathInvariant openPlaneTriangle P Q
      (connectedComponentIn ((𝓡∂ 2).boundary S) (par P) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (par Q))
      (IsPlaneCoordinates.bandClass par ((𝓡∂ 2).boundary S) ε ε') :=
    ⟨fun hg hz => IsPlaneCoordinates.bandClass_congr par _ ε ε' hg hz, fun hpath =>
      hc.bandClass_eq_of_isPlanarPath hpath hPD hP.notMem hQD hQ.notMem
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par P hPD]; exact hP.notMem))
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par Q hQD]; exact hQ.notMem)) ε ε'⟩
  have hβ : IsArc openPlaneTriangle P Q (chordArc P Q) :=
    hb'.isArc_core (fun _ _ => rfl) (injOn_chordArc hPQ _)
  have hi' : i + 2 ≠ j + 2 := fun h => hij (add_right_cancel h)
  have key := hinv.eq_of_vertical isOpen_openPlaneTriangle convex_openPlaneTriangle hP.notMem
    hQ.notMem hβ (e₀ := coordGrad (i + 2)) (e₁ := coordGrad (j + 2))
    (fun x hx => by rw [inner_coordGrad, hP.2, sub_zero]; exact (hx _).le)
    (by rw [inner_coordGrad, hP.2, sub_zero]; exact hQ.nonneg _)
    (fun x hx => by rw [inner_coordGrad, hQ.2, sub_zero]; exact (hx _).le)
    (by rw [inner_coordGrad, hQ.2, sub_zero]; exact hP.nonneg _)
    (by
      rw [derivWithin_chordArc P Q ⟨le_rfl, zero_le_one⟩, inner_coordGrad, hP.2, sub_zero]
      exact hQ.pos hi')
    (by
      rw [derivWithin_chordArc P Q ⟨zero_le_one, le_rfl⟩, inner_coordGrad, hQ.2, zero_sub,
        neg_lt_zero]
      exact hP.pos hi'.symm)
    hb hb' (fun p hp => congrArg pl (hvert p.1 hp.1 p.2 hp.2)) (fun _ _ => rfl)
    (fun t ht t' ht' e => hinj ht ht' (hplinj e)) (injOn_chordArc hPQ _)
    (fun h => absurd h hnord) (fun h => absurd h hnord) (fun h => absurd h hnord)
  rw [← key]
  exact hc.bandClass_of_isTangleParam ha ε ε'

/-- **Vertical arcs between two convex pieces of two sides are isotopic.**  Take global plane
coordinates on a surface whose interior region is the open plane triangle, and two convex sets
`A` and `B` of points of two different sides of the plane triangle, inside the domain of the
coordinates.  Two vertical arcs which run from a point with coordinates in `A` to a point with
coordinates in `B`, with the same states at their ends, are isotopic stated tangles, provided
that the two ends of one of them lie in different components of the boundary.  The arcs may be
tangent to the boundary at their ends, and their end points and heights are arbitrary. -/
theorem IsPlaneCoordinates.class_eq_of_isVerticalArc
    {D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
    {pl : S → EuclideanSpace ℝ (Fin 2)} (hc : IsPlaneCoordinates openPlaneTriangle D par pl)
    {i j : Fin 3} (hij : i ≠ j) {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hAD : A ⊆ D) (hBD : B ⊆ D) (hAi : ∀ x ∈ A, OnPlaneSide i x)
    (hBj : ∀ x ∈ B, OnPlaneSide j x) {K K' : StatedSurfaceTangle (𝓡∂ 2) S}
    {p₁ p₂ q₁ q₂ : S × ℝ} {ε ε' : ℤˣ} (hK : K.IsVerticalArc p₁ p₂ ε ε')
    (hK' : K'.IsVerticalArc q₁ q₂ ε ε') (hp₁ : pl p₁.1 ∈ A) (hq₁ : pl q₁.1 ∈ A)
    (hp₂ : pl p₂.1 ∈ B) (hq₂ : pl q₂.1 ∈ B)
    (hne : connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 ≠
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1) :
    (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) = Quot.mk _ K' := by
  set P := pl p₁.1 with hP_def
  set Q := pl p₂.1 with hQ_def
  set P' := pl q₁.1 with hP'_def
  set Q' := pl q₂.1 with hQ'_def
  -- the components of the boundary through the images of `A` and of `B`
  have hcA : ∀ x ∈ A, connectedComponentIn ((𝓡∂ 2).boundary S) (par x) =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₁.1 := fun x hx => by
    rw [← hc.par_pl p₁.1]
    exact hc.connectedComponentIn_par_eq hA hAD hAi hx hp₁
  have hcB : ∀ x ∈ B, connectedComponentIn ((𝓡∂ 2).boundary S) (par x) =
      connectedComponentIn ((𝓡∂ 2).boundary S) p₂.1 := fun x hx => by
    rw [← hc.par_pl p₂.1]
    exact hc.connectedComponentIn_par_eq hB hBD hBj hx hp₂
  have hne' : connectedComponentIn ((𝓡∂ 2).boundary S) q₁.1 ≠
      connectedComponentIn ((𝓡∂ 2).boundary S) q₂.1 := by
    rw [← hc.par_pl q₁.1, ← hc.par_pl q₂.1, hcA _ hq₁, hcB _ hq₂]
    exact hne
  have e₁ := hc.bandClass_chordArc_of_isVerticalArc hij hK (hAi _ hp₁) (hBj _ hp₂) hne
  have e₂ := hc.bandClass_chordArc_of_isVerticalArc hij hK' (hAi _ hq₁) (hBj _ hq₂) hne'
  -- the chords between the points which slide along the two sides
  set a : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • P + u • P' with ha_def
  set b : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • Q + u • Q' with hb_def
  have haA : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ A := fun u hu =>
    hA hp₁ hq₁ (by linarith [hu.2]) hu.1 (by ring)
  have hbB : ∀ u ∈ Icc (0 : ℝ) 1, b u ∈ B := fun u hu =>
    hB hp₂ hq₂ (by linarith [hu.2]) hu.1 (by ring)
  have hmem : ∀ {k : Fin 3} {x : EuclideanSpace ℝ (Fin 2)}, OnPlaneSide k x → x ∈ D →
      x ∈ D ∧ x ∉ openPlaneTriangle ∧ par x ∈ (𝓡∂ 2).boundary S := fun {k x} hx hxD =>
    ⟨hxD, hx.notMem, (hc.mem_boundary_iff _).2 (by rw [hc.pl_par x hxD]; exact hx.notMem)⟩
  have hfam := hc.bandClass_eq_of_family (X := (𝓡∂ 2).boundary S)
    (G := fun u p => chordArc (a u) (b u) p.1) (Z := fun _ p => 0 * p.1 + 1 * p.2)
    (A := a) (B := b)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => chordArc (a q.1) (b q.1) q.2.1) := by
        simp only [chordArc, ha_def, hb_def]
        fun_prop
      exact this.contDiffOn)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => 0 * q.2.1 + 1 * q.2.2) := by fun_prop
      exact this.contDiffOn)
    (fun u hu => isPlanarBand_chordArc 0
      ((hAi _ (haA u hu)).ne (hBj _ (hbB u hu)) hij) one_pos
      fun t ht => (hAi _ (haA u hu)).chordArc_mem (hBj _ (hbB u hu)) hij ht)
    (fun u hu => hmem (hAi _ (haA u hu)) (hAD (haA u hu)))
    (fun u hu => hmem (hBj _ (hbB u hu)) (hBD (hbB u hu)))
    (fun u hu hcomp => absurd ((hcA _ (haA u hu)).symm.trans (hcomp.trans (hcB _ (hbB u hu))))
      hne)
    ε ε'
  have ha0 : a 0 = P := by simp [ha_def]
  have ha1 : a 1 = P' := by simp [ha_def]
  have hb0 : b 0 = Q := by simp [hb_def]
  have hb1 : b 1 = Q' := by simp [hb_def]
  simp only [ha0, ha1, hb0, hb1] at hfam
  rw [e₁, e₂] at hfam
  exact Option.some.inj hfam

/-- **Corner arcs are unique up to isotopy.**  Let `T` be a smooth ideal triangulation with one
face whose three sides lie on three different edges.  Two vertical arcs which run from the edge
of the side `i` to the edge of a different side `j`, with the same states at their ends, are
isotopic stated tangles.  The arcs may be tangent to the sides at their ends, and their end
points and heights are arbitrary. -/
theorem StatedTangle.class_eq_of_cornerArc [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (T.side f)) {i j : Fin 3}
    (hij : i ≠ j) {K K' : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ q₁ q₂ : S × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hK' : K'.IsVerticalArc q₁ q₂ ε ε')
    (hp₁ : p₁.1 ∈ T.edgeSet (T.side f i)) (hq₁ : q₁.1 ∈ T.edgeSet (T.side f i))
    (hp₂ : p₂.1 ∈ T.edgeSet (T.side f j)) (hq₂ : q₂.1 ∈ T.edgeSet (T.side f j)) :
    (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) = Quot.mk _ K' := by
  obtain ⟨par, pl, hc, -, hside⟩ := h.exists_isPlaneChart f hf
  exact hc.class_eq_of_isVerticalArc hij (A := {x | OnPlaneSide i x})
    (B := {x | OnPlaneSide j x})
    (fun _ hx _ hy _ _ ha hb hab => OnPlaneSide.combo hx hy ha hb hab)
    (fun _ hx _ hy _ _ ha hb hab => OnPlaneSide.combo hx hy ha hb hab)
    (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx => hx) (fun _ hx => hx) hK hK'
    ((hside i _).1 hp₁) ((hside i _).1 hq₁) ((hside j _).1 hp₂) ((hside j _).1 hq₂)
    (T.connectedComponentIn_boundary_ne f hf hij hp₁ hp₂)

/-- **Corner arcs have one class in the stated skein module.**  Two vertical arcs from the edge
of the side `i` to the edge of a different side `j` of a smooth ideal triangle, with the same
states, represent the same element of the stated skein module. -/
theorem StatedSkein.mk_eq_of_isVerticalArc [Subsingleton F] (o : Manifold.Orientation (𝓡∂ 2) S)
    (T : IdealTriangulation S F E) (h : T.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (T.side f)) (R : Type*) [CommRing R] (r : Rˣ) {i j : Fin 3}
    (hij : i ≠ j) {K K' : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ q₁ q₂ : S × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hK' : K'.IsVerticalArc q₁ q₂ ε ε')
    (hp₁ : p₁.1 ∈ T.edgeSet (T.side f i)) (hq₁ : q₁.1 ∈ T.edgeSet (T.side f i))
    (hp₂ : p₂.1 ∈ T.edgeSet (T.side f j)) (hq₂ : q₂.1 ∈ T.edgeSet (T.side f j)) :
    StatedSkein.mk o R r K = StatedSkein.mk o R r K' := by
  unfold StatedSkein.mk
  rw [StatedTangle.class_eq_of_cornerArc h f hf hij hK hK' hp₁ hq₁ hp₂ hq₂]

end Skein
