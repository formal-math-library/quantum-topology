/-
The crossing of two arcs of the bigon and its two smoothings as positively ordered diagrams.
-/
import Canon.Lemmas.Skein.BigonCrossing
import Canon.Lemmas.Skein.StripCornerOrder
import Canon.Lemmas.Skein.BigonTriangleTriangulation
import Canon.Lemmas.Skein.SurfaceFraming
import Canon.Lemmas.Skein.TangleDiagram.Fibres
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs
import Canon.Skein.DiagramDegree

/-!
# The crossing of two arcs of the bigon as a diagram

The file `Canon.Lemmas.Skein.BigonCrossing` constructs three stated tangles of the thickened
strip `[0, 1] × ℝ`: two arcs that join the two edges and cross once, and the two smoothings of
the crossing, with the same four ends.  Here they are shown to be positively ordered stated
diagrams, and to be the standard crossing of two ribbons and its two smoothings over a disc of
the strip, seen through a chart of the strip by the plane: over the disc nothing else lies on
the three tangles, at any height.  Their degrees are compared.

## Main definitions and statements

* `Skein.Bigon.snd_lt_snd_of_boundaryPrecedes_left`: the left edge of the bigon runs downwards.
* `Skein.Bigon.isPositivelyOrdered_crossTangle`, `Skein.Bigon.isInDiagramPosition_crossTangle`
  and their analogues for the two smoothings: the three tangles are positively ordered diagrams;
  the two arcs of the crossing meet once, transversally, over the point `(1 / 2, 0)`
  (`Skein.Bigon.exists_isDiagramPosition_crossTangle`).
* `Skein.Bigon.crossDisc`, with `Skein.Bigon.contMDiff_crossDisc`,
  `Skein.Bigon.preserves_crossDisc`, `Skein.Bigon.injective_crossDisc`: the chart
  `(u, v) ↦ (sigmoid (u - v), u + v)` of the strip by the Euclidean plane preserves orientation.
* `Skein.Bigon.crossTangle_inter_cylinder`, `Skein.Bigon.zeroTangle_inter_cylinder`,
  `Skein.Bigon.inftyTangle_inter_cylinder`, `Skein.Bigon.crossTangle_diff_zeroTangle_cylinder`,
  `Skein.Bigon.crossTangle_diff_inftyTangle_cylinder`, `Skein.Bigon.exists_crossStrip_crossBall`:
  the three tangles in the cylinder over the image of the square `|u|, |v| ≤ 3` and outside it.
* `Skein.Bigon.crossDiagram`, `Skein.Bigon.zeroDiagram`, `Skein.Bigon.inftyDiagram`: the three
  diagrams, with their ends (`Skein.Bigon.mem_crossDiagram_ends`) and the position of their arcs
  (`Skein.Bigon.exists_mem_crossDiagram`, `Skein.Bigon.fst_ne_half_of_mem_zeroDiagram`,
  `Skein.Bigon.snd_ne_zero_of_mem_inftyDiagram`).
* `Skein.Bigon.degree_crossDiagram`: the degree of the crossing is two more than the degree of
  each of its two smoothings.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

namespace Bigon

open HalfPlaneCrossing (param param_mem_Icc param_injective hasDerivAt_param mk_mem_standardBall)
open StripBoundary (fst_eq_of_boundary_iff)

/-! ### The chart of the strip at the crossing -/

/-- The splitting `x ↦ (x 0, x 1)` of the Euclidean plane into two lines preserves
orientation. -/
theorem preserves_planeCoords :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold3.realLine.prod Manifold3.realLine)
      SurfaceFraming.coords := by
  intro x
  have hd : mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) SurfaceFraming.coords x =
      SurfaceFraming.coords := by
    rw [← mfderivWithin_univ, Manifold.mfderivWithin_plane_eq_fderivWithin, fderivWithin_univ]
    exact SurfaceFraming.coords.fderiv
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2)
    finrank_euclideanSpace_fin (by simp)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Basis.finTwoProd ℝ) ?_
    (Manifold.prod_realLine_toFun _) ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have h0 : SurfaceFraming.coords (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = (1, 0) := by
      simp [SurfaceFraming.coords_apply]
    have h1 : SurfaceFraming.coords (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = (0, 1) := by
      simp [SurfaceFraming.coords_apply]
    have h : (fun i => mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) SurfaceFraming.coords x
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = Basis.finTwoProd ℝ := by
      funext i
      rw [hd]
      fin_cases i
      · simp
        exact h0
      · simp
        exact h1
    have hdet : ((Basis.finTwoProd ℝ).det fun i => mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        SurfaceFraming.coords x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = 1 := by
      rw [h]
      exact Basis.det_self _
    exact lt_of_lt_of_eq zero_lt_one hdet.symm

/-- The chart of the open strip by the Euclidean plane: the point `(u, v)` goes to
`(sigmoid (u - v), u + v)`. -/
def crossDisc (x : EuclideanSpace ℝ (Fin 2)) : Icc (0 : ℝ) 1 × ℝ :=
  crossChart (x 0, x 1)

/-- The splitting `x ↦ (x 0, x 1)` of the Euclidean plane into two lines is smooth. -/
theorem contMDiff_planeCoords :
    ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ SurfaceFraming.coords := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact SurfaceFraming.coords.contDiff.contMDiff

/-- The chart `Skein.Bigon.crossDisc` is smooth. -/
theorem contMDiff_crossDisc : ContMDiff (𝓡 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ crossDisc :=
  contMDiff_crossChart.comp contMDiff_planeCoords

/-- The chart `Skein.Bigon.crossDisc` preserves orientation. -/
theorem preserves_crossDisc :
    (Manifold.Orientation.euclidean 2).Preserves orientation crossDisc := fun x =>
  Manifold.Orientation.PreservesAt.comp (preserves_crossChart _) (preserves_planeCoords x)
    (contMDiff_crossChart.mdifferentiableAt (by simp))
    (contMDiff_planeCoords.mdifferentiableAt (by simp))

/-- The chart `Skein.Bigon.crossDisc` is injective. -/
theorem injective_crossDisc : Function.Injective crossDisc := by
  intro x y h
  have h1 := injective_crossChart h
  ext k
  fin_cases k
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.snd h1

/-- A set of points of the thickened strip at heights of absolute value at most `3` meets the
cylinder over the image of the square `|u|, |v| ≤ 3` inside the coordinate ball. -/
theorem inter_cylinder_crossDisc {T : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hT : ∀ q ∈ T, |q.2| ≤ 3) :
    T ∩ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) = T ∩ crossBall '' standardBall := by
  ext q
  constructor
  · rintro ⟨hq, x, hx, e⟩
    refine ⟨hq, !₂[x 0, x 1, q.2], mk_mem_standardBall (hx 0) (hx 1) (hT q hq), Prod.ext ?_ ?_⟩
    · rw [← e]
      simp [crossBall, crossDisc]
    · simp [crossBall]
  · rintro ⟨hq, p, hp, rfl⟩
    refine ⟨hq, !₂[p 0, p 1], fun k => ?_, by simp [crossDisc, crossBall]⟩
    fin_cases k
    · exact hp 0
    · exact hp 1

/-- Outside the cylinder over the image of the square `|u|, |v| ≤ 3`, a set of points at heights
of absolute value at most `3` is its part outside the coordinate ball. -/
theorem diff_cylinder_crossDisc {T : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hT : ∀ q ∈ T, |q.2| ≤ 3) :
    T \ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) = T \ crossBall '' standardBall := by
  rw [← sdiff_self_inter, inter_cylinder_crossDisc hT, sdiff_self_inter]

/-! ### The heights of the ribbons -/

/-- The rise has its values in `[0, 1]`. -/
theorem rise_mem_Icc (s : ℝ) : rise s ∈ Icc (0 : ℝ) 1 := by
  unfold rise
  rcases le_or_gt s 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := s - 6) (by linarith), zero_add]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [Real.smoothTransition.zero_of_nonpos (x := -s - 6) (by linarith), add_zero]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The odd rise has its values in `[-1, 1]`. -/
theorem abs_orise_le (s : ℝ) : |orise s| ≤ 1 := by
  unfold orise
  have h1 := Real.smoothTransition.nonneg (s - 6)
  have h2 := Real.smoothTransition.le_one (s - 6)
  have h3 := Real.smoothTransition.nonneg (-s - 6)
  have h4 := Real.smoothTransition.le_one (-s - 6)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The points of a ribbon whose middle line stays at heights of absolute value at most `2` lie
at heights of absolute value at most `3`. -/
theorem abs_snd_le_of_mem_ribbon {M W G : ℝ → ℝ} (hG : ∀ s, |G s| ≤ 2)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ ribbon M W G) : |q.2| ≤ 3 := by
  obtain ⟨s, -, -, -, e⟩ := hq
  have h1 := abs_le.1 (hG s)
  have h2 := abs_le.1 e
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The order of the ends -/

/-- In the direction of the boundary of the bigon a point comes before points of its own edge
only. -/
theorem fst_eq_of_boundaryPrecedes {v w : Icc (0 : ℝ) 1 × ℝ}
    (h : BoundaryPrecedes orientation v w) : (v.1 : ℝ) = w.1 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, rfl, rfl⟩ := h
  exact fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx hy

/-- On the left edge of the bigon a point comes before another one only if it lies above it. -/
theorem snd_lt_snd_of_boundaryPrecedes_left {v w : Icc (0 : ℝ) 1 × ℝ}
    (h : BoundaryPrecedes orientation v w) (hv : (v.1 : ℝ) = 0) : w.2 < v.2 := by
  have h' : BoundaryPrecedes orientation (rotate v) (rotate w) := by
    obtain ⟨ψ, hψ, x, hx, y, hy, hx0, hy0, hyx, rfl, rfl⟩ := h
    refine ⟨rotate ∘ ψ, ⟨contMDiff_rotate.comp hψ.1, fun z => ?_,
      rotate_injective.comp_injOn hψ.2.2.1, fun z => ?_⟩, x, hx, y, hy, hx0, hy0, hyx, rfl, rfl⟩
    · exact Manifold.Orientation.PreservesAt.comp (preserves_rotate _) (hψ.2.1 z)
        (contMDiff_rotate.mdifferentiableAt (by simp)) (hψ.1.mdifferentiableAt (by simp))
    · rw [Function.comp_apply, StripCorner.rotate_mem_boundary_iff]
      exact hψ.2.2.2 z
  have hlt := StripCorner.snd_lt_snd_of_boundaryPrecedes_right h'
    (by rw [rotate_fst_coe, hv, sub_zero])
  rw [rotate_snd, rotate_snd] at hlt
  linarith

/-- A stated tangle of the bigon whose points over the boundary lie on the four end segments
over `(0, 8)` and `(1, -8)` at the height `-1` and over `(0, -8)` and `(1, 8)` at the height `1`
is positively ordered: the boundary runs down the left edge and up the right edge. -/
theorem isPositivelyOrdered_of_endSeg
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : ∀ q ∈ T.1.1, ((q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1) →
      q ∈ endSeg 0 8 (-1) ∨ q ∈ endSeg 1 (-8) (-1) ∨ q ∈ endSeg 0 (-8) 1 ∨ q ∈ endSeg 1 8 1) :
    T.IsPositivelyOrdered orientation := by
  intro p hp q hq hpq
  have hfst := fst_eq_of_boundaryPrecedes hpq
  have hpb : (p.1.1 : ℝ) = 0 ∨ (p.1.1 : ℝ) = 1 := by
    obtain ⟨ψ, hψ, x, -, y, -, hx, -, -, e, -⟩ := hpq
    rw [← mem_boundary_strip_iff, ← e]
    exact (hψ.2.2.2 x).2 hx
  have hqb : (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1 := by
    rw [← hfst]
    exact hpb
  rcases hpb with h0 | h1
  · have hlt := snd_lt_snd_of_boundaryPrecedes_left hpq h0
    rcases h p hp (Or.inl h0) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases h q hq hqb with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      linarith [abs_le.1 c, abs_le.1 c']
  · have hlt := StripCorner.snd_lt_snd_of_boundaryPrecedes_right hpq h1
    rcases h p hp (Or.inr h1) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases h q hq hqb with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      linarith [abs_le.1 c, abs_le.1 c']

section Ribbons

variable {m : ℕ} {L : Type*} {X Y H : Fin m → ℝ → ℝ}

/-- A point of a tangle of ribbons over a point of the boundary of the strip lies on an end. -/
theorem exists_mem_ends_of_mem_ribbonTangle (h : IsRibbonFamily X Y H) (σ : Fin m → Bool → L)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : q ∈ (ribbonTangle X Y H h σ).1.1)
    (hb : (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1) : ∃ l, q ∈ (ribbonTangle X Y H h σ).1.2 l := by
  obtain ⟨j, t, ht, e0, e1, e2⟩ := (mem_ribbonTangle_bands h σ q).1 hq
  rcases (h.boundary_iff j t ht).1 (e0 ▸ hb) with rfl | rfl
  · exact ⟨σ j false, (mem_ribbonTangle_ends h σ _ q).2 ⟨j, Or.inl ⟨rfl, e0, e1, e2⟩⟩⟩
  · exact ⟨σ j true, (mem_ribbonTangle_ends h σ _ q).2 ⟨j, Or.inr ⟨rfl, e0, e1, e2⟩⟩⟩

/-- Ribbons over curves of the strip that do not meet stand in diagram position. -/
theorem IsRibbonFamily.isDiagramPosition_of_injective (h : IsRibbonFamily X Y H)
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X j t = X j' t' →
      Y j t = Y j' t' → j = j' ∧ t = t') :
    IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun j => ribbonBand (X j) (Y j) (H j)) := by
  have hne : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (j, t) ≠ (j', t') →
      stripCurve (X j) (Y j) t ≠ stripCurve (X j') (Y j') t' := by
    intro j j' t ht t' ht' hne e
    have e1 : X j t = X j' t' := by
      rw [← stripCurve_fst_coe (Y j) (h.mem_Icc j t ht),
        ← stripCurve_fst_coe (Y j') (h.mem_Icc j' t' ht'), e]
    obtain ⟨rfl, rfl⟩ := hinj j j' t ht t' ht' e1 (congrArg Prod.snd e)
    exact hne rfl
  refine isDiagramPosition_verticalArcs (γ := fun j => stripCurve (X j) (Y j)) (η := H)
    (r := fun _ => 1 / 4) _ (h.isTangleParam _)
    (fun j t ht => mfderivWithin_stripCurve_ne_zero (h.contDiffOn_fst j) (h.contDiffOn_snd j)
      (h.mem_Icc j) ht (h.velocity j t ht)) ?_ ?_
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne', rfl, e⟩
    exact hne j j' t ht t' ht' hne' e.symm
  · intro j j' t ht t' ht' hne' e
    exact absurd e (hne j j' t ht t' ht' hne')

/-- A tangle of `m` ribbons has `m` components. -/
theorem IsRibbonFamily.card_connectedComponents (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → L) :
    Nat.card (ConnectedComponents (ribbonTangle X Y H h σ).1.1) = m := by
  have hc := (h.isTangleParam fun i : Fin 0 => i.elim0).card_connectedComponents
  rwa [zero_add] at hc

/-- A point of the thickened strip between two points of a ribbon that lie over the same point
of its middle line is a point of the ribbon. -/
theorem mem_ribbon_of_between {M W G : ℝ → ℝ} {z : Icc (0 : ℝ) 1 × ℝ} {h₁ h h₂ s : ℝ}
    (hs : s ∈ Icc (-8 : ℝ) 8) (e0 : (z.1 : ℝ) = xi (M s)) (e1 : z.2 = W s)
    (b₁ : |h₁ - G s| ≤ 1 / 4) (b₂ : |h₂ - G s| ≤ 1 / 4) (l₁ : h₁ < h) (l₂ : h < h₂) :
    (z, h) ∈ ribbon M W G :=
  ⟨s, hs, e0, e1, abs_le.2 ⟨by linarith [(abs_le.1 b₁).1], by linarith [(abs_le.1 b₂).2]⟩⟩

end Ribbons

/-! ### The crossing of two arcs and its smoothings as diagrams -/

section Crossing

variable (σ : Fin 2 → Bool → ℤˣ)

/-- An end of the crossing or of one of its smoothings is one of the four end segments. -/
theorem mem_endSeg_of_mem_tripleEnds {l : ℤˣ} {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : q ∈ tripleEnds σ l) :
    q ∈ endSeg 0 8 (-1) ∨ q ∈ endSeg 1 (-8) (-1) ∨ q ∈ endSeg 0 (-8) 1 ∨ q ∈ endSeg 1 8 1 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

/-- The crossing of the two arcs is positively ordered. -/
theorem isPositivelyOrdered_crossTangle : (crossTangle σ).IsPositivelyOrdered orientation :=
  isPositivelyOrdered_of_endSeg fun q hq hb => by
    obtain ⟨l, hl⟩ := exists_mem_ends_of_mem_ribbonTangle isRibbonFamily_cross σ hq hb
    have hl' : q ∈ (crossTangle σ).1.2 l := hl
    rw [crossTangle_snd] at hl'
    exact mem_endSeg_of_mem_tripleEnds σ hl'

/-- The `0`-smoothing of the crossing is positively ordered. -/
theorem isPositivelyOrdered_zeroTangle : (zeroTangle σ).IsPositivelyOrdered orientation :=
  isPositivelyOrdered_of_endSeg fun q hq hb => by
    obtain ⟨l, hl⟩ := exists_mem_ends_of_mem_ribbonTangle isRibbonFamily_zero (zeroLabels σ) hq hb
    have hl' : q ∈ (zeroTangle σ).1.2 l := hl
    rw [zeroTangle_snd] at hl'
    exact mem_endSeg_of_mem_tripleEnds σ hl'

/-- The `∞`-smoothing of the crossing is positively ordered. -/
theorem isPositivelyOrdered_inftyTangle : (inftyTangle σ).IsPositivelyOrdered orientation :=
  isPositivelyOrdered_of_endSeg fun q hq hb => by
    obtain ⟨l, hl⟩ :=
      exists_mem_ends_of_mem_ribbonTangle isRibbonFamily_infty (inftyLabels σ) hq hb
    have hl' : q ∈ (inftyTangle σ).1.2 l := hl
    rw [inftyTangle_snd] at hl'
    exact mem_endSeg_of_mem_tripleEnds σ hl'

/-- The two arcs of the `0`-smoothing of the crossing do not meet. -/
theorem injective_zero (j j' : Fin 2) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (t' : ℝ)
    (_ : t' ∈ Icc (0 : ℝ) 1)
    (e0 : xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t)) = xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j'
      (param (-8) 8 t')))
    (e1 : (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) =
      (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j' (param (-8) 8 t')) : j = j' ∧ t = t' := by
  have h88 : (-8 : ℝ) < 8 := by norm_num
  have hne : xi (-smoothAbs (param (-8) 8 t)) ≠ xi (smoothAbs (param (-8) 8 t')) ∧
      xi (smoothAbs (param (-8) 8 t)) ≠ xi (-smoothAbs (param (-8) 8 t')) := by
    have h1 := xi_lt_half (a := -smoothAbs (param (-8) 8 t))
      (by linarith [smoothAbs_pos (param (-8) 8 t)])
    have h2 := half_lt_xi (smoothAbs_pos (param (-8) 8 t'))
    have h3 := xi_lt_half (a := -smoothAbs (param (-8) 8 t'))
      (by linarith [smoothAbs_pos (param (-8) 8 t')])
    have h4 := half_lt_xi (smoothAbs_pos (param (-8) 8 t))
    exact ⟨by linarith, by linarith⟩
  fin_cases j <;> fin_cases j'
  · exact ⟨rfl, param_injective h88 e1⟩
  · exact absurd e0 hne.1
  · exact absurd e0 hne.2
  · exact ⟨rfl, param_injective h88 e1⟩

/-- The two arcs of the `∞`-smoothing of the crossing do not meet. -/
theorem injective_infty (j j' : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (t' : ℝ)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e0 : xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) =
      xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j' (param (-8) 8 t')))
    (e1 : (![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) =
      (![fun s => -smoothAbs s, fun s => smoothAbs s] : Fin 2 → ℝ → ℝ) j' (param (-8) 8 t')) :
    j = j' ∧ t = t' := by
  have h88 : (-8 : ℝ) < 8 := by norm_num
  have htt : t = t' := by
    have e0' : xi (param (-8) 8 t) = xi (param (-8) 8 t') := by
      fin_cases j <;> fin_cases j' <;> exact e0
    exact param_injective h88 (xi_injOn (param_mem_Icc h88.le ht) (param_mem_Icc h88.le ht') e0')
  subst htt
  have hpos := smoothAbs_pos (param (-8) 8 t)
  fin_cases j <;> fin_cases j'
  · exact ⟨rfl, rfl⟩
  · have e1' : -smoothAbs (param (-8) 8 t) = smoothAbs (param (-8) 8 t) := e1
    linarith
  · have e1' : smoothAbs (param (-8) 8 t) = -smoothAbs (param (-8) 8 t) := e1
    linarith
  · exact ⟨rfl, rfl⟩

/-- The `0`-smoothing of the crossing stands in diagram position: its two arcs do not meet. -/
theorem isInDiagramPosition_zeroTangle : (zeroTangle σ).IsInDiagramPosition :=
  ⟨0, 2, _, _, zeroLabels σ, isRibbonFamily_zero.isDiagramPosition_of_injective injective_zero,
    rfl⟩

/-- The `∞`-smoothing of the crossing stands in diagram position: its two arcs do not meet. -/
theorem isInDiagramPosition_inftyTangle : (inftyTangle σ).IsInDiagramPosition :=
  ⟨0, 2, _, _, inftyLabels σ,
    isRibbonFamily_infty.isDiagramPosition_of_injective injective_infty, rfl⟩

/-- The crossing of the two arcs is a diagram of two arcs: its two ribbons stand in diagram
position.  The two arcs meet once, over the point `(1 / 2, 0)`, where they cross
transversally. -/
theorem exists_isDiagramPosition_crossTangle :
    ∃ a : Fin 2 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsDiagramPosition ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i : Fin 0 => i.elim0) a ∧
      (crossTangle σ).1 = (bandSystemSet (fun i : Fin 0 => i.elim0) a, bandEnds a σ) := by
  have h88 : (-8 : ℝ) < 8 := by norm_num
  have hR := isRibbonFamily_cross
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpar : param (-8) 8 (1 / 2) = 0 := by
    unfold param
    norm_num
  set X : Fin 2 → ℝ → ℝ := fun j t =>
    xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) with hX
  set Y : Fin 2 → ℝ → ℝ := fun j t =>
    (![fun s => -s, fun s => s] : Fin 2 → ℝ → ℝ) j (param (-8) 8 t) with hY
  set G : Fin 2 → ℝ → ℝ := fun j t =>
    (![fun s => -hill s - rise s, fun s => hill s + rise s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t) with hG
  have hXj : ∀ j t, X j t = xi (param (-8) 8 t) := by
    intro j t
    fin_cases j <;> rfl
  have hfst : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((stripCurve (X j) (Y j) t).1 : ℝ) = xi (param (-8) 8 t) := fun j t ht => by
    rw [stripCurve_fst_coe _ (hR.mem_Icc j t ht), hXj]
  -- two points of the arcs over one point of the strip
  have key : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      stripCurve (X j) (Y j) t = stripCurve (X j') (Y j') t' →
        (j = j' ∧ t = t') ∨ (j ≠ j' ∧ t = 1 / 2 ∧ t' = 1 / 2) := by
    intro j j' t ht t' ht' e
    have e0 : xi (param (-8) 8 t) = xi (param (-8) 8 t') := by
      rw [← hfst j t ht, ← hfst j' t' ht', e]
    have htt : t = t' :=
      param_injective h88 (xi_injOn (param_mem_Icc h88.le ht) (param_mem_Icc h88.le ht') e0)
    subst htt
    have e1 : Y j t = Y j' t := congrArg Prod.snd e
    have hzero : param (-8) 8 t = 0 → t = 1 / 2 := by
      intro h0
      unfold param at h0
      linarith
    fin_cases j <;> fin_cases j'
    · exact Or.inl ⟨rfl, rfl⟩
    · have e1' : -param (-8) 8 t = param (-8) 8 t := e1
      exact Or.inr ⟨by decide, hzero (by linarith), hzero (by linarith)⟩
    · have e1' : param (-8) 8 t = -param (-8) 8 t := e1
      exact Or.inr ⟨by decide, hzero (by linarith), hzero (by linarith)⟩
    · exact Or.inl ⟨rfl, rfl⟩
  -- the derivatives of the coordinates of the two arcs at the crossing
  have hdX : ∀ j, HasDerivWithinAt
      ((fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) ∘ stripCurve (X j) (Y j))
      (Real.sigmoid 0 * (1 - Real.sigmoid 0) * (8 - -8)) (Icc 0 1) (1 / 2) := by
    intro j
    have h1 : HasDerivAt (xi ∘ param (-8) 8)
        (Real.sigmoid (param (-8) 8 (1 / 2)) * (1 - Real.sigmoid (param (-8) 8 (1 / 2))) *
          (8 - -8)) (1 / 2) :=
      (hasDerivAt_xi (by rw [hpar]; norm_num)).comp _ (hasDerivAt_param (-8) 8 (1 / 2))
    rw [hpar] at h1
    exact h1.hasDerivWithinAt.congr (fun s hs => hfst j s hs) (hfst j _ hhalf)
  have hdY0 : HasDerivWithinAt ((fun z : Icc (0 : ℝ) 1 × ℝ => z.2) ∘ stripCurve (X 0) (Y 0))
      (-(8 - -8)) (Icc 0 1) (1 / 2) := (hasDerivAt_param (-8) 8 (1 / 2)).neg.hasDerivWithinAt
  have hdY1 : HasDerivWithinAt ((fun z : Icc (0 : ℝ) 1 × ℝ => z.2) ∘ stripCurve (X 1) (Y 1))
      (8 - -8) (Icc 0 1) (1 / 2) := (hasDerivAt_param (-8) 8 (1 / 2)).hasDerivWithinAt
  have hsig : 0 < Real.sigmoid 0 * (1 - Real.sigmoid 0) :=
    mul_pos (Real.sigmoid_pos 0) (by linarith [Real.sigmoid_lt_one 0])
  have hc₀ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hc₁ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : Icc (0 : ℝ) 1 × ℝ => z.2) := contMDiff_snd
  have hπ₀ := hc₀.mdifferentiable (by simp)
  have hπ₁ := hc₁.mdifferentiable (by simp)
  have hγ : ∀ j, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (stripCurve (X j) (Y j)) (Icc 0 1) (1 / 2) := fun j =>
    ((contMDiffOn_stripCurve (hR.contDiffOn_fst j) (hR.contDiffOn_snd j)
      (hR.mem_Icc j)).mdifferentiableOn (by simp)) _ hhalf
  have hu := uniqueDiffOn_Icc zero_lt_one (1 / 2 : ℝ) hhalf
  have hfin2 : ∀ a b c : Fin 2, a ≠ b → c ≠ b → a = c := by decide
  refine ⟨_, isDiagramPosition_verticalArcs (γ := fun j => stripCurve (X j) (Y j)) (η := G)
    (r := fun _ => 1 / 4) _ (hR.isTangleParam _)
    (fun j t ht => mfderivWithin_stripCurve_ne_zero (hR.contDiffOn_fst j)
      (hR.contDiffOn_snd j) (hR.mem_Icc j) ht (hR.velocity j t ht)) ?_ ?_, rfl⟩
  · refine (finite_range fun j : Fin 2 => stripCurve (X j) (Y j) (1 / 2)).subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, rfl, e⟩
    rcases key j j' t ht t' ht' e.symm with ⟨rfl, rfl⟩ | ⟨-, rfl, -⟩
    · exact absurd rfl hne
    · exact ⟨j, rfl⟩
  · intro j j' t ht t' ht' hne e
    rcases key j j' t ht t' ht' e with ⟨rfl, rfl⟩ | ⟨hjj, rfl, rfl⟩
    · exact absurd rfl hne
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_boundary_strip_iff, hfst j _ hhalf, hpar, xi_zero]
      norm_num
    · fin_cases j <;> fin_cases j'
      · exact absurd rfl hjj
      · refine Manifold.linearIndependent_velocities e (hπ₀ _) (hπ₁ _) (hγ 0) (hγ 1) hu hu
          (hdX 0) hdY0 (hdX 1) hdY1 ?_
        nlinarith
      · refine Manifold.linearIndependent_velocities e (hπ₀ _) (hπ₁ _) (hγ 1) (hγ 0) hu hu
          (hdX 1) hdY1 (hdX 0) hdY0 ?_
        nlinarith
      · exact absurd rfl hjj
    · intro j'' t'' ht'' e''
      rcases key j'' j t'' ht'' _ hhalf e'' with ⟨rfl, rfl⟩ | ⟨hj'', rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (by rw [hfin2 j'' j j' hj'' (Ne.symm hjj)])

/-- The crossing of the two arcs stands in diagram position. -/
theorem isInDiagramPosition_crossTangle : (crossTangle σ).IsInDiagramPosition := by
  obtain ⟨a, h, e⟩ := exists_isDiagramPosition_crossTangle σ
  exact ⟨0, 2, _, a, σ, h, e⟩

/-- The points of the crossing and of its two smoothings lie at heights of absolute value at
most `3`. -/
theorem abs_snd_le_of_mem_triple {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hq : q ∈ (crossTangle σ).1.1 ∨ q ∈ (zeroTangle σ).1.1 ∨ q ∈ (inftyTangle σ).1.1) :
    |q.2| ≤ 3 := by
  have hh : ∀ s, |hill s + rise s| ≤ 2 := fun s => abs_le.2
    ⟨by linarith [hill_nonneg s, (rise_mem_Icc s).1],
      by linarith [hill_le_one s, (rise_mem_Icc s).2]⟩
  have hh' : ∀ s, |-hill s - rise s| ≤ 2 := fun s => abs_le.2
    ⟨by linarith [hill_le_one s, (rise_mem_Icc s).2],
      by linarith [hill_nonneg s, (rise_mem_Icc s).1]⟩
  have ho : ∀ s, |orise s| ≤ 2 := fun s => (abs_orise_le s).trans (by norm_num)
  have ho' : ∀ s, |-orise s| ≤ 2 := fun s => by
    rw [abs_neg]
    exact ho s
  rw [crossTangle_fst, zeroTangle_fst, inftyTangle_fst] at hq
  rcases hq with (hq | hq) | (hq | hq) | (hq | hq)
  exacts [abs_snd_le_of_mem_ribbon hh' hq, abs_snd_le_of_mem_ribbon hh hq,
    abs_snd_le_of_mem_ribbon ho' hq, abs_snd_le_of_mem_ribbon ho hq,
    abs_snd_le_of_mem_ribbon ho' hq, abs_snd_le_of_mem_ribbon ho hq]

/-- The two ribbons of the standard crossing, seen through the coordinate ball, are pieces of
the two ribbons of the crossing of the two arcs, run through lengthwise. -/
theorem exists_crossStrip_crossBall :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
      (crossTangle σ).1.1 = bandSystemSet c a ∧
      (IsCrossStrip c crossBall overRibbon ∨ IsArcCrossStrip a crossBall overRibbon) ∧
      (IsCrossStrip c crossBall underRibbon ∨ IsArcCrossStrip a crossBall underRibbon) := by
  refine ⟨0, 2, _, _, isRibbonFamily_cross.isTangleParam _, rfl, Or.inr ?_, Or.inr ?_⟩
  · refine ⟨1, 1 / 2, 1 / 16, 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩
    have hpar : param (-8) 8 (1 / 2 + 1 / 16 * t) = t := by
      unfold param
      ring
    have ht7 : |t| ≤ 7 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht6 : |t| ≤ 6 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, overRibbon,
      Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
    rw [xi_of_abs_le ht7, rise_of_abs_le ht6, sub_zero, add_zero, add_zero]
    simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
    ring
  · refine ⟨0, 1 / 2, -(1 / 16), 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.2], by linarith [ht.1], ?_⟩⟩
    have hpar : param (-8) 8 (1 / 2 + -(1 / 16) * t) = -t := by
      unfold param
      ring
    have ht7 : |(-t)| ≤ 7 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht6 : |(-t)| ≤ 6 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [ribbonBand, verticalBand, stripCurve, crossBall, crossChart, underRibbon,
      Matrix.cons_val_one, Matrix.cons_val_zero, hpar]
    rw [xi_of_abs_le ht7, rise_of_abs_le ht6, hill_neg, zero_sub, zero_add, neg_neg, sub_zero]
    simp only [one_mul, Matrix.cons_val, Prod.mk.injEq, true_and]
    ring

/-- Over the image of the square `|u|, |v| ≤ 3` the crossing of the two arcs is the standard
crossing of two ribbons, seen through the coordinate ball. -/
theorem crossTangle_inter_cylinder :
    (crossTangle σ).1.1 ∩ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) =
      crossBall '' (ribbonCrossing ∩ standardBall) := by
  rw [inter_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inl hq),
    crossTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_strandOver hp, crossBall_mem_strandUnder hp, or_comm]
  rfl

/-- Over the image of the square `|u|, |v| ≤ 3` the `0`-smoothing is the standard
`A`-smoothing, seen through the coordinate ball. -/
theorem zeroTangle_inter_cylinder :
    (zeroTangle σ).1.1 ∩ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) =
      crossBall '' (ribbonASmoothing ∩ standardBall) := by
  rw [inter_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inr (Or.inl hq)),
    zeroTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_zeroLeft hp, crossBall_mem_zeroRight hp]
  change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
  rw [abs_eq (smoothAbs_pos _).le]
  tauto

/-- Over the image of the square `|u|, |v| ≤ 3` the `∞`-smoothing is the standard
`B`-smoothing, seen through the coordinate ball. -/
theorem inftyTangle_inter_cylinder :
    (inftyTangle σ).1.1 ∩ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) =
      crossBall '' (ribbonBSmoothing ∩ standardBall) := by
  rw [inter_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inr (Or.inr hq)),
    inftyTangle_fst]
  refine inter_image_crossBall fun p hp => ?_
  rw [mem_union, crossBall_mem_inftyLower hp, crossBall_mem_inftyUpper hp]
  change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
  rw [abs_eq (smoothAbs_pos _).le]
  tauto

/-- Away from the cylinder over the image of the square `|u|, |v| ≤ 3` the crossing and its
`0`-smoothing coincide. -/
theorem crossTangle_diff_zeroTangle_cylinder :
    (crossTangle σ).1.1 \ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) =
      (zeroTangle σ).1.1 \ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) := by
  rw [diff_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inl hq),
    diff_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inr (Or.inl hq)),
    crossTangle_fst, zeroTangle_fst]
  ext x
  constructor
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨((strandUnder_subset hx).resolve_left hxB).1, hxB⟩
    · exact ⟨((strandOver_subset hx).resolve_left hxB).1, hxB⟩
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨(zeroLeft_subset hx).resolve_left hxB, hxB⟩
    · exact ⟨(zeroRight_subset hx).resolve_left hxB, hxB⟩

/-- Away from the cylinder over the image of the square `|u|, |v| ≤ 3` the crossing and its
`∞`-smoothing coincide. -/
theorem crossTangle_diff_inftyTangle_cylinder :
    (crossTangle σ).1.1 \ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) =
      (inftyTangle σ).1.1 \ Prod.fst ⁻¹' (crossDisc '' {x | ∀ k, |x k| ≤ 3}) := by
  rw [diff_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inl hq),
    diff_cylinder_crossDisc fun q hq => abs_snd_le_of_mem_triple σ (Or.inr (Or.inr hq)),
    crossTangle_fst, inftyTangle_fst]
  ext x
  constructor
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨((strandUnder_subset hx).resolve_left hxB).2, hxB⟩
    · exact ⟨((strandOver_subset hx).resolve_left hxB).2, hxB⟩
  · rintro ⟨hx | hx, hxB⟩
    · exact ⟨(inftyLower_subset hx).resolve_left hxB, hxB⟩
    · exact ⟨(inftyUpper_subset hx).resolve_left hxB, hxB⟩

/-- The crossing of the two arcs of the bigon over the graphs `x = xi y` and `x = xi (-y)`, with
the states `σ` on its four ends, as a positively ordered stated diagram. -/
def crossDiagram : PositiveDiagram orientation :=
  ⟨crossTangle σ, isInDiagramPosition_crossTangle σ, isPositivelyOrdered_crossTangle σ⟩

/-- The `0`-smoothing of the crossing of two arcs of the bigon, two arcs returning to the edge
they start from, as a positively ordered stated diagram. -/
def zeroDiagram : PositiveDiagram orientation :=
  ⟨zeroTangle σ, isInDiagramPosition_zeroTangle σ, isPositivelyOrdered_zeroTangle σ⟩

/-- The `∞`-smoothing of the crossing of two arcs of the bigon, two arcs crossing the strip, as
a positively ordered stated diagram. -/
def inftyDiagram : PositiveDiagram orientation :=
  ⟨inftyTangle σ, isInDiagramPosition_inftyTangle σ, isPositivelyOrdered_inftyTangle σ⟩

/-- The ends of the crossing: the lower arc has its ends over the points `(0, 8)` and `(1, -8)`
at the height `-1`, with the states `σ 0 false` and `σ 0 true`; the upper arc has its ends over
`(0, -8)` and `(1, 8)` at the height `1`, with the states `σ 1 false` and `σ 1 true`. -/
theorem mem_crossDiagram_ends (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (crossDiagram σ).1.1.2 l ↔
      (σ 0 false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
      (σ 0 true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 - -1| ≤ 1 / 4) ∨
      (σ 1 false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = -8 ∧ |q.2 - 1| ≤ 1 / 4) ∨
      (σ 1 true = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1| ≤ 1 / 4) := by
  change q ∈ (crossTangle σ).1.2 l ↔ _
  rw [crossTangle_snd]
  rfl

/-- The `0`-smoothing has the ends of the crossing, with the same states. -/
theorem zeroDiagram_ends : (zeroDiagram σ).1.1.2 = (crossDiagram σ).1.1.2 :=
  (zeroTangle_snd σ).trans (crossTangle_snd σ).symm

/-- The `∞`-smoothing has the ends of the crossing, with the same states. -/
theorem inftyDiagram_ends : (inftyDiagram σ).1.1.2 = (crossDiagram σ).1.1.2 :=
  (inftyTangle_snd σ).trans (crossTangle_snd σ).symm

/-- The two arcs of the crossing pass over one point of the strip, one above the other: over
this point the diagram has points at the heights `1` and `-1`, and none at the height `0`. -/
theorem exists_mem_crossDiagram :
    ∃ z : Icc (0 : ℝ) 1 × ℝ, (z, (1 : ℝ)) ∈ (crossDiagram σ).1.1.1 ∧
      (z, (0 : ℝ)) ∉ (crossDiagram σ).1.1.1 ∧ (z, (-1 : ℝ)) ∈ (crossDiagram σ).1.1.1 := by
  have hmem : ∀ h : ℝ, |h| ≤ 3 → ((crossChart (0, 0), h) ∈ (crossDiagram σ).1.1.1 ↔
      |h - 1| ≤ 1 / 4 ∨ |h + 1| ≤ 1 / 4) := by
    intro h hh
    have hp : (!₂[0, 0, h] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
      mk_mem_standardBall (by norm_num) (by norm_num) hh
    have e : crossBall !₂[0, 0, h] = (crossChart (0, 0), h) := by simp [crossBall]
    change (crossChart (0, 0), h) ∈ (crossTangle σ).1.1 ↔ _
    rw [crossTangle_fst, ← e, mem_union, crossBall_mem_strandOver hp,
      crossBall_mem_strandUnder hp]
    simp [hill_zero, or_comm]
  refine ⟨crossChart (0, 0), (hmem 1 (by norm_num)).2 (Or.inl (by norm_num)), fun h0 => ?_,
    (hmem (-1) (by norm_num)).2 (Or.inr (by norm_num))⟩
  rcases (hmem 0 (by norm_num)).1 h0 with h | h <;> norm_num at h

/-- No point of the `0`-smoothing lies over the middle line `x = 1 / 2` of the strip: each of
its two arcs stays on the side of the edge it starts from. -/
theorem fst_ne_half_of_mem_zeroDiagram {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hq : q ∈ (zeroDiagram σ).1.1.1) : (q.1.1 : ℝ) ≠ 1 / 2 := by
  have hq' : q ∈ (zeroTangle σ).1.1 := hq
  rw [zeroTangle_fst] at hq'
  rcases hq' with ⟨s, -, e, -, -⟩ | ⟨s, -, e, -, -⟩
  · rw [e]
    exact (xi_lt_half (by linarith [smoothAbs_pos s])).ne
  · rw [e]
    exact (half_lt_xi (smoothAbs_pos s)).ne'

/-- No point of the `∞`-smoothing lies over the line `y = 0` of the strip: one of its two arcs
runs across the strip below this line and the other one above it. -/
theorem snd_ne_zero_of_mem_inftyDiagram {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hq : q ∈ (inftyDiagram σ).1.1.1) : q.1.2 ≠ 0 := by
  have hq' : q ∈ (inftyTangle σ).1.1 := hq
  rw [inftyTangle_fst] at hq'
  rcases hq' with ⟨s, -, -, e, -⟩ | ⟨s, -, -, e, -⟩
  · rw [e]
    linarith [smoothAbs_pos s]
  · rw [e]
    exact (smoothAbs_pos s).ne'

/-! ### The degrees of the three diagrams -/

/-- The two arcs of the crossing have exactly one double point. -/
theorem ncard_doublePoints_crossTangle : (crossTangle σ).doublePoints.ncard = 1 := by
  have hsub : (crossTangle σ).doublePoints ⊆ {crossChart (0, 0)} := by
    rintro z ⟨h₁, h, h₂, l₁, l₂, m₁, nm, m₂⟩
    rw [crossTangle_fst] at m₁ nm m₂
    have hmix : ∀ s ∈ Icc (-8 : ℝ) 8, ∀ s' ∈ Icc (-8 : ℝ) 8, (z.1 : ℝ) = xi s → z.2 = -s →
        (z.1 : ℝ) = xi s' → z.2 = s' → z = crossChart (0, 0) := by
      intro s hs s' hs' e0 e1 e0' e1'
      have hss : s = s' := xi_injOn hs hs' (e0.symm.trans e0')
      have h0 : s = 0 := by linarith
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [e0, h0, crossChart_fst_coe, xi_of_abs_le (by norm_num), sub_self]
      · rw [e1, h0, crossChart_snd, neg_zero, add_zero]
    rcases m₁ with ⟨s, hs, e0, e1, b⟩ | ⟨s, hs, e0, e1, b⟩ <;>
      rcases m₂ with ⟨s', hs', e0', e1', b'⟩ | ⟨s', hs', e0', e1', b'⟩
    · obtain rfl : s = s' := neg_injective (e1.symm.trans e1')
      exact absurd (Or.inl (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂)) nm
    · exact hmix s hs s' hs' e0 e1 e0' e1'
    · exact hmix s' hs' s hs e0' e1' e0 e1
    · obtain rfl : s = s' := e1.symm.trans e1'
      exact absurd (Or.inr (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂)) nm
  have hne : (crossTangle σ).doublePoints.Nonempty := by
    obtain ⟨z, h1, h0, h2⟩ := exists_mem_crossDiagram σ
    exact ⟨z, -1, 0, 1, by norm_num, by norm_num, h2, h0, h1⟩
  rw [hne.subset_singleton_iff.1 hsub, ncard_singleton]

/-- The `0`-smoothing of the crossing has no double point. -/
theorem doublePoints_zeroTangle : (zeroTangle σ).doublePoints = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨h₁, h, h₂, l₁, l₂, m₁, nm, m₂⟩
  rw [zeroTangle_fst] at m₁ nm m₂
  have hne : ∀ s s' : ℝ, xi (-smoothAbs s) ≠ xi (smoothAbs s') := fun s s' e => by
    have h1 := xi_lt_half (a := -smoothAbs s) (by linarith [smoothAbs_pos s])
    have h2 := half_lt_xi (smoothAbs_pos s')
    linarith
  rcases m₁ with ⟨s, hs, e0, e1, b⟩ | ⟨s, hs, e0, e1, b⟩ <;>
    rcases m₂ with ⟨s', hs', e0', e1', b'⟩ | ⟨s', hs', e0', e1', b'⟩
  · obtain rfl : s = s' := e1.symm.trans e1'
    exact nm (Or.inl (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂))
  · exact hne s s' (e0.symm.trans e0')
  · exact hne s' s (e0'.symm.trans e0)
  · obtain rfl : s = s' := e1.symm.trans e1'
    exact nm (Or.inr (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂))

/-- The `∞`-smoothing of the crossing has no double point. -/
theorem doublePoints_inftyTangle : (inftyTangle σ).doublePoints = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨h₁, h, h₂, l₁, l₂, m₁, nm, m₂⟩
  rw [inftyTangle_fst] at m₁ nm m₂
  have hne : ∀ s s' : ℝ, -smoothAbs s ≠ smoothAbs s' := fun s s' e => by
    linarith [smoothAbs_pos s, smoothAbs_pos s']
  rcases m₁ with ⟨s, hs, e0, e1, b⟩ | ⟨s, hs, e0, e1, b⟩ <;>
    rcases m₂ with ⟨s', hs', e0', e1', b'⟩ | ⟨s', hs', e0', e1', b'⟩
  · obtain rfl : s = s' := xi_injOn hs hs' (e0.symm.trans e0')
    exact nm (Or.inl (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂))
  · exact hne s s' (e1.symm.trans e1')
  · exact hne s' s (e1'.symm.trans e1)
  · obtain rfl : s = s' := xi_injOn hs hs' (e0.symm.trans e0')
    exact nm (Or.inr (mem_ribbon_of_between hs e0 e1 b b' l₁ l₂))

/-- **The crossing rule lowers the degree by two.**  The crossing of the two arcs of the bigon
has one double point, two components and four boundary points, and each of its two smoothings
has no double point, two components and the same four boundary points with the same states: the
degree of the crossing is two more than the degree of each smoothing. -/
theorem degree_crossDiagram :
    (crossDiagram σ).degree = (zeroDiagram σ).degree + 2 ∧
      (crossDiagram σ).degree = (inftyDiagram σ).degree + 2 := by
  have hdz : (zeroTangle σ).decreasingPairs orientation =
      (crossTangle σ).decreasingPairs orientation := by
    unfold StatedTangle.decreasingPairs
    rw [zeroTangle_snd, crossTangle_snd]
  have hdi : (inftyTangle σ).decreasingPairs orientation =
      (crossTangle σ).decreasingPairs orientation := by
    unfold StatedTangle.decreasingPairs
    rw [inftyTangle_snd, crossTangle_snd]
  have hbc : (Prod.fst '' (crossTangle σ).1.1 ∩
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard = 2 * 2 := by
    obtain ⟨a, h, e⟩ := exists_isDiagramPosition_crossTangle σ
    rw [congrArg Prod.fst e]
    exact h.ncard_boundaryPoints
  have hbz : (Prod.fst '' (zeroTangle σ).1.1 ∩
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard = 2 * 2 :=
    (isRibbonFamily_zero.isDiagramPosition_of_injective injective_zero).ncard_boundaryPoints
  have hbi : (Prod.fst '' (inftyTangle σ).1.1 ∩
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard = 2 * 2 :=
    (isRibbonFamily_infty.isDiagramPosition_of_injective injective_infty).ncard_boundaryPoints
  have hcc : Nat.card (ConnectedComponents (crossTangle σ).1.1) = 2 :=
    isRibbonFamily_cross.card_connectedComponents σ
  have hcz : Nat.card (ConnectedComponents (zeroTangle σ).1.1) = 2 :=
    isRibbonFamily_zero.card_connectedComponents (zeroLabels σ)
  have hci : Nat.card (ConnectedComponents (inftyTangle σ).1.1) = 2 :=
    isRibbonFamily_infty.card_connectedComponents (inftyLabels σ)
  have hc : (crossDiagram σ).degree = 2 * (crossTangle σ).doublePoints.ncard +
      Nat.card (ConnectedComponents (crossTangle σ).1.1) +
      (Prod.fst '' (crossTangle σ).1.1 ∩
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard +
      ((crossTangle σ).decreasingPairs orientation).ncard := rfl
  have hz : (zeroDiagram σ).degree = 2 * (zeroTangle σ).doublePoints.ncard +
      Nat.card (ConnectedComponents (zeroTangle σ).1.1) +
      (Prod.fst '' (zeroTangle σ).1.1 ∩
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard +
      ((zeroTangle σ).decreasingPairs orientation).ncard := rfl
  have hi : (inftyDiagram σ).degree = 2 * (inftyTangle σ).doublePoints.ncard +
      Nat.card (ConnectedComponents (inftyTangle σ).1.1) +
      (Prod.fst '' (inftyTangle σ).1.1 ∩
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)).ncard +
      ((inftyTangle σ).decreasingPairs orientation).ncard := rfl
  rw [hc, hz, hi, ncard_doublePoints_crossTangle, doublePoints_zeroTangle,
    doublePoints_inftyTangle, ncard_empty, hcc, hcz, hci, hbc, hbz, hbi, hdz, hdi]
  exact ⟨by ring, by ring⟩

end Crossing

end Bigon

end Skein
