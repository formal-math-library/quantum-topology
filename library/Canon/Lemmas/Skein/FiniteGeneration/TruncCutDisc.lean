/-
A truncated cut of the disc.
-/
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.FiniteGeneration.Blocks
import Canon.Lemmas.Skein.FiniteGeneration.CollarBand
import Canon.Lemmas.Skein.FiniteGeneration.PlanarPiece
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutTransport

/-!
# A truncated cut of the disc

The standard disc is the closed unit disc of the plane, with the radial collar of the unit
circle in which the circle at depth `d` has radius `1 - arctan d / π`.  Cut off at depth `d`, it
is the closed disc of that radius: one cell, the open disc, and the circle of truncation.

## Main definitions

* `Skein.CutPiece.ofCell`: the piece of a cut system with one cell and no edge.

## Main results

* `BordismB.IsStandardDisc.compl_collar`: the complement of the open collar of depth `d` in the
  standard disc is the open disc of radius `1 - arctan d / π` together with the circle at
  depth `d`.
* `BordismB.IsStandardDisc.nonempty_truncCut`: a bordism with the standard disc model has a
  truncated cut.
* `BordismB.nonempty_truncCut_disc`, `BordismB.nonempty_truncCut_cap`: the disc and the cap have
  truncated cuts.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace Skein.CutPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {ε : ℝ × ℝ → F}

/-- The piece of a cut system with one cell, the image of the plane chart `ε`, and no edge. -/
def ofCell (hε : IsPlaneChart I ε) : CutPiece I F where
  Cell := Unit
  Edge := Empty
  cell _ := ε
  edge a := a.elim
  ray a := a.elim
  isPlaneChart_cell _ := hε
  isPlaneChart_edge a := a.elim
  disjoint_cell i j hij := absurd (Subsingleton.elim i j) hij
  disjoint_cell_edge _ a := a.elim
  mem_edgeEnds_of_edge_eq a := a.elim

/-- The piece with one cell covers the image of its chart. -/
theorem carrier_ofCell (hε : IsPlaneChart I ε) : (ofCell hε).carrier = range ε := by
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨_, hz⟩ := mem_iUnion.1 hz
      exact hz
    · obtain ⟨a, -⟩ := mem_iUnion.1 hz
      exact a.elim
  · intro hz
    exact mem_carrier_of_mem_cell (P := ofCell hε) (j := ()) hz

/-- Every point is a vertex of the piece with one cell: it has no edge. -/
theorem isVertex_ofCell (hε : IsPlaneChart I ε) (z : F) : (ofCell hε).IsVertex z :=
  fun a => a.elim

end Skein.CutPiece

namespace BordismB

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- The radius `1 - arctan d / π` of the circle at depth `d` of the radial collar of the unit
circle. -/
def discRadius (d : ℝ) : ℝ :=
  1 - Real.arctan d / Real.pi

/-- The radius of the circle at depth `d` decreases with the depth. -/
theorem discRadius_lt_discRadius_iff {d d' : ℝ} : discRadius d < discRadius d' ↔ d' < d := by
  unfold discRadius
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right Real.pi_pos, Real.arctan_lt_arctan_iff]

/-- The circles at all depths have radius more than `1 / 2`. -/
theorem half_lt_discRadius (d : ℝ) : 1 / 2 < discRadius d := by
  unfold discRadius
  have h := Real.arctan_lt_pi_div_two d
  have h2 : Real.arctan d / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  linarith

/-- The collar of the standard disc is radial. -/
theorem IsStandardDisc.apply_outCollar (h : W.IsStandardDisc ι) (t : EuclideanHalfSpace 1)
    (w : Circle) :
    ι (W.outCollar (t, w)) = ((discRadius (halfLineCoord t) : ℝ) : ℂ) * (w : ℂ) :=
  h.2.2 (t, w)

/-- The distance to the origin of a point of the collar of the standard disc. -/
theorem IsStandardDisc.norm_outCollar (h : W.IsStandardDisc ι)
    (p : EuclideanHalfSpace 1 × circle.carrier) :
    ‖ι (W.outCollar p)‖ = discRadius (halfLineCoord p.1) := by
  have e : ι (W.outCollar p) = ((discRadius (halfLineCoord p.1) : ℝ) : ℂ) *
      ((show Circle from p.2 : Circle) : ℂ) := h.apply_outCollar p.1 p.2
  rw [e, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  exact Real.norm_of_nonneg (by linarith [half_lt_discRadius (halfLineCoord p.1)])

/-- A point of the standard disc at distance more than `1 / 2` from the origin lies in the
collar. -/
theorem IsStandardDisc.exists_outCollar_eq_of_lt_norm (h : W.IsStandardDisc ι) {x : W.carrier}
    (hx : 1 / 2 < ‖ι x‖) : ∃ p, W.outCollar p = x := by
  have hle : ‖ι x‖ ≤ 1 := by
    have hmem : ι x ∈ Metric.closedBall (0 : ℂ) 1 := h.2.1 ▸ mem_range_self x
    simpa using hmem
  have hne : ι x ≠ 0 := by
    rw [← norm_pos_iff]
    linarith
  set θ : ℝ := Real.pi * (1 - ‖ι x‖) with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg Real.pi_pos.le (by linarith)
  have hθ1 : θ < Real.pi / 2 := by
    rw [hθ]
    nlinarith [Real.pi_pos]
  have ht : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθ1.le
  refine ⟨(halfLineMk (Real.tan θ), PlanarDomain.dir (ι x)), h.1.1 ?_⟩
  rw [h.apply_outCollar, halfLineCoord_mk_of_nonneg ht, discRadius,
    Real.arctan_tan (by linarith [Real.pi_pos]) hθ1]
  have hr : 1 - θ / Real.pi = ‖ι x‖ := by
    rw [hθ]
    field_simp
    ring
  rw [hr]
  exact PlanarDomain.norm_mul_dir hne

/-- **The standard disc cut off at depth `d`**: the complement of the open collar of depth `d`
consists of the points over the open disc of radius `1 - arctan d / π` and of the circle at
depth `d` of the collar. -/
theorem IsStandardDisc.compl_collar (h : W.IsStandardDisc ι) {d : ℝ} (hd : 0 < d) (d' : ℝ) :
    (W.inCollar '' {p | p.1.1 0 < d'} ∪ W.outCollar '' {p | p.1.1 0 < d})ᶜ =
      ι ⁻¹' Metric.ball 0 (discRadius d) ∪ collarBand W.outCollar '' ({d} ×ˢ univ) := by
  have hin : W.inCollar '' {p | p.1.1 0 < d'} = ∅ := by
    rw [image_eq_empty]
    exact eq_empty_of_isEmpty _
  rw [hin, empty_union]
  ext x
  rw [mem_compl_iff, mem_union, mem_preimage, mem_ball_zero_iff]
  constructor
  · intro hx
    by_cases hlt : ‖ι x‖ < discRadius d
    · exact Or.inl hlt
    · right
      obtain ⟨p, rfl⟩ := h.exists_outCollar_eq_of_lt_norm
        (lt_of_lt_of_le (half_lt_discRadius d) (not_lt.1 hlt))
      rw [h.norm_outCollar, discRadius_lt_discRadius_iff, not_lt] at hlt
      have hge : d ≤ halfLineCoord p.1 := not_lt.1 fun hlt' => hx ⟨p, hlt', rfl⟩
      refine ⟨(d, p.2), ⟨rfl, mem_univ _⟩, ?_⟩
      show W.outCollar (halfLineMk d, p.2) = W.outCollar p
      rw [le_antisymm hge hlt, halfLineMk_coord]
  · rintro (hx | ⟨q, ⟨hq, -⟩, rfl⟩) ⟨p, hp, hpx⟩
    · rw [← hpx, h.norm_outCollar, discRadius_lt_discRadius_iff] at hx
      exact absurd hp (not_lt.2 hx.le)
    · have hq' : q.1 = d := hq
      have hpq : p = (halfLineMk q.1, q.2) := W.injective_outCollar hpx
      have hp1 : halfLineCoord p.1 = d := by
        rw [hpq, hq']
        exact halfLineCoord_mk_of_nonneg hd.le
      exact absurd hp (not_lt.2 hp1.ge)

/-- **A truncated cut of the standard disc**, at depth `1`: the cell is the open disc of radius
`3 / 4`, and the edges are the arcs of the circle of that radius. -/
theorem IsStandardDisc.nonempty_truncCut (h : W.IsStandardDisc ι) : Nonempty (TruncCut W) := by
  obtain ⟨Q₀, ⟨A₀⟩⟩ := ClosedOrientedManifold.exists_arcSystem (ClosedOrientedManifold.empty 1)
  obtain ⟨Q, ⟨A⟩⟩ := ClosedOrientedManifold.exists_arcSystem circle
  have hr : 0 < discRadius 1 := by linarith [half_lt_discRadius 1]
  have hr1 : discRadius 1 ≤ 1 := by
    have h0 : 0 ≤ Real.arctan 1 / Real.pi :=
      div_nonneg (Real.arctan_nonneg.2 zero_le_one) Real.pi_pos.le
    unfold discRadius
    linarith
  obtain ⟨ε, hε, -, hrange⟩ := h.1.exists_isPlaneChart (injective_discChart (discRadius 1))
    (isLocalDiffeomorph_discChart hr) (by
      rw [range_discChart hr, h.2.1]
      exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr1))
  rw [range_discChart hr] at hrange
  obtain ⟨P, -, hray, hcar, hvert⟩ :=
    (isBand_collarBand_outCollar W).exists_levelPiece (m := 1) (mem_Ioi.2 one_pos) A
  have hcompl := h.compl_collar one_pos 1
  have hdisj : Disjoint (ι ⁻¹' Metric.ball 0 (discRadius 1))
      (collarBand W.outCollar '' ({1} ×ˢ univ)) := by
    rw [disjoint_left]
    rintro z hz ⟨q, ⟨hq, -⟩, rfl⟩
    have hq' : q.1 = 1 := hq
    rw [mem_preimage, mem_ball_zero_iff] at hz
    have hnorm : ‖ι (collarBand W.outCollar q)‖ = discRadius 1 := by
      show ‖ι (W.outCollar (halfLineMk q.1, q.2))‖ = _
      rw [h.norm_outCollar, hq']
      exact congrArg discRadius (halfLineCoord_mk_of_nonneg zero_le_one)
    exact absurd hz (not_lt.2 hnorm.ge)
  have hfit : (Skein.CutPiece.ofCell hε).Fits P := by
    rintro z ⟨hz, hz'⟩
    rw [Skein.CutPiece.carrier_ofCell, hrange] at hz
    rw [hcar] at hz'
    exact absurd hz' (disjoint_left.1 hdisj hz)
  exact ⟨{
    depthIn := 1
    depthOut := 1
    depthIn_pos := one_pos
    depthOut_pos := one_pos
    feetIn := Q₀
    feetOut := Q
    arcsIn := A₀
    arcsOut := A
    piece := (Skein.CutPiece.ofCell hε).union P hfit
    ray_eq_false := by
      rintro (a | a)
      · exact a.elim
      · exact hray a
    carrier_eq := by
      rw [Skein.CutPiece.carrier_union, Skein.CutPiece.carrier_ofCell, hrange, hcar, hcompl]
    isVertex_inCollar := fun q _ => isEmptyElim q
    isVertex_outCollar := fun q hq =>
      (Skein.CutPiece.isVertex_union_iff hfit _).2
        ⟨Skein.CutPiece.isVertex_ofCell hε _, hvert q hq⟩ }⟩

/-- The disc has a truncated cut. -/
theorem nonempty_truncCut_disc : Nonempty (TruncCut disc) := by
  obtain ⟨ι, h⟩ := disc_spec
  exact h.nonempty_truncCut

/-- The cap, the disc read as a bordism from the circle to the empty manifold, has a truncated
cut. -/
theorem nonempty_truncCut_cap : Nonempty (TruncCut cap) := by
  obtain ⟨T⟩ := nonempty_truncCut_disc
  exact nonempty_truncCut_reverse T

end BordismB
