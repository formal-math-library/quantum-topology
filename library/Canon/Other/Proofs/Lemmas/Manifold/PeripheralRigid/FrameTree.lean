import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# The tree of a surface with a slab

The slab of a surface is a collar of it, so the surface has its tree; the two ends of the edge of
a point of the slab are labellings of the slab that are, below and above the middle, the vertex
of the point.

## Main definitions

* `Canon.CutFrame.twoSidedCut`

## Main results

* `Canon.CutFrame.range_collar`, `Canon.CutFrame.endLabelling_of_level`,
  `Canon.CutFrame.exists_sideLabels`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S)

/-- The height of the slab as a homeomorphism with the line, fixing zero. -/
private def heightHomeo : ℝ ≃ₜ Ioo (-3 : ℝ) 3 where
  toFun t := ⟨3 * (t / (1 + |t|)), by
    have h : |t / (1 + |t|)| < 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |t| by positivity), div_lt_one (by positivity)]
      linarith
    rw [abs_lt] at h
    constructor <;> linarith⟩
  invFun s := (s / 3 : ℝ) / (1 - |(s / 3 : ℝ)|)
  left_inv t := by
    show 3 * (t / (1 + |t|)) / 3 / (1 - |3 * (t / (1 + |t|)) / 3|) = t
    have h : (0 : ℝ) < 1 + |t| := by positivity
    rw [mul_div_cancel_left₀ _ (three_ne_zero' ℝ), abs_div, abs_of_pos h]
    field_simp
    ring
  right_inv s := by
    refine Subtype.ext ?_
    show 3 * ((s / 3 : ℝ) / (1 - |(s / 3 : ℝ)|) /
      (1 + |(s / 3 : ℝ) / (1 - |(s / 3 : ℝ)|)|)) = s
    have h : (0 : ℝ) < 1 - |(s / 3 : ℝ)| := by
      rw [sub_pos, abs_lt]
      constructor <;> linarith [s.2.1, s.2.2]
    rw [abs_div (s / 3 : ℝ) (1 - |(s / 3 : ℝ)|), abs_of_pos h]
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.mul (continuous_id.div (by fun_prop) ?_)) _
    exact fun t => by positivity
  continuous_invFun := by
    refine (by fun_prop : Continuous fun s : Ioo (-3 : ℝ) 3 => (s / 3 : ℝ)).div (by fun_prop) ?_
    intro s
    rw [sub_ne_zero]
    refine (abs_lt.2 ⟨?_, ?_⟩).ne' <;> linarith [s.2.1, s.2.2]

private theorem heightHomeo_zero : heightHomeo 0 = ⟨0, by norm_num⟩ :=
  Subtype.ext (show 3 * ((0 : ℝ) / (1 + |(0 : ℝ)|)) = 0 by simp)

private theorem mul_heightHomeo_pos {a t : ℝ} :
    0 < a * t ↔ 0 < a * (heightHomeo t : ℝ) := by
  have h : (0 : ℝ) < 3 / (1 + |t|) := by positivity
  rw [show (heightHomeo t : ℝ) = t * (3 / (1 + |t|)) from by
    show 3 * (t / (1 + |t|)) = _
    ring, ← mul_assoc, mul_pos_iff_of_pos_right h]

/-- The slab, as a collar of the surface. -/
def twoSidedCut (hS : IsCompact S) : TwoSidedCut M where
  surface := S
  collar z := D.slab (z.1, heightHomeo z.2)
  isCompact := hS
  isOpenEmbedding :=
    D.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap heightHomeo.isOpenEmbedding)
  collar_zero s := by rw [heightHomeo_zero]; exact D.slab_zero s

theorem range_collar (hS : IsCompact S) : range (D.twoSidedCut hS).collar = range D.slab := by
  refine Subset.antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
  rintro _ ⟨⟨s, t⟩, rfl⟩
  exact ⟨(s, heightHomeo.symm t), congrArg D.slab (Prod.ext rfl (heightHomeo.apply_symm_apply t))⟩

variable {hS : IsCompact S} {x₀ : M}

/-- On the side of `a` of the middle of the slab the end is the vertex. -/
theorem endLabelling_of_level {a : ℝ} (ha : a ≠ 0) {y : M} (hy : y ∈ Sᶜ)
    (hy' : y ∈ range (D.twoSidedCut hS).collar) (h : 0 < a * D.level y) (q : Quotient x₀ y) :
    ((D.twoSidedCut hS).endLabelling x₀ ha).toFun y hy' q =
      Piece.of (W := (D.twoSidedCut hS).surfaceᶜ) hy q := by
  refine (D.twoSidedCut hS).endLabelling_eq_of ha hy' hy ?_ q
  rw [mul_heightHomeo_pos]
  have hc := (D.twoSidedCut hS).collar_coord ⟨y, hy'⟩
  conv at h => rw [show y = _ from hc.symm]
  exact h.trans_eq (congrArg (a * ·) (D.level_slab _))

/-- A surface with a slab gives labels of the two sides of the slab and of the boundary off the
middle, as the construction of a surface with prescribed trace takes them. -/
theorem exists_sideLabels (hS : IsCompact S) (x₀ : M)
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] :
    let C := D.twoSidedCut hS
    ∃ (La Lb : Labelling (fun (g : FundamentalGroup M x₀) (v : Piece x₀ C.surfaceᶜ) => g • v)
        (range D.slab))
      (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : Piece x₀ C.surfaceᶜ) => g • v)
        (manifoldBoundary 3 M \ {y ∈ range D.slab | D.level y = 0})),
      (∀ y hy₀ (hy : y ∈ range D.slab), D.level y < 0 →
        ∀ q, L₀.toFun y hy₀ q = La.toFun y hy q) ∧
      (∀ y hy₀ (hy : y ∈ range D.slab), 0 < D.level y →
        ∀ q, L₀.toFun y hy₀ q = Lb.toFun y hy q) ∧
      (∀ y hy q, (C.graph x₀).Adj (La.toFun y hy q) (Lb.toFun y hy q) ∧
        C.IsPositive (La.toFun y hy q) (Lb.toFun y hy q)) ∧
      (∀ y (hy : y ∈ range D.slab) (hy' : y ∈ C.surface) q,
        ((C.endsLabelling x₀).toFun y hy' q) = (La.toFun y hy q, Lb.toFun y hy q)) ∧
      ∀ y hy₀ (hy : y ∈ C.surfaceᶜ) q,
        L₀.toFun y hy₀ q = (Piece.labelling x₀ C.surfaceᶜ).toFun y hy q := by
  intro C
  have hR := D.range_collar hS
  have hsub : manifoldBoundary 3 M \ {y ∈ range D.slab | D.level y = 0} ⊆ C.surfaceᶜ := by
    rintro y ⟨-, hy⟩ (hyS : y ∈ S)
    have e : D.slab (⟨y, hyS⟩, ⟨0, by norm_num⟩) = y := D.slab_zero ⟨y, hyS⟩
    exact hy ⟨e ▸ mem_range_self _, by rw [← e, D.level_slab]⟩
  refine ⟨(C.endLabelling x₀ (neg_ne_zero.2 one_ne_zero)).restrict hR.ge,
    (C.endLabelling x₀ one_ne_zero).restrict hR.ge, (Piece.labelling x₀ _).restrict hsub,
    fun y hy₀ hy h q => (D.endLabelling_of_level (a := -1) (by norm_num) (hsub hy₀)
      (hR.ge hy) (by linarith) q).symm,
    fun y hy₀ hy h q => (D.endLabelling_of_level (a := 1) (by norm_num) (hsub hy₀)
      (hR.ge hy) (by linarith) q).symm,
    fun y hy q => ⟨C.adj_ends hloc (C.collarLabelling.toFun y (hR.ge hy) q),
      C.collarLabelling.toFun y (hR.ge hy) q, rfl, rfl⟩,
    fun y hy hy' q => ?_,
    fun y hy₀ hy q => rfl⟩
  have h : C.collarLabelling.toFun y (hR.ge hy) q = Piece.of hy' q :=
    C.edgeAt_of_mem (C.isOpenEmbedding.injective
      ((C.collar_coord _).trans (C.collar_zero ⟨y, hy'⟩).symm)) _ q
  exact Prod.ext (congrArg C.minus h.symm) (congrArg C.plus h.symm)

end Canon.CutFrame

end
