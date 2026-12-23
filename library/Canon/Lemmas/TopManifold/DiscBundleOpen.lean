import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.DiscEmbedding.BoundaryPush
import Canon.TopManifold.FlatDisc

/-!
# Injective maps of a disc times a plane that keep the boundary

A continuous injective map of the product of the closed disc with the plane into a smooth
4-manifold, sending exactly the points over the circle to the boundary, is an open embedding,
hence a flat disc. Near a point its expression in a chart is doubled: outside the disc it is the
reflection of its values at the inverted point, and invariance of domain applies.
-/

open Set Metric Function Filter Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace TopManifold

/-- The plane of the cores and fibres. -/
abbrev FoldPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean space of four dimensions. -/
abbrev FoldSpace : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed unit disc of the plane. -/
abbrev FoldDisc : Type := closedBall (0 : FoldPlane) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The fold of the plane onto the closed disc by inversion in the circle. -/
def foldDisc (x : FoldPlane) : FoldPlane := if ‖x‖ ≤ 1 then x else (‖x‖ ^ 2)⁻¹ • x

theorem norm_foldDisc_le (x : FoldPlane) : ‖foldDisc x‖ ≤ 1 := by
  unfold foldDisc
  split_ifs with h
  · exact h
  · push Not at h
    have h0 : 0 < ‖x‖ := one_pos.trans h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith

theorem norm_foldDisc_lt {x : FoldPlane} (h : 1 < ‖x‖) : ‖foldDisc x‖ < 1 := by
  rw [foldDisc, if_neg (not_le.2 h)]
  have h0 : 0 < ‖x‖ := one_pos.trans h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity), mul_one]
  nlinarith

theorem continuous_foldDisc : Continuous foldDisc := by
  refine continuous_if_le continuous_norm continuous_const continuousOn_id ?_ fun x hx => ?_
  · refine ((continuousOn_id.norm.pow 2).inv₀ fun x hx => ?_).smul continuousOn_id
    have : (1 : ℝ) ≤ ‖x‖ := hx
    exact pow_ne_zero _ (by simp only [id_eq]; linarith)
  · simp [hx]

theorem eq_of_foldDisc_eq {x y : FoldPlane} (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
    (h : foldDisc x = foldDisc y) : x = y := by
  rw [foldDisc, foldDisc, if_neg (not_le.2 hx), if_neg (not_le.2 hy)] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  have hxy : ‖x‖ = ‖y‖ := by
    field_simp at hn
    exact hn.symm
  rw [hxy] at h
  exact (smul_right_inj (inv_ne_zero (pow_ne_zero _ (by linarith)))).1 h

/-- The fold of `FoldPlane × FoldPlane` onto the product of the disc and the plane. -/
def foldBundle (p : FoldPlane × FoldPlane) : FoldDisc × FoldPlane :=
  (⟨foldDisc p.1, mem_closedBall_zero_iff.2 (norm_foldDisc_le p.1)⟩, p.2)

theorem continuous_foldBundle : Continuous foldBundle :=
  ((continuous_foldDisc.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem foldBundle_coe (p : FoldDisc × FoldPlane) :
    foldBundle ((p.1 : FoldPlane), p.2) = p :=
  Prod.ext (Subtype.ext (if_pos (mem_closedBall_zero_iff.1 p.1.2))) rfl

/-- The reflection in the hyperplane bounding the half space. -/
def flipZeroth (y : FoldSpace) : FoldSpace :=
  y - (2 * y 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

theorem flipZeroth_zeroth (y : FoldSpace) : flipZeroth y 0 = -y 0 := by
  simp [flipZeroth]
  ring

theorem flipZeroth_flipZeroth (y : FoldSpace) : flipZeroth (flipZeroth y) = y := by
  conv_lhs => rw [flipZeroth, flipZeroth_zeroth, flipZeroth]
  module

theorem flipZeroth_of_zero {y : FoldSpace} (h : y 0 = 0) : flipZeroth y = y := by
  simp [flipZeroth, h]

theorem continuous_flipZeroth : Continuous flipZeroth := by
  unfold flipZeroth
  fun_prop

open scoped Classical in
/-- A continuous injective map of `D × ℝ²` into a smooth 4-manifold with boundary which sends
exactly the points over the circle to the boundary is a flat disc. -/
theorem isFlatDiscEmbedding_of_injective {e : FoldDisc × FoldPlane → M} (hc : Continuous e)
    (hi : Injective e) (hb : ∀ p, e p ∈ (𝓡∂ 4).boundary M ↔ ‖(p.1 : FoldPlane)‖ = 1) : IsFlatDiscEmbedding e := by
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun V hV => ?_, hb⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p₀, hp₀, rfl⟩
  set ψ := extChartAt (𝓡∂ 4) (e p₀) with hψ
  set W : Set (FoldPlane × FoldPlane) := foldBundle ⁻¹' (V ∩ e ⁻¹' ψ.source) with hW
  have hWo : IsOpen W :=
    (hV.inter ((isOpen_extChartAt_source (e p₀)).preimage hc)).preimage continuous_foldBundle
  set H : FoldPlane × FoldPlane → FoldSpace := fun p =>
    if ‖p.1‖ ≤ 1 then ψ (e (foldBundle p)) else flipZeroth (ψ (e (foldBundle p))) with hH
  have hnn : ∀ q : FoldDisc × FoldPlane, e q ∈ ψ.source → 0 ≤ ψ (e q) 0 :=
      fun q _ => by
    have h : ψ (e q) ∈ range (𝓡∂ 4) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace, mem_ofPred] at h
  have hzero : ∀ q : FoldDisc × FoldPlane, e q ∈ ψ.source →
      (ψ (e q) 0 = 0 ↔ ‖(q.1 : FoldPlane)‖ = 1) :=
    fun q hq => (DiscEmbedding.mem_boundary_iff_extChartAt_eq_zero hq).symm.trans (hb q)
  have hGc : ContinuousOn (fun p => ψ (e (foldBundle p))) W :=
    (continuousOn_extChartAt (e p₀)).comp (hc.comp continuous_foldBundle).continuousOn
      fun p hp => hp.2
  have hHc : ContinuousOn H W := by
    refine ContinuousOn.if (fun p hp => ?_) (hGc.mono inter_subset_left)
      ((continuous_flipZeroth.comp_continuousOn hGc).mono inter_subset_left)
    have hp1 : ‖p.1‖ = 1 := frontier_le_subset_eq continuous_fst.norm continuous_const hp.2
    refine (flipZeroth_of_zero ((hzero _ hp.1.2).2 ?_)).symm
    show ‖foldDisc p.1‖ = 1
    rw [foldDisc, if_pos hp1.le, hp1]
  have hneg : ∀ p ∈ W, 1 < ‖p.1‖ → H p 0 < 0 := fun p hp h1 => by
    simp only [hH, if_neg (not_le.2 h1), flipZeroth_zeroth]
    exact neg_lt_zero.2 (lt_of_le_of_ne (hnn _ hp.2) fun h0 =>
      (norm_foldDisc_lt h1).ne ((hzero _ hp.2).1 h0.symm))
  have hpos : ∀ p ∈ W, ‖p.1‖ ≤ 1 → H p = ψ (e (foldBundle p)) ∧ 0 ≤ H p 0 := fun p hp h1 => by
    simp only [hH, if_pos h1]
    exact ⟨trivial, hnn _ hp.2⟩
  have hinj : InjOn H W := by
    intro p hp q hq he
    have key : foldBundle p = foldBundle q → ((‖p.1‖ ≤ 1 ↔ ‖q.1‖ ≤ 1)) → p = q := by
      intro hf hiff
      refine Prod.ext ?_ (congrArg Prod.snd hf :)
      have h1 : foldDisc p.1 = foldDisc q.1 := congrArg
        (fun r : FoldDisc × FoldPlane => (r.1 : FoldPlane)) hf
      by_cases hp1 : ‖p.1‖ ≤ 1
      · rw [foldDisc, foldDisc, if_pos hp1, if_pos (hiff.1 hp1)] at h1
        exact h1
      · exact eq_of_foldDisc_eq (not_le.1 hp1) (not_le.1 (mt hiff.2 hp1)) h1
    by_cases hp1 : ‖p.1‖ ≤ 1 <;> by_cases hq1 : ‖q.1‖ ≤ 1
    · rw [(hpos p hp hp1).1, (hpos q hq hq1).1] at he
      exact key (hi (ψ.injOn hp.2 hq.2 he)) (iff_of_true hp1 hq1)
    · exact absurd (he ▸ (hpos p hp hp1).2) (not_le.2 (hneg q hq (not_le.1 hq1)))
    · exact absurd (he.symm ▸ (hpos q hq hq1).2) (not_le.2 (hneg p hp (not_le.1 hp1)))
    · simp only [hH, if_neg hp1, if_neg hq1] at he
      have he' := congrArg flipZeroth he
      rw [flipZeroth_flipZeroth, flipZeroth_flipZeroth] at he'
      exact key (hi (ψ.injOn hp.2 hq.2 he')) (iff_of_false hp1 hq1)
  have hopen : IsOpen (H '' W) := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp) hWo hHc hinj
  have hmem : ψ (e p₀) ∈ H '' W := by
    refine ⟨((p₀.1 : FoldPlane), p₀.2), ?_, ?_⟩
    · rw [hW, mem_preimage, foldBundle_coe]
      exact ⟨hp₀, mem_extChartAt_source (e p₀)⟩
    · simp only [hH, foldBundle_coe, if_pos (mem_closedBall_zero_iff.1 p₀.1.2)]
  refine mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := 𝓡∂ 4) (e p₀))
    ((continuousAt_extChartAt (I := 𝓡∂ 4) (e p₀)).preimage_mem_nhds (hopen.mem_nhds hmem))) ?_
  rintro y ⟨hy, ⟨p, hp, hpy⟩⟩
  have hy0 : 0 ≤ ψ y 0 := by
    have h : ψ y ∈ range (𝓡∂ 4) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace, mem_ofPred] at h
  have hp1 : ‖p.1‖ ≤ 1 := le_of_not_gt fun h => (hneg p hp h).not_ge (hpy ▸ hy0)
  rw [(hpos p hp hp1).1] at hpy
  exact ⟨foldBundle p, hp.1, ψ.injOn hp.2 hy hpy⟩

end TopManifold
