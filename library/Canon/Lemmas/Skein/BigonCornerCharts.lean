/-
The two charts at the punctures of the half-plane without the origin.
-/
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.HalfPlaneJacobian
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.PuncturedInversion
import Canon.Lemmas.Skein.PuncturedStateSum
import Canon.Lemmas.Skein.TwoPunctures

/-!
# The two corner charts of the bigon

The coordinatewise arctangent is a chart at the origin of the half-plane without the origin and
the inversion one at infinity.  These statements do not mention boundary diagrams, so that they
can be used about any definition of them.

## Main definitions and statements

* `Skein.BigonCorners.chart`: the two charts; `Skein.BigonCorners.isOrientedCorner_chart`,
  `Skein.BigonCorners.disjoint_chart_sector`, `Skein.BigonCorners.injective_edgeAfter`,
  `Skein.BigonCorners.edgeAfter_eq`, `Skein.BigonCorners.iUnion_edgeAfter`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.BigonCorners

open PuncturedHalfPlane

/-- The arctangent of a nonzero number is smaller in absolute value. -/
theorem sq_arctan_lt_sq {t : ℝ} (ht : t ≠ 0) : Real.arctan t ^ 2 < t ^ 2 := by
  have key : ∀ s : ℝ, 0 < s → Real.arctan s < s := fun s hs => by
    have := Real.lt_tan (Real.arctan_pos.2 hs) (Real.arctan_lt_pi_div_two s)
    rwa [Real.tan_arctan] at this
  rcases lt_or_gt_of_ne ht with h | h
  · have h1 := key (-t) (by linarith)
    rw [Real.arctan_neg] at h1
    have h2 : Real.arctan t < 0 := by
      have := Real.arctan_strictMono h
      rwa [Real.arctan_zero] at this
    nlinarith
  · have := key t h
    have := Real.arctan_pos.2 h
    nlinarith

/-- The coordinatewise arctangent of the half-plane, a bounded picture of it. -/
def shrink (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (Real.arctan (x.val 0)) (Real.arctan (x.val 1)) (Real.arctan_nonneg.2 x.2)

/-- The coordinatewise arctangent is injective. -/
theorem shrink_injective : Function.Injective shrink := fun x y h => by
  have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) h
  have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) h
  simp only [shrink, pt_val_zero, pt_val_one, Real.arctan_inj] at h0 h1
  exact ext_val h0 h1

/-- The coordinatewise arctangent sends no point but the origin to the origin. -/
theorem shrink_ne_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : shrink x ≠ 0 := by
  rcases val_ne_zero_of_ne hx with h | h
  · exact ne_zero_of_val (Or.inl (by simpa [shrink, Real.arctan_eq_zero_iff] using h))
  · exact ne_zero_of_val (Or.inr (by simpa [shrink, Real.arctan_eq_zero_iff] using h))

/-- The coordinatewise arctangent is smooth. -/
theorem contMDiff_shrink : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ shrink := by
  refine contMDiff_halfPlane_of_val ?_
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[Real.arctan (v 0), Real.arctan (v 1)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Real.contDiff_arctan.comp (contDiff_piLp_apply 2)
    · exact Real.contDiff_arctan.comp (contDiff_piLp_apply 2)
  exact h.comp_contMDiff (ModelWithCorners.contMDiff (𝓡∂ 2))

/-- The coordinatewise arctangent preserves the orientation. -/
theorem preservesAt_shrink (x : EuclideanHalfSpace 2) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation shrink x := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => Real.arctan (v i))
      ((1 / (1 + x.val i ^ 2)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x.val := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.arctan
  refine (preservesAt_halfPlane_of_hasFDerivAt
    (Q := fun v => !₂[Real.arctan (v 0), Real.arctan (v 1)]) (G := shrink) (fun _ => rfl) x
    (h 0) (h 1) ?_).2
  simp
  positivity

/-- The chart at the origin: the coordinatewise arctangent. -/
def near (x : EuclideanHalfSpace 2) : puncturedHalfPlane :=
  incl (shrink x)

/-- The value of the chart at the origin. -/
theorem coe_near {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (near x : EuclideanHalfSpace 2) = shrink x :=
  coe_incl (shrink_ne_zero hx)

/-- The coordinatewise arctangent is a chart at the origin. -/
theorem isOrientedCorner_near :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) near := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hs := contMDiff_shrink
  have hne : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → shrink x ≠ 0 := fun x hx =>
    shrink_ne_zero hx
  have hbd : ∀ x : EuclideanHalfSpace 2, x ≠ 0 →
      (near x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0) := fun x hx => by
    rw [near, incl_mem_boundary_iff (hne x hx)]
    simp [shrink, Real.arctan_eq_zero_iff]
  refine ⟨contMDiffOn_incl.comp hs.contMDiffOn fun x hx => hne x hx, fun x hx => ?_, ?_, hbd, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (preservesAt_incl halfPlaneOrientation (hne x hx))
      (preservesAt_shrink x)
      (((contMDiffOn_incl _ (hne x hx)).contMDiffAt
        (isOpen_compl_zero.mem_nhds (hne x hx))).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  · have : CompactSpace standardHalfDisc :=
      isCompact_iff_compactSpace.1 TwoPunctures.isCompact_standardHalfDisc
    have hsh : Topology.IsEmbedding (standardHalfDisc.domRestrict shrink) :=
      ((hs.continuous.comp continuous_subtype_val).isClosedEmbedding
        (shrink_injective.comp Subtype.val_injective)).isEmbedding
    have hval : (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ∘
        (standardHalfDisc \ {0}).domRestrict near = shrink ∘ Subtype.val :=
      funext fun x => coe_near x.2.2
    have hcont : Continuous ((standardHalfDisc \ {0}).domRestrict near) := by
      refine continuous_induced_rng.2 ?_
      rw [hval]
      exact hs.continuous.comp continuous_subtype_val
    refine ⟨Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_, ?_⟩
    · rw [hval]
      exact hsh.comp (Topology.IsEmbedding.inclusion sdiff_subset)
    · have hr : range ((standardHalfDisc \ {0}).domRestrict near) =
          (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ⁻¹'
            (shrink '' standardHalfDisc) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, x.2.1, (coe_near x.2.2).symm⟩
        · rintro ⟨x, hx, hxy⟩
          have hx0 : x ≠ 0 := by
            rintro rfl
            refine y.2 (hxy.symm.trans ?_)
            have hv : ∀ i, (0 : EuclideanHalfSpace 2).val i = 0 := fun i => rfl
            exact ext_val (by simp [shrink, hv]) (by simp [shrink, hv])
          exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((coe_near hx0).trans hxy)⟩
      rw [hr]
      exact (TwoPunctures.isCompact_standardHalfDisc.image hs.continuous).isClosed.preimage
        continuous_subtype_val
  · rintro ⟨ψ', hψ', he⟩
    have hmem : ∀ b : ℝ, b ^ 2 = 1 → near (bd b) ∈ near '' cornerCurve := by
      intro b hb
      refine mem_image_of_mem near ?_
      change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
      simp only [bd, pt_val_zero, pt_val_one, hb]
      norm_num
    refine PuncturedBoundary.image_ne_of_mul_neg hψ'.1.continuous hψ'.2.2.2 cornerCurve (hmem 1 (by norm_num))
      (hmem (-1) (by norm_num)) ?_ ?_ ?_ he
    · rw [coe_near (bd_ne_zero one_ne_zero)]
      simp [shrink, bd]
    · rw [coe_near (bd_ne_zero (by norm_num))]
      simp [shrink, bd]
    · rw [coe_near (bd_ne_zero one_ne_zero), coe_near (bd_ne_zero (by norm_num))]
      simp only [shrink, bd, pt_val_one, Real.arctan_neg]
      have := Real.arctan_pos.2 one_pos
      nlinarith

/-- The two charts of the bigon: the inversion, at infinity, and the arctangent, at the origin. -/
def chart : Fin 2 → EuclideanHalfSpace 2 → puncturedHalfPlane :=
  ![incl ∘ PuncturedInversion.inv, near]

/-- Both charts are charts at boundary punctures. -/
theorem isOrientedCorner_chart (j : Fin 2) :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (chart j) := by
  fin_cases j
  · exact PuncturedInversion.isOrientedCorner_incl_comp_inv
  · exact isOrientedCorner_near

/-- The sector lies in the unit disc. -/
theorem sq_add_sq_le_one {x : EuclideanHalfSpace 2}
    (hx : x ≠ 0 ∧ 4 * x.val 0 ≤ 1 - x.val 1 ^ 2) :
    x.val 0 ^ 2 + x.val 1 ^ 2 ≤ 1 := by
  have h0 : 0 ≤ x.val 0 := x.2
  have h1 := hx.2
  nlinarith [sq_nonneg (x.val 1)]

/-- The two sectors are disjoint. -/
theorem disjoint_chart_sector : Pairwise fun i j : Fin 2 =>
    Disjoint (chart i '' {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ 4 * x.val 0 ≤ 1 - x.val 1 ^ 2}) (chart j '' {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ 4 * x.val 0 ≤ 1 - x.val 1 ^ 2}) := by
  have key : Disjoint ((incl ∘ PuncturedInversion.inv) '' {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ 4 * x.val 0 ≤ 1 - x.val 1 ^ 2})
      (near '' {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ 4 * x.val 0 ≤ 1 - x.val 1 ^ 2}) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have e' : shrink y = PuncturedInversion.inv x := by
      have := congrArg (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) e
      rwa [coe_near hy.1, Function.comp_apply,
        coe_incl (PuncturedInversion.inv_ne_zero hx.1)] at this
    have e0 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) e'
    have e1 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) e'
    simp only [shrink, pt_val_zero, pt_val_one,
      PuncturedInversion.inv_val_zero, PuncturedInversion.inv_val_one] at e0 e1
    have hp := PuncturedInversion.sq_add_sq_pos hx.1
    have hinv : Real.arctan (y.val 0) ^ 2 + Real.arctan (y.val 1) ^ 2 =
        1 / (x.val 0 ^ 2 + x.val 1 ^ 2) := by
      rw [e0, e1]
      field_simp
    have hge : 1 ≤ 1 / (x.val 0 ^ 2 + x.val 1 ^ 2) :=
      (one_le_div hp).2 (sq_add_sq_le_one hx)
    have hlt : Real.arctan (y.val 0) ^ 2 + Real.arctan (y.val 1) ^ 2 <
        y.val 0 ^ 2 + y.val 1 ^ 2 := by
      have hle : ∀ t : ℝ, Real.arctan t ^ 2 ≤ t ^ 2 := fun t => by
        by_cases h : t = 0
        · simp [h]
        · exact (sq_arctan_lt_sq h).le
      rcases val_ne_zero_of_ne hy.1 with h | h
      · exact add_lt_add_of_lt_of_le (sq_arctan_lt_sq h) (hle _)
      · exact add_lt_add_of_le_of_lt (hle _) (sq_arctan_lt_sq h)
    linarith [sq_add_sq_le_one hy]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key
  · exact key.symm
  · exact absurd rfl hij

/-- The second coordinates of the four end points. -/
theorem chart_val_one :
    (chart 0 ⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2).val 1 = 1 ∧
      (chart 0 ⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2).val 1 = -1 ∧
      (chart 1 ⟨!₂[0, -1], by simp⟩ : EuclideanHalfSpace 2).val 1 = -Real.arctan 1 ∧
      (chart 1 ⟨!₂[0, 1], by simp⟩ : EuclideanHalfSpace 2).val 1 = Real.arctan 1 := by
  have e : ∀ b : ℝ, (⟨!₂[0, b], by simp⟩ : EuclideanHalfSpace 2) = bd b := fun b =>
    ext_val (by simp [bd]) (by simp [bd])
  have h : ∀ b : ℝ, b ≠ 0 → (chart 0 (bd b) : EuclideanHalfSpace 2).val 1 = -1 / b ∧
      (chart 1 (bd b) : EuclideanHalfSpace 2).val 1 = Real.arctan b := fun b hb => by
    refine ⟨?_, ?_⟩
    · change (incl (PuncturedInversion.inv (bd b)) : EuclideanHalfSpace 2).val 1 = _
      rw [coe_incl (PuncturedInversion.inv_ne_zero (bd_ne_zero hb)), PuncturedInversion.inv_bd hb]
      simp [bd]
    · change (near (bd b) : EuclideanHalfSpace 2).val 1 = _
      rw [coe_near (bd_ne_zero hb)]
      simp [shrink, bd]
  simp only [e, (h (-1) (by norm_num)).1, (h 1 one_ne_zero).1, (h (-1) (by norm_num)).2,
    (h 1 one_ne_zero).2, Real.arctan_neg]
  norm_num

/-- The end points lie on the boundary. -/
theorem chart_mem_boundary (j : Fin 2) :
    chart j ⟨!₂[0, -1], by simp⟩ ∈ (𝓡∂ 2).boundary puncturedHalfPlane ∧
      chart j ⟨!₂[0, 1], by simp⟩ ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
  ⟨((isOrientedCorner_chart j).2.2.2.1 _ (ne_zero_of_val (Or.inr (by simp)))).2 (by simp),
    ((isOrientedCorner_chart j).2.2.2.1 _ (ne_zero_of_val (Or.inr (by simp)))).2 (by simp)⟩

/-- The edge that leaves a puncture of the bigon: the boundary component of the image of
`(0, -1)`. -/
abbrev edgeAfter (j : Fin 2) : Set puncturedHalfPlane :=
  connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (chart j ⟨!₂[0, -1], by simp⟩)

/-- The edge that arrives at a puncture of the bigon: the boundary component of the image of
`(0, 1)`. -/
abbrev edgeBefore (j : Fin 2) : Set puncturedHalfPlane :=
  connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (chart j ⟨!₂[0, 1], by simp⟩)

/-- The edge leaving one of the two punctures arrives at the other. -/
theorem edgeAfter_eq (j : Fin 2) :
    edgeAfter j = edgeBefore (finRotate 2 j) := by
  obtain ⟨h1, h2, h3, h4⟩ := chart_val_one
  have ha := Real.arctan_pos.2 one_pos
  fin_cases j
  · change _ = edgeBefore 1
    rw [edgeAfter, edgeBefore,
      connectedComponentIn_eq_iff (chart_mem_boundary _).1 (chart_mem_boundary _).2]
    change (0 < (chart 0 _ : EuclideanHalfSpace 2).val 1 ↔ _)
    rw [h1, h4]
    exact ⟨fun _ => ha, fun _ => one_pos⟩
  · change _ = edgeBefore 0
    rw [edgeAfter, edgeBefore,
      connectedComponentIn_eq_iff (chart_mem_boundary _).1 (chart_mem_boundary _).2]
    change (0 < (chart 1 _ : EuclideanHalfSpace 2).val 1 ↔ _)
    rw [h2, h3]
    constructor <;> intro h <;> linarith

/-- The two edges that leave the two punctures are different. -/
theorem injective_edgeAfter : Function.Injective fun j => edgeAfter j := by
  obtain ⟨h1, -, h3, -⟩ := chart_val_one
  have ha := Real.arctan_pos.2 one_pos
  have key : edgeAfter 0 ≠ edgeAfter 1 := fun h => by
    have h' := (connectedComponentIn_eq_iff (chart_mem_boundary _).1 (chart_mem_boundary _).1).1 h
    rw [h1, h3] at h'
    linarith [h'.1 one_pos]
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h key
  · exact absurd h.symm key
  · rfl

/-- The two edges make up the whole boundary. -/
theorem iUnion_edgeAfter :
    ⋃ j, edgeAfter j = (𝓡∂ 2).boundary puncturedHalfPlane := by
  obtain ⟨h1, -, h3, -⟩ := chart_val_one
  have ha := Real.arctan_pos.2 one_pos
  refine Subset.antisymm (iUnion_subset fun j => connectedComponentIn_subset _ _) fun x hx => ?_
  by_cases hp : 0 < (x : EuclideanHalfSpace 2).val 1
  · refine mem_iUnion.2 ⟨0, ?_⟩
    rw [edgeAfter, (connectedComponentIn_eq_iff (chart_mem_boundary 0).1 hx).2
      (by rw [h1]; exact ⟨fun _ => hp, fun _ => one_pos⟩)]
    exact mem_connectedComponentIn hx
  · refine mem_iUnion.2 ⟨1, ?_⟩
    rw [edgeAfter, (connectedComponentIn_eq_iff (chart_mem_boundary 1).1 hx).2
      (by rw [h3]; exact ⟨fun h => by linarith, fun h => absurd h hp⟩)]
    exact mem_connectedComponentIn hx

end Skein.BigonCorners
