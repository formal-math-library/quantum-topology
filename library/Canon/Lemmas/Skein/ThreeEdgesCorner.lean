/-
The half-plane without two boundary points: the chart at the boundary puncture `(0, 0)`, the
stated arcs around it, and which of their classes are classes of bad arcs.
-/
import Canon.Lemmas.Skein.ThreeEdges
import Canon.Lemmas.Skein.CornerOrder
import Canon.Lemmas.Skein.EdgeStateSum

/-!
# The arcs around a puncture of a surface with three boundary edges

The closed half-plane `{x₀ ≥ 0}` without the boundary points `(0, 0)` and `(0, 3)` has three
boundary edges and three boundary punctures: the two points and the point at infinity.  The
boundary runs in the direction of decreasing `x₁`, so at the puncture `(0, 0)` the edge `x₁ < 0`
leaves and the edge `0 < x₁ < 3` arrives.

The map `(x₀, x₁) ↦ (x₀, arctan x₁)` is an orientation-preserving chart at the puncture `(0, 0)`,
and the image of the standard corner arc is a stated arc around this puncture.  Its class in the
stated skein module is the class of a bad arc only for the states `-` on the leaving edge and
`+` on the arriving edge: a bad arc with the same class has the same state sums over the three
edges, and no orientation-preserving chart at a puncture has its leaving side on the middle edge
and its arriving side on the edge `x₁ < 0`.

## Main definitions and statements

* `Skein.HalfPlaneOpens.val_one_lt_of_boundaryPrecedes`: the boundary of an open part of the
  half-plane runs in the direction of decreasing second coordinate.
* `Skein.IsOrientedCorner.exists_pos_forall_notMem`: a chart at a boundary puncture sends the
  points near the origin out of every compact set.
* `Skein.isCornerArc_arcTangle_arch`: the ribbon over the image of the arc of parabola under a
  chart at a puncture is a corner arc; `Skein.stateSum_arcTangle`: the state sums of a ribbon
  over an arc.
* `Skein.HalfPlaneOpens.isOrientedCorner_toOpens_squash`,
  `Skein.HalfPlaneOpens.isTangleParam_squash_arch`: the chart `(x₀, x₁) ↦ (x₀, a + arctan x₁)` at
  a boundary point `(0, a)` that an open part of the half-plane misses, and the arc around it.
* `Skein.StatedTangle.IsBadArc.exists_stateSum_eq`: the state sums of a bad arc.
* `Skein.ThreeEdges.cornerChart`, `Skein.ThreeEdges.originArc μ ν`: the chart at the puncture
  `(0, 0)` and the arc around it, with the state `μ` over the leaving edge and the state `ν` over
  the arriving edge; `Skein.ThreeEdges.isCornerArc_originArc`: it is a corner arc.
* `Skein.ThreeEdges.mk_originArc_ne_zero`: its class is not zero.
* `Skein.ThreeEdges.not_isOrientedCorner_of_val_one`: no chart at a puncture runs from the
  middle edge to the edge `x₁ < 0`.
* `Skein.ThreeEdges.mk_originArc_ne_mk_of_isBadArc`: the class of the arc is not the class of a
  bad arc unless its states are `-`, `+`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The direction of the boundary of an open part of the half-plane -/

namespace HalfPlaneOpens

variable {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}

/-- An orientation-preserving chart of an open part of the half-plane at a boundary point is,
followed by the inclusion, such a chart of the closed half-plane. -/
theorem isOrientedHalfDisc_val_comp {ψ : EuclideanHalfSpace 2 → U}
    (hψ : IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens U) ψ) :
    IsOrientedHalfDisc halfPlaneOrientation (Subtype.val ∘ ψ) := by
  refine ⟨contMDiff_subtype_val.comp hψ.1, fun x => ?_,
    fun x hx y hy h => hψ.2.2.1 hx hy (Subtype.ext h), fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation U (ψ x))
      (hψ.2.1 x) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hψ.1.mdifferentiableAt (by simp))
  · change (ψ x : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0
    rw [Surface.HalfSpace.mem_boundary_iff, ← mem_boundary_opens_iff, hψ.2.2.2 x]

/-- The boundary of an open part of the half-plane runs in the direction of decreasing second
coordinate: if the boundary point `v` comes before the boundary point `w`, then the second
coordinate of `w` is smaller than that of `v`. -/
theorem val_one_lt_of_boundaryPrecedes {v w : U}
    (h : BoundaryPrecedes (halfPlaneOrientation.restrictOpens U) v w) :
    (w : EuclideanHalfSpace 2).val 1 < (v : EuclideanHalfSpace 2).val 1 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hyx, rfl, rfl⟩ := h
  exact Skein.HalfPlaneBoundary.snd_lt_snd_of_isOrientedHalfDisc
    (isOrientedHalfDisc_val_comp hψ) hx hy hyx

end HalfPlaneOpens

/-! ### A point that tends to a puncture leaves every compact set -/

section Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

open PuncturedHalfPlane in
/-- **A chart at a boundary puncture leaves every compact set.**  For an orientation-preserving
chart `ψ` of a surface at a boundary puncture and a compact part `K` of the surface, the points
of a small punctured square around the origin of the half-plane are not sent into `K`. -/
theorem IsOrientedCorner.exists_pos_forall_notMem {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) {K : Set S} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → ψ x ∉ K := by
  have hT2 : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hP := (hψ.2.2.1.isCompact_preimage hK).image continuous_subtype_val
  set P : Set (EuclideanHalfSpace 2) := Subtype.val ''
    ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K) with hPdef
  have hQ : IsCompact (insert (bd 3) P) := hP.insert _
  have hm : Continuous fun x : EuclideanHalfSpace 2 => max (x.1 0) |x.1 1| :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).max
      continuous_val_one.abs
  obtain ⟨x₀, hx₀, hmin⟩ := hQ.exists_isMinOn (insert_nonempty _ _) hm.continuousOn
  have hx₀ne : x₀ ≠ 0 := by
    rcases hx₀ with rfl | ⟨y, -, rfl⟩
    · exact ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; norm_num))
    · exact y.2.2
  have h3 : max (x₀.1 0) |x₀.1 1| ≤ 3 := by
    have h : max (x₀.1 0) |x₀.1 1| ≤ max ((bd 3).val 0) |(bd 3).val 1| :=
      hmin (mem_insert (bd 3) P)
    rw [bd, pt_val_zero, pt_val_one] at h
    exact h.trans (by norm_num)
  refine ⟨max (x₀.1 0) |x₀.1 1|, ?_, fun x hx h0 h1 hxK => ?_⟩
  · rcases val_ne_zero_of_ne hx₀ne with h | h
    · exact lt_max_of_lt_left (lt_of_le_of_ne x₀.2 (Ne.symm h))
    · exact lt_max_of_lt_right (abs_pos.2 h)
  · have hxD : x ∈ standardHalfDisc \ {0} := by
      refine ⟨fun k => ?_, hx⟩
      fin_cases k
      · change |x.1 0| ≤ 3
        rw [abs_of_nonneg x.2]
        exact (h0.trans_le h3).le
      · exact (h1.trans_le h3).le
    have hxP : x ∈ P := ⟨⟨x, hxD⟩, hxK, rfl⟩
    have h := hmin (mem_insert_of_mem (bd 3) hxP)
    exact absurd (lt_of_le_of_lt h (max_lt h0 h1)) (lt_irrefl _)

end Escape

/-! ### The image of the standard corner arc under a chart -/

section CornerImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*}
  {ψ : EuclideanHalfSpace 2 → S}

open PuncturedHalfPlane

/-- The bands of the vertical ribbon of half-width `1/4` over the image under `ψ` of the arc of
parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights going from `0` to `1`: the image of the
standard corner arc under `ψ`, heights being kept. -/
theorem arcTangle_arch_bands
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (μ ν : L) : (arcTangle h μ ν).1.1 = Prod.map ψ id '' cornerArc := by
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨(arch (fun t => 2 * t - 1) t, p.2), ⟨?_, ?_⟩, Prod.ext e.symm rfl⟩
    · change 4 * (arch (fun t => 2 * t - 1) t).val 0 =
        1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
      rw [arch_val_zero, arch_val_one, max_eq_left h0]
      ring
    · change |p.2 - (1 + (arch (fun t => 2 * t - 1) t).val 1) / 2| ≤ 1 / 4
      rw [arch_val_one]
      have e2 : (1 + (2 * t - 1)) / 2 = t := by ring
      rw [e2]
      exact hp
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    have hx : 0 ≤ q.1.1 0 := q.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : q.1.1 1 * q.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (q.1.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h0 : 0 ≤ (q.1.1 1 + 1) / 2 * (1 - (q.1.1 1 + 1) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    have hq : q.1 = arch (fun t => 2 * t - 1) ((q.1.1 1 + 1) / 2) := by
      refine ext_val ?_ ?_
      · rw [arch_val_zero, max_eq_left h0]
        linarith
      · rw [arch_val_one]
        ring
    refine ⟨(q.1.1 1 + 1) / 2, ht, ?_, ?_⟩
    · change ψ q.1 = ψ (arch (fun t => 2 * t - 1) ((q.1.1 1 + 1) / 2))
      rw [← hq]
    · have e2 : (q.1.1 1 + 1) / 2 = (1 + q.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the vertical ribbon over the image under `ψ` of the arc of parabola: the image
of the lower end of the standard corner arc has the label `μ`, and the image of its higher end
has the label `ν`. -/
theorem arcTangle_arch_ends
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (μ ν : L) :
    (arcTangle h μ ν).1.2 = addEnds (fun _ => ∅) (Prod.map ψ id '' cornerStart)
      (Prod.map ψ id '' cornerEnd) μ ν := by
  have a0 : (arch (fun t => 2 * t - 1) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 2 * t - 1) 0).val 1 = -1 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 2 * t - 1) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 2 * t - 1) 1).val 1 = 1 := by
    rw [arch_val_one]
    norm_num
  funext l
  ext p
  rw [mem_arcTangle_ends]
  simp only [addEnds, mem_union, mem_empty_iff_false, false_or, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨(arch (fun t => 2 * t - 1) 0, 0 + 1 / 4 * s), ⟨a0, a1, ?_⟩, rfl⟩, hl⟩
      change |0 + 1 / 4 * s| ≤ 1 / 4
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨(arch (fun t => 2 * t - 1) 1, 1 + 1 / 4 * s), ⟨b0, b1, ?_⟩, rfl⟩, hl⟩
      change |1 + 1 / 4 * s - 1| ≤ 1 / 4
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩ | ⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * q.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 0 := ext_val (h0.trans a0.symm) (h1.trans a1.symm)
      refine Prod.ext ?_ ?_
      · change ψ (arch (fun t => 2 * t - 1) 0) = ψ q.1
        rw [hq]
      · change 0 + 1 / 4 * (4 * q.2) = q.2
        ring
    · rw [abs_le] at h2
      refine ⟨4 * (q.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 1 := ext_val (h0.trans b0.symm) (h1.trans b1.symm)
      refine Prod.ext ?_ ?_
      · change ψ (arch (fun t => 2 * t - 1) 1) = ψ q.1
        rw [hq]
      · change 1 + 1 / 4 * (4 * (q.2 - 1)) = q.2
        ring

/-- **The ribbon over the image of the arc of parabola under a chart at a puncture is a corner
arc**, with the label `μ` on its end on the boundary edge that leaves the puncture and the label
`ν` on its end on the edge that arrives at it. -/
theorem isCornerArc_arcTangle_arch [IsManifold I ∞ S] {o : Manifold.Orientation I S}
    (hψ : IsOrientedCorner o ψ)
    (h : IsTangleParam I (I.boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (μ ν : L) : (arcTangle h μ ν).IsCornerArc o μ ν :=
  ⟨ψ, id, hψ, ⟨contDiff_id, fun x => by simp⟩, arcTangle_arch_bands h μ ν,
    arcTangle_arch_ends h μ ν⟩

open Classical in
/-- **The state sums of a ribbon over an arc**: each of its two ends contributes its state when
it lies over the set. -/
theorem stateSum_arcTangle [T2Space S] {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (μ ν : ℤˣ)
    (C : Set S) :
    (arcTangle h μ ν).stateSum C =
      (if (a (0, 0)).1 ∈ C then ((μ : ℤˣ) : ℤ) else 0) +
        (if (a (1, 0)).1 ∈ C then ((ν : ℤˣ) : ℤ) else 0) := by
  rw [(arcTangle h μ ν).stateSum_eq h (σ := fun _ b => bif b then ν else μ) rfl]
  unfold paramStateSum
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, add_comm]
  rfl

end CornerImage

/-! ### The chart at a boundary point that an open part of the half-plane misses -/

namespace HalfPlaneOpens

open PuncturedHalfPlane TwoPunctures

variable {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)} {u₀ : U} {a : ℝ}

/-- A continuous map of the half-plane to an open part `U` of it which sends exactly the
boundary line to the boundary maps the boundary line to one side of a boundary point `(0, c)`
that `U` misses. -/
theorem sub_mul_sub_pos_of_notMem {ψ : EuclideanHalfSpace 2 → U} (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary U ↔ x.val 0 = 0) {c : ℝ} (hcU : bd c ∉ U) (s s' : ℝ) :
    0 < ((ψ (bd s) : EuclideanHalfSpace 2).val 1 - c) *
      ((ψ (bd s') : EuclideanHalfSpace 2).val 1 - c) := by
  have hg : Continuous fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1 - c :=
    (continuous_val_one.comp (continuous_subtype_val.comp (hc.comp continuous_bd))).sub
      continuous_const
  have hne : ∀ s : ℝ, (ψ (bd s) : EuclideanHalfSpace 2).val 1 - c ≠ 0 := by
    intro s h1
    have h0 : (ψ (bd s) : EuclideanHalfSpace 2).val 0 = 0 :=
      (mem_boundary_opens_iff _).1 ((hb (bd s)).2 (by simp [bd]))
    have h2 : (ψ (bd s) : EuclideanHalfSpace 2) = bd c :=
      ext_val (by simpa [bd] using h0) (by simpa [bd] using sub_eq_zero.1 h1)
    exact hcU (h2 ▸ (ψ (bd s)).2)
  have hpre := isPreconnected_range hg
  by_contra hneg
  have hlt : ((ψ (bd s) : EuclideanHalfSpace 2).val 1 - c) *
      ((ψ (bd s') : EuclideanHalfSpace 2).val 1 - c) < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (hne s) (hne s'))
  rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s', rfl⟩ ⟨s, rfl⟩ ⟨h2.le, h1.le⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s, rfl⟩ ⟨s', rfl⟩ ⟨h1.le, h2.le⟩
    exact hne u hu

/-- **The chart at a missing boundary point.**  Let `U` be an open part of the half-plane which
misses the boundary point `(0, a)` and contains the other points `(x₀, a + arctan x₁)`.  Then
the map `(x₀, x₁) ↦ (x₀, a + arctan x₁)` is an orientation-preserving chart of `U` at its
boundary puncture `(0, a)`: the image of the standard curve joins the two sides of the puncture,
so it cuts off no half-disc. -/
theorem isOrientedCorner_toOpens_squash (hU : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → squash a x ∈ U)
    (ha : bd a ∉ U) :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens U) fun x => toOpens U u₀ (squash a x) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hcoe : ∀ x : EuclideanHalfSpace 2, x ≠ 0 →
      (toOpens U u₀ (squash a x) : EuclideanHalfSpace 2) = squash a x :=
    fun x hx => coe_toOpens (hU x hx)
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact contMDiffOn_toOpens.comp (contMDiff_squash a).contMDiffOn fun x hx => hU x hx
  · have hmem := hU x hx
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_toOpens halfPlaneOrientation hmem)
      (preserves_squash a x)
      (((contMDiffOn_toOpens _ hmem).contMDiffAt (U.isOpen.mem_nhds hmem)).mdifferentiableAt
        (by simp))
      ((contMDiff_squash a).mdifferentiableAt (by simp))
  · have hval : (Subtype.val : U → EuclideanHalfSpace 2) ∘
        (standardHalfDisc \ {0}).domRestrict (fun x => toOpens U u₀ (squash a x)) =
          standardHalfDisc.domRestrict (squash a) ∘ Set.inclusion sdiff_subset := by
      funext x
      exact hcoe x x.2.2
    have hcont : Continuous
        ((standardHalfDisc \ {0}).domRestrict fun x => toOpens U u₀ (squash a x)) := by
      refine continuous_induced_rng.2 ?_
      rw [hval]
      exact ((continuous_squash a).comp continuous_subtype_val).comp (continuous_inclusion _)
    have : CompactSpace standardHalfDisc :=
      isCompact_iff_compactSpace.1 isCompact_standardHalfDisc
    have hemb : Topology.IsEmbedding (standardHalfDisc.domRestrict (squash a)) :=
      (((continuous_squash a).comp continuous_subtype_val).isClosedEmbedding
        ((injective_squash a).comp Subtype.val_injective)).isEmbedding
    refine ⟨Topology.IsEmbedding.of_comp hcont continuous_subtype_val ?_, ?_⟩
    · rw [hval]
      exact hemb.comp (Topology.IsEmbedding.inclusion sdiff_subset)
    · have hr : range ((standardHalfDisc \ {0}).domRestrict
          fun x => toOpens U u₀ (squash a x)) =
          (Subtype.val : U → EuclideanHalfSpace 2) ⁻¹' (squash a '' standardHalfDisc) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, x.2.1, (hcoe x x.2.2).symm⟩
        · rintro ⟨x, hx, hxy⟩
          have hx0 : x ≠ 0 := by
            rintro rfl
            rw [squash_zero] at hxy
            exact ha (hxy ▸ y.2)
          exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((hcoe x hx0).trans hxy)⟩
      rw [hr]
      exact (isCompact_standardHalfDisc.image (continuous_squash a)).isClosed.preimage
        continuous_subtype_val
  · rw [mem_boundary_opens_iff, hcoe x hx, squash_val_zero]
  · rintro ⟨ψ', hψ', he⟩
    have hne : ∀ b : ℝ, b ≠ 0 → bd b ≠ 0 := fun b hb =>
      ne_zero_of_val (Or.inr (by simpa [bd] using hb))
    have key : ∀ b : ℝ, b ^ 2 = 1 → ∃ s : ℝ,
        (ψ' (bd s) : EuclideanHalfSpace 2).val 1 - a = Real.arctan b := by
      intro b hb
      have hb0 : b ≠ 0 := fun h => by rw [h] at hb; norm_num at hb
      have hmem : toOpens U u₀ (squash a (bd b)) ∈ ψ' '' cornerCurve := by
        rw [he]
        refine mem_image_of_mem _ ?_
        change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
        simp only [bd, pt_val_zero, pt_val_one, hb]
        norm_num
      obtain ⟨x, -, hx⟩ := hmem
      have hx0 : x.val 0 = 0 := by
        rw [← hψ'.2.2.2 x, hx, mem_boundary_opens_iff, hcoe _ (hne b hb0), squash_val_zero]
        simp [bd]
      refine ⟨x.val 1, ?_⟩
      have hxb : x = bd (x.val 1) := ext_val (by simpa [bd] using hx0) (by simp [bd])
      rw [← hxb, hx, hcoe _ (hne b hb0), squash_val_one]
      simp [bd]
    obtain ⟨s, hs⟩ := key 1 (by norm_num)
    obtain ⟨s', hs'⟩ := key (-1) (by norm_num)
    have hpos := sub_mul_sub_pos_of_notMem hψ'.1.continuous hψ'.2.2.2 ha s s'
    rw [hs, hs', Real.arctan_neg] at hpos
    nlinarith [arctan_one_pos]

/-- The vertical ribbon of half-width `1/4` over the image of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)` under the chart `(x₀, x₁) ↦ (x₀, a + arctan x₁)`, with heights going
from `0` to `1`, is a boundary tangle of the thickened surface `U`. -/
theorem isTangleParam_squash_arch (hU : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → squash a x ∈ U) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary U) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t)))
        (fun t => t) (1 / 4)) := by
  have hcoe : ∀ t : ℝ, (toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t)) :
      EuclideanHalfSpace 2) = squash a (arch (fun t => 2 * t - 1) t) :=
    fun t => coe_toOpens (hU _ (arch_ne_zero t))
  have hv0 : ∀ t ∈ Icc (0 : ℝ) 1, (toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t)) :
      EuclideanHalfSpace 2).val 0 = t * (1 - t) := by
    intro t ht
    rw [hcoe, squash_val_zero, arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
  have hv1 : ∀ t : ℝ, (toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t)) :
      EuclideanHalfSpace 2).val 1 = a + Real.arctan (2 * t - 1) := by
    intro t
    rw [hcoe, squash_val_one, arch_val_one]
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
      (fun t => toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t))) (Icc 0 1) := by
    have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
    intro t ht
    refine contMDiffWithinAt_opens_of_coe ?_
    exact (((contMDiff_squash a).comp_contMDiffOn (contMDiffOn_arch hg)) t ht).congr
      (fun s _ => hcoe s) (hcoe t)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t)) ∈ (𝓡∂ 2).boundary U ↔
        t = 0 ∨ t = 1) := by
    intro t ht
    rw [mem_boundary_opens_iff, hv0 t ht, mul_eq_zero, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  refine isTangleParam_verticalArc _ hsm ?_ contDiffOn_id (by norm_num) ?_ hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => by norm_num)
  · intro t ht
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : U => (y : EuclideanHalfSpace 2).val 1)
        (toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t))) :=
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have h0 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h0' := HasDerivAt.comp (h := fun s : ℝ => 2 * s - 1) t
      (Real.hasDerivAt_arctan (2 * t - 1)) h0
    have h1 : HasDerivAt (fun s : ℝ => a + Real.arctan (2 * s - 1))
        (1 / (1 + (2 * t - 1) ^ 2) * (2 * 1)) t := h0'.const_add a
    have h2 : (fun y : U => (y : EuclideanHalfSpace 2).val 1) ∘
        (fun t => toOpens U u₀ (squash a (arch (fun t => 2 * t - 1) t))) =
          fun s : ℝ => a + Real.arctan (2 * s - 1) := funext hv1
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1 / (1 + (2 * t - 1) ^ 2) * (2 * 1)) hπ
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_
      (by positivity)
    rw [h2]
    exact h1.hasDerivWithinAt
  · intro t _ t' _ e
    have h := congrArg (fun y : U => (y : EuclideanHalfSpace 2).val 1) e
    simp only [hv1] at h
    have h2 := Real.arctan_injective (add_left_cancel h)
    linarith

end HalfPlaneOpens

/-! ### The state sums of a bad arc -/

section BadArcStateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

open PuncturedHalfPlane

/-- A connected set has one connected component. -/
theorem natCard_connectedComponents_of_isConnected {A : Set S} (hA : IsConnected A) :
    Nat.card (ConnectedComponents A) = 1 := by
  have := isConnected_iff_connectedSpace.1 hA
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

open Classical in
/-- The image under `ψ × f` of a vertical segment over the boundary point `(0, b)` of the
half-plane has one connected component over a set that contains `ψ (0, b)` and none over a set
that does not. -/
theorem natCard_connectedComponents_image_segment (ψ : EuclideanHalfSpace 2 → S) {f : ℝ → ℝ}
    (hf : Continuous f) (b c : ℝ) (C : Set S) :
    Nat.card (ConnectedComponents ↥(Prod.map ψ f ''
        {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = b ∧ |p.2 - c| ≤ 1 / 4} ∩
          Prod.fst ⁻¹' C)) = if ψ (bd b) ∈ C then 1 else 0 := by
  have hV : Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = b ∧ |p.2 - c| ≤ 1 / 4} =
        (fun h : ℝ => (ψ (bd b), f h)) '' Icc (c - 1 / 4) (c + 1 / 4) := by
    ext q
    constructor
    · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      rw [abs_le] at h2
      refine ⟨p.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
      have hp : p.1 = bd b := ext_val (by rw [bd, pt_val_zero]; exact h0)
        (by rw [bd, pt_val_one]; exact h1)
      exact Prod.ext (congrArg ψ hp.symm) rfl
    · rintro ⟨h, hh, rfl⟩
      refine ⟨(bd b, h), ⟨by rw [bd]; exact pt_val_zero 0 b le_rfl,
        by rw [bd]; exact pt_val_one 0 b le_rfl, ?_⟩, rfl⟩
      rw [abs_le]
      constructor <;> linarith [hh.1, hh.2]
  rw [hV]
  by_cases hC : ψ (bd b) ∈ C
  · have hsub : (fun h : ℝ => (ψ (bd b), f h)) '' Icc (c - 1 / 4) (c + 1 / 4) ⊆
        Prod.fst ⁻¹' C := by
      rintro _ ⟨h, -, rfl⟩
      exact hC
    rw [inter_eq_left.2 hsub, if_pos hC]
    exact natCard_connectedComponents_of_isConnected
      ((isConnected_Icc (by linarith)).image _ (continuous_const.prodMk hf).continuousOn)
  · have hemp : (fun h : ℝ => (ψ (bd b), f h)) '' Icc (c - 1 / 4) (c + 1 / 4) ∩
        Prod.fst ⁻¹' C = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨h, -, rfl⟩, hq⟩
      exact hC hq
    rw [hemp, if_neg hC]
    have : IsEmpty (ConnectedComponents ↥(∅ : Set (S × ℝ))) :=
      ⟨fun z => by
        obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe z
        exact x.2⟩
    exact Nat.card_of_isEmpty

open Classical in
/-- **The state sums of a bad arc.**  A bad arc is isotopic to the image of the standard corner
arc under a chart `ψ` at a boundary puncture, with the state `-` over `ψ (0, -1)` and the state
`+` over `ψ (0, 1)`.  An isotopy keeps the state sum over a union of boundary edges, so that sum
is `1` when the edges contain `ψ (0, 1)`, minus `1` when they contain `ψ (0, -1)`. -/
theorem StatedTangle.IsBadArc.exists_stateSum_eq [T2Space S] {o : Manifold.Orientation I S}
    {T : StatedTangle I (I.boundary S) ℤˣ} (hT : T.IsBadArc o) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedCorner o ψ ∧ ∀ C : Set S,
      (∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) →
      T.stateSum C = (if ψ (bd 1) ∈ C then 1 else 0) - (if ψ (bd (-1)) ∈ C then 1 else 0) := by
  obtain ⟨T₀, ⟨ψ, f, hψ, hf, -, he⟩, hq⟩ := hT
  refine ⟨ψ, hψ, fun C hC => ?_⟩
  have hinv : ∀ a b : StatedTangle I (I.boundary S) ℤˣ,
      Relation.EqvGen StatedTangle.IsotopicB a b → a.stateSum C = b.stateSum C := by
    intro a b h
    induction h with
    | rel a b h => exact h.stateSum_eq hC
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [← hinv _ _ (Quot.eqvGen_exact hq)]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have h1 : T₀.1.2 1 = Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4} := by
    rw [he]
    ext p
    simp [addEnds, hne]
  have h2 : T₀.1.2 (-1) = Prod.map ψ f ''
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 0| ≤ 1 / 4} := by
    rw [he]
    ext p
    simp [addEnds, hne.symm]
  rw [← T₀.card_sub_card_eq_stateSum C, h1, h2,
    natCard_connectedComponents_image_segment ψ hf.1.continuous 1 1 C,
    natCard_connectedComponents_image_segment ψ hf.1.continuous (-1) 0 C]
  split_ifs <;> simp

end BadArcStateSum

/-! ### The surface with three boundary edges -/

namespace ThreeEdges

open PuncturedHalfPlane TwoPunctures HalfPlaneOpens

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The map `(x₀, x₁) ↦ (x₀, arctan x₁)` sends every point other than the origin into the
surface: the image is not `(0, 0)`, and its second coordinate is smaller than `3`. -/
theorem squash_mem_surface {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : squash 0 x ∈ surface := by
  rw [mem_surface_iff]
  constructor
  · rw [← squash_zero 0]
    exact fun h => hx (injective_squash 0 h)
  · intro h
    have hlt := abs_squash_val_one_sub_lt 0 x
    rw [h, bd, pt_val_one] at hlt
    norm_num at hlt

/-- The chart of the surface at its boundary puncture `(0, 0)`: the map
`(x₀, x₁) ↦ (x₀, arctan x₁)`.  The origin, which has no image, is sent to the point `(1, 0)`. -/
def cornerChart (x : EuclideanHalfSpace 2) : surface :=
  toOpens surface (toSurface (pt 1 0 zero_le_one)) (squash 0 x)

/-- The map `(x₀, x₁) ↦ (x₀, arctan x₁)` is an orientation-preserving chart of the surface at its
boundary puncture `(0, 0)`. -/
theorem isOrientedCorner_cornerChart :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens surface) cornerChart :=
  isOrientedCorner_toOpens_squash (fun _ hx => squash_mem_surface hx)
    fun h => ((mem_surface_iff _).1 h).1 rfl

/-- The arc around the puncture `(0, 0)` as a stated tangle: the image of the standard corner
arc under the chart `(x₀, x₁) ↦ (x₀, arctan x₁)`, the vertical ribbon of half-width `1/4` over
the curve `t ↦ (t (1 - t), arctan (2 t - 1))`.  Its lower end, at height `0` over the point
`(0, -π/4)` of the boundary edge `x₁ < 0`, which leaves the puncture, has the state `μ`; its
higher end, at height `1` over the point `(0, π/4)` of the boundary edge `0 < x₁ < 3`, which
arrives at the puncture, has the state `ν`. -/
def originArc (μ ν : ℤˣ) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ :=
  arcTangle (isTangleParam_squash_arch (u₀ := toSurface (pt 1 0 zero_le_one)) (a := 0)
    fun _ hx => squash_mem_surface hx) μ ν

/-- The arc around the puncture `(0, 0)` is a corner arc, with the state `μ` on its end on the
boundary edge that leaves the puncture and the state `ν` on its end on the edge that arrives at
it. -/
theorem isCornerArc_originArc (μ ν : ℤˣ) :
    (originArc μ ν).IsCornerArc (halfPlaneOrientation.restrictOpens surface) μ ν :=
  isCornerArc_arcTangle_arch isOrientedCorner_cornerChart _ μ ν

/-- The second coordinate of the image of the point `(0, b)`, `b ≠ 0`, under the chart at the
puncture `(0, 0)`. -/
theorem cornerChart_bd_val_one {b : ℝ} (hb : b ≠ 0) :
    (cornerChart (bd b) : EuclideanHalfSpace 2).val 1 = Real.arctan b := by
  rw [cornerChart, coe_toOpens (squash_mem_surface (bd_ne_zero hb)), squash_val_one, bd,
    pt_val_one, zero_add]

/-- The arc of parabola starts at the boundary point `(0, -1)` and ends at the boundary point
`(0, 1)`. -/
theorem arch_zero_one :
    arch (fun t => 2 * t - 1) 0 = bd (-1) ∧ arch (fun t => 2 * t - 1) 1 = bd 1 := by
  constructor
  · refine ext_val ?_ ?_
    · rw [arch_val_zero, bd, pt_val_zero]
      norm_num
    · rw [arch_val_one, bd, pt_val_one]
      norm_num
  · refine ext_val ?_ ?_
    · rw [arch_val_zero, bd, pt_val_zero]
      norm_num
    · rw [arch_val_one, bd, pt_val_one]
      norm_num

open Classical in
/-- **The state sums of the arc around `(0, 0)`**: its end over the point `(0, -π/4)`
contributes the state `μ` and its end over the point `(0, π/4)` the state `ν`, when they lie
over the set. -/
theorem stateSum_originArc (μ ν : ℤˣ) (C : Set surface) :
    (originArc μ ν).stateSum C =
      (if cornerChart (bd (-1)) ∈ C then ((μ : ℤˣ) : ℤ) else 0) +
        (if cornerChart (bd 1) ∈ C then ((ν : ℤˣ) : ℤ) else 0) := by
  rw [originArc, stateSum_arcTangle]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
  · rw [← arch_zero_one.1]
    rfl
  · rw [← arch_zero_one.2]
    rfl

/-- The value of `arctan` at `1` is smaller than `3`. -/
theorem arctan_one_lt_three : Real.arctan 1 < 3 := by
  have h1 := Real.arctan_lt_pi_div_two 1
  have h2 := Real.pi_le_four
  linarith

variable {R : Type*} [CommRing R]

/-- **The gauged end weight of the arc around `(0, 0)`**: for the gauge with the signs `s₁`, `1`,
`s₃` of the three edges, the arc with the state `μ` over the edge `x₁ < 0` and the state `ν`
over the edge `0 < x₁ < 3` has the gauged end weight `ρ(s₁) ρ(1) c₀ (s₁ μ - ν)`. -/
theorem gaugedEndWeight_originArc (s₁ s₃ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (μ ν : ℤˣ) :
    (originArc μ ν).gaugedEndWeight (gauge s₁ s₃) ρ c₀ =
      ρ s₁ * ρ 1 * (c₀ * ((((s₁ * μ : ℤˣ) : ℤ) : R) - ((ν : ℤ) : R))) := by
  have e0 : toOpens surface (toSurface (pt 1 0 zero_le_one))
      (squash 0 (arch (fun t => 2 * t - 1) 0)) = cornerChart (bd (-1)) := by
    rw [arch_zero_one.1]
    rfl
  have e1 : toOpens surface (toSurface (pt 1 0 zero_le_one))
      (squash 0 (arch (fun t => 2 * t - 1) 1)) = cornerChart (bd 1) := by
    rw [arch_zero_one.2]
    rfl
  have h0 : (cornerChart (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 := by
    rw [cornerChart_bd_val_one (by norm_num), Real.arctan_neg]
    linarith [arctan_one_pos]
  have h1 : 0 < (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact arctan_one_pos
  have h1' : (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 < 3 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact arctan_one_lt_three
  have hs0 : (gauge s₁ s₃).sign (cornerChart (bd (-1))) = s₁ := gauge_sign_of_neg s₁ s₃ h0
  have hs1 : (gauge s₁ s₃).sign (cornerChart (bd 1)) = 1 := gauge_sign_of_mem_Ioo s₁ s₃ h1 h1'
  have hh0 : (gauge s₁ s₃).height (cornerChart (bd (-1)), 0) = -4 := by
    rw [gauge_height s₁ s₃ h0.ne (by linarith), if_neg (by linarith), if_neg (by linarith),
      Real.arctan_zero]
    norm_num
  have hh1 : 0 < (gauge s₁ s₃).height (cornerChart (bd 1), 1) := by
    rw [gauge_height s₁ s₃ h1.ne' h1'.ne, if_pos h1, if_neg (by linarith)]
    linarith [arctan_one_pos]
  rw [(originArc μ ν).gaugedEndWeight_eq (gauge s₁ s₃) ρ c₀
      (isTangleParam_squash_arch (u₀ := toSurface (pt 1 0 zero_le_one)) (a := 0)
        fun _ hx => squash_mem_surface hx) rfl
      (σ := fun _ b => bif b then ν else μ) rfl,
    EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fintype.prod_bool, EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp only [EndGauge.endHeight, EndGauge.endLabel, verticalBand, endParam, cond_true,
    cond_false, mul_zero, add_zero, e0, e1, hs0, hs1, hh0, one_mul, mul_one]
  have hsgn : SignType.sign ((gauge s₁ s₃).height (cornerChart (bd 1), 1) - -4) = 1 :=
    sign_pos (by linarith)
  rw [hsgn]
  simp only [SignType.coe_one, Int.cast_one, Units.val_mul, Int.cast_mul, mul_one]
  ring

variable {r : Rˣ}

/-- **The classes of the arcs around `(0, 0)` are not zero**, over a non-zero ring with `3 = 0`
and for a unit `r` with `r² = -1`, for all four states of the two ends. -/
theorem mk_originArc_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r (originArc μ ν) ≠ 0 := by
  intro h0
  have h1 := congrArg (edgeWeight (-(μ * ν)) 1 h3 hr) h0
  rw [map_zero, edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk,
    gaugedEndWeight_originArc] at h1
  have e1 : -(μ * ν) * μ = -ν := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;> simp
  rw [e1] at h1
  have hρ : ∀ s : ℤˣ, IsUnit (signRoot r s) := fun s =>
    IsUnit.of_mul_eq_one (signRoot r s * ((s : ℤ) : R))
      (by linear_combination signRoot_sq_mul hr s)
  have hsq : ((ν : ℤ) : R) * ((ν : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or ν with rfl | rfl <;> simp
  have ha : IsUnit ((((-ν : ℤˣ) : ℤ) : R) - ((ν : ℤ) : R)) := by
    refine IsUnit.of_mul_eq_one ((((-ν : ℤˣ) : ℤ) : R) - ((ν : ℤ) : R)) ?_
    rw [Units.val_neg, Int.cast_neg]
    linear_combination 4 * hsq + h3
  have hK := ((hρ (-(μ * ν))).mul (hρ 1)).mul ((r⁻¹).isUnit.mul ha)
  exact one_ne_zero (hK.mul_left_eq_zero.1 (by rw [one_mul]; exact h1))

/-- **No chart at a puncture runs from the middle edge to the edge `x₁ < 0`.**  The surface has
no orientation-preserving chart at a boundary puncture whose leaving side lies on the boundary
edge `0 < x₁ < 3` and whose arriving side lies on the boundary edge `x₁ < 0`.  Along the
arriving side the second coordinate decreases, and the points leave every compact set: they go
to infinity.  The points of the leaving side stay on the middle edge.  A small half-circle
around the origin of the half-plane joins the two sides, and its image would have to cross the
compact curve `x₀ + |x₁ - 3/2| = 2`, which the images of the points near the origin miss. -/
theorem not_isOrientedCorner_of_val_one {ψ : EuclideanHalfSpace 2 → surface}
    (hψ : IsOrientedCorner (halfPlaneOrientation.restrictOpens surface) ψ)
    (h1 : (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0)
    (h2 : 0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1)
    (h3 : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 3) : False := by
  have hc : ContinuousOn ψ {0}ᶜ := hψ.1.continuousOn
  have hbdmem : ∀ s : ℝ, s ≠ 0 → ψ (bd s) ∈ (𝓡∂ 2).boundary surface := fun s hs =>
    (hψ.2.2.2.1 _ (bd_ne_zero hs)).2 (by rw [bd]; exact pt_val_zero 0 s le_rfl)
  -- two compact parts of the surface
  have hK₁ : IsCompact ((fun s => toSurface (bd s)) ''
      Icc (-1) ((ψ (bd 1) : EuclideanHalfSpace 2).val 1)) := by
    refine isCompact_Icc.image_of_continuousOn
      (continuousOn_toSurface.comp continuous_bd.continuousOn fun s hs => ?_)
    exact mem_surface_of_val_one (by rw [bd, pt_val_one]; linarith [hs.2])
      (by rw [bd, pt_val_one]; linarith [hs.2])
  have hcurve : Continuous fun t : ℝ =>
      pt (max (2 - |t|) 0) (3 / 2 + t) (le_max_right _ _) :=
    continuous_pt ((continuous_const.sub continuous_abs).max continuous_const)
      (continuous_const.add continuous_id) _
  have hK₂ : IsCompact ((fun t : ℝ =>
      toSurface (pt (max (2 - |t|) 0) (3 / 2 + t) (le_max_right _ _))) '' Icc (-2) 2) := by
    refine isCompact_Icc.image_of_continuousOn
      (continuousOn_toSurface.comp hcurve.continuousOn fun t _ => ?_)
    change _ ∈ surface
    rw [mem_surface_iff_val, pt_val_zero, pt_val_one]
    rintro ⟨h0, h | h⟩
    · have ht : t = -(3 / 2) := by linarith
      rw [ht] at h0
      norm_num at h0
    · have ht : t = 3 / 2 := by linarith
      rw [ht] at h0
      norm_num at h0
  obtain ⟨δ₁, hδ₁, hesc₁⟩ := hψ.exists_pos_forall_notMem hK₁
  obtain ⟨δ₂, hδ₂, hesc₂⟩ := hψ.exists_pos_forall_notMem hK₂
  obtain ⟨ρ, hρpos, hρ1, hρ2, hρlt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ₁ ∧ ρ < δ₂ ∧ ρ < 1 := by
    refine ⟨min (min δ₁ δ₂ / 2) (1 / 2), lt_min (half_pos (lt_min hδ₁ hδ₂)) (by norm_num), ?_, ?_,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    · have := min_le_left (min δ₁ δ₂ / 2) (1 / 2)
      have := min_le_left δ₁ δ₂
      have := lt_min hδ₁ hδ₂
      linarith
    · have := min_le_left (min δ₁ δ₂ / 2) (1 / 2)
      have := min_le_right δ₁ δ₂
      have := lt_min hδ₁ hδ₂
      linarith
  -- the arriving side goes to infinity along the edge `x₁ < 0`
  have hprec : BoundaryPrecedes (halfPlaneOrientation.restrictOpens surface) (ψ (bd 1))
      (ψ (bd ρ)) :=
    boundaryPrecedes_of_isOrientedCorner hψ (by rw [bd]; exact pt_val_zero 0 1 le_rfl)
      (by rw [bd]; exact pt_val_one 0 1 le_rfl) (by rw [bd]; exact pt_val_zero 0 ρ le_rfl)
      (by rw [bd, pt_val_one]; exact hρpos) (by rw [bd, pt_val_one]; exact hρlt)
  have hlt := val_one_lt_of_boundaryPrecedes hprec
  have hfar : (ψ (bd ρ) : EuclideanHalfSpace 2).val 1 < -1 := by
    by_contra hge
    refine hesc₁ (bd ρ) (bd_ne_zero hρpos.ne') (by rw [bd, pt_val_zero]; exact hδ₁)
      (by rw [bd, pt_val_one, abs_of_pos hρpos]; exact hρ1) ?_
    exact ⟨_, ⟨not_lt.1 hge, hlt.le⟩, (eq_toSurface_bd (hbdmem ρ hρpos.ne')).symm⟩
  -- the leaving side stays on the middle edge
  have hmid : 0 < (ψ (bd (-ρ)) : EuclideanHalfSpace 2).val 1 ∧
      (ψ (bd (-ρ)) : EuclideanHalfSpace 2).val 1 < 3 := by
    have hpre : IsPreconnected (ψ '' (bd '' Iio 0)) := by
      refine (isPreconnected_Iio.image _ continuous_bd.continuousOn).image _ (hc.mono ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact bd_ne_zero (ne_of_lt hs)
    have hsub : ψ '' (bd '' Iio 0) ⊆ (𝓡∂ 2).boundary surface := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact hbdmem s (ne_of_lt hs)
    have hA : ψ (bd (-1)) ∈ ψ '' (bd '' Iio 0) :=
      ⟨_, ⟨-1, show (-1 : ℝ) < 0 by norm_num, rfl⟩, rfl⟩
    have hB : ψ (bd (-ρ)) ∈ ψ '' (bd '' Iio 0) := ⟨_, ⟨-ρ, neg_lt_zero.2 hρpos, rfl⟩, rfl⟩
    obtain ⟨e0, e3⟩ := (connectedComponentIn_eq_iff (hsub hA) (hsub hB)).1
      (connectedComponentIn_eq (hpre.subset_connectedComponentIn hA hsub hB))
    exact ⟨e0.1 h2, lt_of_le_of_ne (not_lt.1 fun h => absurd (e3.2 h) (not_lt.2 h3.le))
      (val_one_ne_three (hsub hB))⟩
  -- a half-circle around the origin, from the leaving side to the arriving side
  have hp : Continuous fun s : ℝ =>
      pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _) :=
    continuous_pt ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).max
      continuous_const) (continuous_const.mul continuous_id) _
  have hp0 : ∀ s ∈ Icc (-1 : ℝ) 1,
      pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _) ≠ 0 ∧
        (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)).1 0 < δ₂ ∧
        |(pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)).1 1| < δ₂ := by
    intro s hs
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hnn : 0 ≤ ρ * (1 - s ^ 2) := mul_nonneg hρpos.le (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · by_cases h0 : s = 0
      · refine ne_zero_of_val (Or.inl ?_)
        rw [pt_val_zero, max_eq_left hnn, h0]
        norm_num
        exact hρpos.ne'
      · exact ne_zero_of_val (Or.inr (by rw [pt_val_one]; exact mul_ne_zero hρpos.ne' h0))
    · rw [pt_val_zero, max_eq_left hnn]
      nlinarith [sq_nonneg s]
    · rw [pt_val_one, abs_mul, abs_of_pos hρpos]
      have : |s| ≤ 1 := abs_le.2 hs
      nlinarith [abs_nonneg s]
  have hpm : pt (max (ρ * (1 - (-1 : ℝ) ^ 2)) 0) (ρ * -1) (le_max_right _ _) = bd (-ρ) :=
    ext_val (by rw [pt_val_zero, bd, pt_val_zero]; norm_num)
      (by rw [pt_val_one, bd, pt_val_one]; ring)
  have hpp : pt (max (ρ * (1 - (1 : ℝ) ^ 2)) 0) (ρ * 1) (le_max_right _ _) = bd ρ :=
    ext_val (by rw [pt_val_zero, bd, pt_val_zero]; norm_num)
      (by rw [pt_val_one, bd, pt_val_one]; ring)
  have hQ : ContinuousOn (fun s : ℝ =>
      (ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 0 +
      |(ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 1 - 3 / 2|) (Icc (-1) 1) := by
    have hv : ContinuousOn (fun s : ℝ =>
        (ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) :
          EuclideanHalfSpace 2)) (Icc (-1) 1) :=
      continuous_subtype_val.comp_continuousOn
        (hc.comp hp.continuousOn fun s hs => (hp0 s hs).1)
    exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_subtype_val).comp_continuousOn hv).add
        ((continuous_val_one.comp_continuousOn hv).sub continuousOn_const).abs
  have hQm : (ψ (pt (max (ρ * (1 - (-1 : ℝ) ^ 2)) 0) (ρ * -1) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 0 +
      |(ψ (pt (max (ρ * (1 - (-1 : ℝ) ^ 2)) 0) (ρ * -1) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 1 - 3 / 2| < 2 := by
    rw [hpm, (mem_boundary_iff _).1 (hbdmem (-ρ) (neg_ne_zero.2 hρpos.ne')), zero_add, abs_lt]
    constructor <;> linarith [hmid.1, hmid.2]
  have hQp : 2 < (ψ (pt (max (ρ * (1 - (1 : ℝ) ^ 2)) 0) (ρ * 1) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 0 +
      |(ψ (pt (max (ρ * (1 - (1 : ℝ) ^ 2)) 0) (ρ * 1) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 1 - 3 / 2| := by
    rw [hpp, (mem_boundary_iff _).1 (hbdmem ρ hρpos.ne'), zero_add, lt_abs]
    right
    linarith
  obtain ⟨s, hs, hsQ⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hQ
    ⟨hQm.le, hQp.le⟩
  refine hesc₂ _ (hp0 s hs).1 (hp0 s hs).2.1 (hp0 s hs).2.2 ?_
  replace hsQ : (ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 0 +
      |(ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) :
        EuclideanHalfSpace 2).val 1 - 3 / 2| = 2 := hsQ
  generalize ψ (pt (max (ρ * (1 - s ^ 2)) 0) (ρ * s) (le_max_right _ _)) = y at hsQ ⊢
  have hy0 : 0 ≤ (y : EuclideanHalfSpace 2).val 0 := (y : EuclideanHalfSpace 2).2
  have habs : |(y : EuclideanHalfSpace 2).val 1 - 3 / 2| =
      2 - (y : EuclideanHalfSpace 2).val 0 := by linarith [hsQ]
  refine ⟨(y : EuclideanHalfSpace 2).val 1 - 3 / 2, abs_le.1 (by rw [habs]; linarith), ?_⟩
  have hpt : pt (max (2 - |(y : EuclideanHalfSpace 2).val 1 - 3 / 2|) 0)
      (3 / 2 + ((y : EuclideanHalfSpace 2).val 1 - 3 / 2)) (le_max_right _ _) =
        (y : EuclideanHalfSpace 2) :=
    ext_val (by rw [pt_val_zero, habs, sub_sub_cancel, max_eq_left hy0])
      (by rw [pt_val_one]; ring)
  change toSurface _ = y
  rw [hpt]
  exact toSurface_coe y

/-- **Among the arcs around `(0, 0)` only the one with the states `-`, `+` has the class of a
bad arc**, over a non-zero ring with `3 = 0` and for a unit `r` with `r² = -1`.  A bad arc with
the class of the arc with the states `μ`, `ν` has the same state sums over the boundary edges
`x₁ < 0` and `0 < x₁ < 3`: its end with the state `+`, on the arriving edge of its puncture,
lies over the edge of the end with the state `+` of the arc, and its end with the state `-`, on
the leaving edge, over the edge of the end with the state `-`.  For equal states one end would
lie over two edges; for the states `+`, `-` the bad arc would leave its puncture along the
middle edge and arrive along the edge `x₁ < 0`. -/
theorem mk_originArc_ne_mk_of_isBadArc [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) {μ ν : ℤˣ} (hμν : ¬(μ = -1 ∧ ν = 1))
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) ℤˣ}
    (hT : T.IsBadArc (halfPlaneOrientation.restrictOpens surface)) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r (originArc μ ν) ≠
      StatedSkein.mk (halfPlaneOrientation.restrictOpens surface) R r T := by
  classical
  intro he
  obtain ⟨ψ, hψ, hsum⟩ := hT.exists_stateSum_eq
  have hne := mk_originArc_ne_zero (r := r) h3 hr μ ν
  have key : ∀ C : Set surface, (∀ x ∈ (𝓡∂ 2).boundary surface, x ∈ C →
      connectedComponentIn ((𝓡∂ 2).boundary surface) x ⊆ C) →
      (originArc μ ν).stateSum C =
        (if ψ (bd 1) ∈ C then 1 else 0) - (if ψ (bd (-1)) ∈ C then 1 else 0) := by
    intro C hC
    rw [← hsum C hC]
    by_contra hne'
    have h := congrArg (StatedSkein.stateSumProj (halfPlaneOrientation.restrictOpens surface)
      R r C hC ((originArc μ ν).stateSum C)) he
    rw [StatedSkein.stateSumProj_mk, StatedSkein.stateSumProj_mk, if_pos rfl,
      if_neg (Ne.symm hne')] at h
    exact hne h
  have hlow : (cornerChart (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 := by
    rw [cornerChart_bd_val_one (by norm_num), Real.arctan_neg]
    linarith [arctan_one_pos]
  have hhigh : 0 < (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact arctan_one_pos
  have hhigh' : (cornerChart (bd 1) : EuclideanHalfSpace 2).val 1 < 3 := by
    rw [cornerChart_bd_val_one one_ne_zero]
    exact arctan_one_lt_three
  -- the state sums over the edge `x₁ < 0`
  have k1 := key {y | (y : EuclideanHalfSpace 2).val 1 < 0} (by
    intro x hx hx1 y hy
    have hyb := connectedComponentIn_subset _ _ hy
    obtain ⟨e0, -⟩ := (connectedComponentIn_eq_iff hx hyb).1 (connectedComponentIn_eq hy)
    exact lt_of_le_of_ne (not_lt.1 fun h => absurd (e0.2 h) (not_lt.2 (le_of_lt hx1)))
      (val_one_ne_zero hyb))
  -- the state sums over the edge `0 < x₁ < 3`
  have k2 := key {y | 0 < (y : EuclideanHalfSpace 2).val 1 ∧
      (y : EuclideanHalfSpace 2).val 1 < 3} (by
    intro x hx hx1 y hy
    have hyb := connectedComponentIn_subset _ _ hy
    obtain ⟨e0, e3⟩ := (connectedComponentIn_eq_iff hx hyb).1 (connectedComponentIn_eq hy)
    exact ⟨e0.1 hx1.1, lt_of_le_of_ne (not_lt.1 fun h => absurd (e3.2 h) (not_lt.2 hx1.2.le))
      (val_one_ne_three hyb)⟩)
  rw [stateSum_originArc] at k1 k2
  simp only [mem_ofPred_eq] at k1 k2
  rw [if_pos hlow, if_neg (not_lt.2 hhigh.le), add_zero] at k1
  rw [if_neg (fun h => absurd h.1 (not_lt.2 hlow.le)), if_pos ⟨hhigh, hhigh'⟩, zero_add] at k2
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · -- the end with the state `+` would lie over two edges
    have hb1 : (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0 := by
      by_contra hb
      rw [if_neg hb] at k1
      split_ifs at k1 <;> simp at k1
    have hb2 : 0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1 := by
      by_contra hb
      have hn : ¬(0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 3) := fun h => hb h.1
      rw [if_neg hn] at k2
      split_ifs at k2 <;> simp at k2
    linarith
  · -- the bad arc would leave along the middle edge and arrive along the edge `x₁ < 0`
    have hb1 : (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0 := by
      by_contra hb
      rw [if_neg hb] at k1
      split_ifs at k1 <;> simp at k1
    have ha2 : 0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 ∧
        (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 3 := by
      by_contra ha
      rw [if_neg ha] at k2
      split_ifs at k2 <;> simp at k2
    exact not_isOrientedCorner_of_val_one hψ hb1 ha2.1 ha2.2
  · exact hμν ⟨rfl, rfl⟩
  · -- the end with the state `-` would lie over two edges
    have ha1 : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 := by
      by_contra ha
      rw [if_neg ha] at k1
      split_ifs at k1 <;> simp at k1
    have ha2 : 0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 := by
      by_contra ha
      have hn : ¬(0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 ∧
          (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 3) := fun h => ha h.1
      rw [if_neg hn] at k2
      split_ifs at k2 <;> simp at k2
    linarith

end ThreeEdges

end Skein
