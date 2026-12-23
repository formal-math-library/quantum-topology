/-
Lemmas only: the local term of an elliptic crossing from the boundary classes.
-/
import Canon.Lemmas.SkeinCount.Invariance.Relation
import Canon.Lemmas.SkeinCount.Walls.Elliptic.Linking

/-!
# The local term at an elliptic crossing

Through an elliptic crossing the linking number of the curve falls by two and the boundary of the
smoothed curve is that of the curve with a split unknot, so the contributions on the two sides
agree modulo the relations (`SkeinsOnBranes.EllipticData.exists_hasLocalTerm`).  The smoothed curve
has the weight of the curve on the side of the smaller linking number, and the opposite weight on
the other side.
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace EllipticData

variable (d : EllipticData S γ t₀ c)

/-- **The local term at an elliptic crossing.**  When the framed boundaries of the nearby curves
have one class and those of the smoothed curves this class with a split unknot, the crossing has
a local term. -/
theorem exists_hasLocalTerm (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (hclass : ∃ L₀, ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
      ((S.curve (d.curveAt t)).IsEmbedded →
        (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
        ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L → L = L₀) ∧
      (0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsEmbedded →
        (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
        ∀ L, (S.curve (d.smoothAt t)).HasLink B (S.time (γ t)) L →
          Finsupp.single L (1 : Scalars M) - unknotValue M • Finsupp.single L₀ 1 ∈
            Submodule.span (Scalars M)
              (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)))) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  obtain ⟨k, hk⟩ := d.exists_eventually_chainNumber hdim hγ
  obtain ⟨L₀, hL₀⟩ := hclass
  -- the linking number on the side without smoothed curves is `k + e`
  obtain ⟨e, hneg, hpos⟩ : ∃ e : ℤ,
      (∀ t, d.smoothParam t < 0 → (if d.param t < 0 then 1 else -1) = e) ∧
      ∀ t, 0 < d.smoothParam t → ∀ (n : ℤ) (L' : OrientedLinkClass IM M),
        Finsupp.single L' (1 : Scalars M) - unknotValue M • Finsupp.single L₀ 1 ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) →
        Finsupp.single L₀ (HahnSeries.single n
            (d.weight • framing M (k + if d.param t < 0 then 1 else -1))) +
          Finsupp.single L' (HahnSeries.single (n + 1) (d.smoothWeight • framing M k)) -
          Finsupp.single L₀ (HahnSeries.single n (d.weight • framing M (k + e))) ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) := by
    rcases d.smoothSide with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> rw [hp, hw]
    · refine ⟨1, fun t ht => if_pos ht, fun t ht n L' h => ?_⟩
      rw [if_neg ht.not_gt, ← sub_eq_add_neg]
      exact single_add_single_sub_mem_of_circle h n d.weight k
    · refine ⟨-1, fun t ht => if_neg (neg_lt_zero.1 ht).not_gt, fun t ht n L' h => ?_⟩
      rw [if_pos (neg_pos.1 ht), ← sub_eq_add_neg]
      exact single_add_single_neg_sub_mem (single_add_single_sub_mem_of_circle h n d.weight k)
  refine ⟨Finsupp.single L₀
    (HahnSeries.single (-(S.curve c).smoothedEuler) (d.weight • framing M (k + e))), ?_⟩
  rw [d.nodalOver_eq]
  have hle : 𝓝[Icc 0 1 \ {t₀}] t₀ ≤ 𝓝[d.times \ {t₀}] t₀ := nhdsWithin_le_iff.2 <| inter_mem
    (nhdsWithin_mono t₀ sdiff_subset d.times_mem)
    (mem_of_superset self_mem_nhdsWithin fun _ h => h.2)
  refine S.hasLocalTerm_of_degeneration d.ne_nodal d.smoothedEuler_nodal d.isOpen_near d.mem_near
    d.isOpen_nearNodal d.mem_nearNodal d.times_mem d.mem_times d.smoothParam_mono d.smoothParam_zero
    d.eventually_near d.eventually_nearNodal
    (fun t ht => ⟨⟨_, d.inter_moduli t ht, d.weight_eq t ht⟩, d.inter_nodal_of_neg t ht,
      fun hg => ⟨_, d.inter_nodal_of_pos t ht hg, d.weight_smooth t ht hg⟩⟩) ?_ ?_
  · filter_upwards [hk.filter_mono hle, hL₀.filter_mono hle, hle self_mem_nhdsWithin] with
      t htk htL htT hg a ha hae hat L hL
    obtain rfl : a = d.curveAt t :=
      singleton_eq_singleton_iff.1 (ha.symm.trans (d.inter_moduli t htT.1))
    rw [htk.1 hat, hneg t hg, htL.1 hae hat L hL]
    convert Submodule.zero_mem _
    exact sub_self (Finsupp.single L₀ _)
  · filter_upwards [hk.filter_mono hle, hL₀.filter_mono hle, hle self_mem_nhdsWithin] with
      t htk htL htT hg a b ha hb hae hat hbe hbt L hL L' hL'
    obtain rfl : a = d.curveAt t :=
      singleton_eq_singleton_iff.1 (ha.symm.trans (d.inter_moduli t htT.1))
    obtain rfl : b = d.smoothAt t :=
      singleton_eq_singleton_iff.1 (hb.symm.trans (d.inter_nodal_of_pos t htT.1 hg))
    rw [htk.1 hat, htk.2 hg hbt, htL.1 hae hat L hL]
    exact hpos t hg _ L' (htL.2 hg hbe hbt L' hL')

end EllipticData

end SkeinsOnBranes

end
