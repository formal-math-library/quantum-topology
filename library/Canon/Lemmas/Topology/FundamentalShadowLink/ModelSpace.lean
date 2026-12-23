/-
A block model as a cone manifold of its own.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelChart
import Canon.Lemmas.Topology.FundamentalShadowLink.EdgeLimit
import Canon.Lemmas.Hyperbolic.HausdorffVolumeOn
import Mathlib.NumberTheory.Real.Irrational

/-!
# The space of a block model

The space without the cusps, with the metric of a block model, as a type of its own: a complete,
separable cone manifold, compact when no parameter is zero.  Models with all parameters
irrational exist arbitrarily near zero, so the space of a fundamental shadow link is Hausdorff.

## Main results

* `FundamentalShadowLink.BlockModel.Space`, `toSpace`, `isConeManifold_space`.
* `FundamentalShadowLink.compactSpace_space`, `finite_components`.
* `FundamentalShadowLink.exists_irrational_blockModel`, `exists_copy`.
-/

noncomputable section

open Set Topology Filter Metric

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The space of a fundamental shadow link is compact. -/
theorem compactSpace_space : CompactSpace D.Space := by
  have hc : IsClosed {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have : CompactSpace Block := isCompact_iff_compactSpace.1
    ((isCompact_univ_pi fun _ : Fin 4 =>
      isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset hc fun p hp i _ => hp.1 i)
  exact inferInstanceAs (CompactSpace (Quot D.Glued))

/-- The link has finitely many components. -/
theorem finite_components : Finite (ConnectedComponents D.link) := by
  refine Finite.of_surjective
    (fun x : Fin g × Fin 4 × Fin 4 => D.strand x.1 (strandBetween x.2.1 x.2.2)) fun c => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨⟨v, q, b⟩, rfl⟩ := Quot.exists_rep y
  obtain ⟨k, l, hkl, hk, hl⟩ := (D.mk_mem_link_iff (v, q, b)).1 hy
  simp only at hk hl
  obtain ⟨e, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4), e 2 = k ∧ e 3 = l := by
    revert hkl; clear hk hl hy; revert k l; decide
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hsum : q.1 (e 0) + q.1 (e 1) = 1 := by
    have h := q.2.2
    rw [← Equiv.sum_comp e, Fin.sum_univ_four, hk, hl] at h
    linarith
  have h0 := q.2.1 (e 0)
  have h1 := q.2.1 (e 1)
  refine ⟨(v, e 0, e 1), ?_⟩
  show D.strand v (strandBetween (e 0) (e 1)) = _
  rw [← D.component_segmentPoint v h01 ⟨q.1 (e 0), by linarith, h0.2⟩]
  refine congrArg _ (Subtype.ext ?_)
  refine (D.mk_segmentPoint_layer v h01 _ false b).trans (congrArg
    (fun z => Quot.mk D.Glued (v, z, b))
    (Subtype.ext (funext fun m => ?_)))
  obtain ⟨m, rfl⟩ := e.surjective m
  fin_cases m <;> simp [segmentPoint, e.injective.eq_iff, hk, hl] <;> linarith

namespace BlockModel

variable {D} {a : ConnectedComponents D.link → ℝ} (B : D.BlockModel a)

/-- The space without the cusps with the metric of the model. -/
def Space (_B : D.BlockModel a) : Type := D.Punctured a

instance : MetricSpace B.Space := B.metric

instance : CompleteSpace B.Space := B.completeSpace_metric

/-- The identity onto the space of the model. -/
def toSpace : ↥(Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ B.Space :=
  Homeomorph.mk (Equiv.refl _)
    (by
      show @Continuous _ _ instTopologicalSpaceSubtype B.metric.toUniformSpace.toTopologicalSpace id
      exact continuous_id_iff_le.2 B.metric_topology.ge)
    (by
      show @Continuous _ _ B.metric.toUniformSpace.toTopologicalSpace instTopologicalSpaceSubtype id
      exact continuous_id_iff_le.2 B.metric_topology.le)

/-- The singular set is the link. -/
theorem singularSet_toSpace :
    singularSet B.toSpace = {y : B.Space | (B.toSpace.symm y : D.Space) ∈ D.link} := by
  ext y
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ by simpa using hz, fun h => ⟨_, h, B.toSpace.apply_symm_apply y⟩⟩

/-- **The model is a cone manifold.** -/
theorem isConeManifold_space :
    Hyperbolic.IsConeManifold B.Space (singularSet B.toSpace)
      (Hyperbolic.deformedLinkVolume.angle D.link a ∘ B.toSpace.symm) := by
  rw [singularSet_toSpace]
  exact B.isConeManifold_metric

/-- The model is separable. -/
instance : SecondCountableTopology B.Space := by
  suffices TopologicalSpace.SeparableSpace B.Space from
    UniformSpace.secondCountable_of_separable B.Space
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hcover : (univ : Set B.Space) =
      ⋃ p, range (fun X => B.toSpace (B.glue p X)) := by
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨p, X, hX⟩ := B.exists_glue_eq (B.toSpace.symm y)
    exact mem_iUnion.2 ⟨p, X, by simp [hX]⟩
  rw [hcover]
  exact TopologicalSpace.IsSeparable.iUnion fun p => TopologicalSpace.isSeparable_range
    (B.toSpace.continuous.comp (B.continuous_glue p))

/-- Without cusps the model is compact. -/
theorem compactSpace_of_ne_zero (ha : ∀ c, a c ≠ 0) : CompactSpace B.Space := by
  have := D.compactSpace_space
  have hc : Hyperbolic.deformedLinkVolume.cusps D.link a = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨hx, h0⟩ => ha _ h0
  have : CompactSpace ↥(Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ :=
    isCompact_iff_compactSpace.1 (by rw [hc, compl_empty]; exact isCompact_univ)
  exact B.toSpace.compactSpace

end BlockModel

/-- A metric of a deformed structure as a space of its own. -/
theorem exists_copy {a : ConnectedComponents D.link → ℝ} (m : MetricSpace (D.Punctured a))
    (htop : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (hcomplete : @CompleteSpace _ m.toUniformSpace)
    (hcone : @Hyperbolic.IsConeManifold _ m {y | (y : D.Space) ∈ D.link}
      (Hyperbolic.deformedLinkVolume.angle D.link a)) :
    ∃ (Y : Type) (_ : MetricSpace Y)
      (e : ↥(Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y),
      (∀ x y, dist (e x) (e y) = m.dist x y) ∧ CompleteSpace Y ∧
      Hyperbolic.IsConeManifold Y (singularSet e)
        (Hyperbolic.deformedLinkVolume.angle D.link a ∘ e.symm) ∧
      @Hyperbolic.deformedVolume.metricVolume _ m = Hyperbolic.hausdorffVolume 3 Y := by
  let e : @Homeomorph _ (D.Punctured a) instTopologicalSpaceSubtype
      m.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk _ _ instTopologicalSpaceSubtype m.toUniformSpace.toTopologicalSpace
      (Equiv.refl _) (continuous_id_iff_le.2 htop.ge) (continuous_id_iff_le.2 htop.le)
  refine ⟨D.Punctured a, m, e, fun _ _ => rfl, hcomplete, ?_, rfl⟩
  have hs : (singularSet e : Set (D.Punctured a)) =
      {y : D.Punctured a | (y : D.Space) ∈ D.link} := by
    ext y
    exact ⟨fun ⟨z, hz, he⟩ => he ▸ hz, fun h => ⟨y, h, rfl⟩⟩
  rw [hs]
  exact hcone

/-- **Near zero there are models with all parameters irrational.** -/
theorem exists_irrational_blockModel {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ConnectedComponents D.link → ℝ,
      (∀ c, Irrational (a c)) ∧ (∀ c, |a c| < ε) ∧ Nonempty (D.BlockModel a) := by
  have hconst : Tendsto (fun t : ℝ => fun _ : ConnectedComponents D.link => t) (𝓝 0)
      (𝓝 (0 : ConnectedComponents D.link → ℝ)) :=
    (continuous_pi fun _ => continuous_id).tendsto' 0 0 rfl
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (hconst.eventually D.eventually_nonempty_blockModel)
  obtain ⟨t, ht, h0, h1⟩ := exists_irrational_btwn (lt_min hε hδ)
  refine ⟨fun _ => t, fun _ => ht, fun _ => ?_, hsub ?_⟩
  · rw [abs_of_pos h0]; exact h1.trans_le (min_le_left _ _)
  · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
    exact h1.trans_le (min_le_right _ _)

end FundamentalShadowLink
