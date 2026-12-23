/-
The domains on which the smearing of a complete hyperbolic manifold is carried out.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Weight

/-!
# Domains for smearing

A complete hyperbolic structure of finite volume with orientation preserving group gives a domain
to smear over, whose measure is the volume of the structure.  Over a compact subset of the
manifold with an interior point there is a compact set of hyperbolic space that meets an orbit
exactly when the orbit lies over the subset; it contains an open set over the interior of the
subset on which no element of the group other than the identity overlaps with itself.

## Main results

* `Manifold3.GromovThurston.exists_isSmearDomain`: the domain of smearing.
* `Manifold3.GromovThurston.exists_compact_forall_proj_mem_iff`: the compact set over a compact
  subset of the manifold.
-/

noncomputable section

open MeasureTheory Set Topology Hyperbolic
open Hyperbolic.UpperHalfSpace (toOther)
open Canon.UpperHalfSpace3 (hyperbolicMeasure toIsometryEquiv)
open scoped MatrixGroups

namespace Manifold3.GromovThurston

variable {X : Type*} [TopologicalSpace X]

/-- A structure of finite volume with orientation preserving group has a domain of smearing,
whose measure is the volume of the structure. -/
theorem exists_isSmearDomain (S : CompleteStructure X) (hG : S.Γ ≤ orientationPreserving)
    (hvol : S.volume ≠ ⊤) :
    ∃ D, IsSmearDomain (otherGroup S.Γ) D ∧ hyperbolicMeasure.real D = S.volume.toReal := by
  obtain ⟨s, hm, hs, hne⟩ := S.exists_isFundamentalDomain_ne_top hvol.lt_top
  refine ⟨s, ⟨S.isUniformizingGroup.countable, hs, hm, hne, fun δ => ?_⟩, ?_⟩
  · obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨a, ha⟩ := hG γ.2
    exact ⟨a, by rw [← isometryGroupEquiv_moebius, ha]; rfl⟩
  · rw [measureReal_def, S.volume_eq_hyperbolicMeasure hs]

/-- Over a compact subset of the manifold there is a compact set of hyperbolic space that
projects onto it. -/
theorem exists_compact_image_proj_eq (S : CompleteStructure X) {K : Set X} (hK : IsCompact K) :
    ∃ C : Set UpperHalfSpace, IsCompact C ∧ S.proj '' C = K := by
  have hT2 : T2Space X := S.t2Space_and_secondCountableTopology.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : UpperHalfSpace => S.proj '' Metric.ball p 1)
    (fun p => S.proj_isOpenMap _ Metric.isOpen_ball) fun x _ => by
      obtain ⟨p, rfl⟩ := S.proj_surj x
      exact mem_iUnion.2 ⟨p, mem_image_of_mem _ (Metric.mem_ball_self one_pos)⟩
  refine ⟨(⋃ p ∈ t, Metric.closedBall p 1) ∩ S.proj ⁻¹' K,
    (t.isCompact_biUnion fun p _ => isCompact_closedBall p 1).inter_right
      (hK.isClosed.preimage S.proj_continuous),
    subset_antisymm (image_subset_iff.2 inter_subset_right) fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨q, ⟨mem_biUnion hp (Metric.ball_subset_closedBall hq), hx⟩, rfl⟩

/-- Over a compact subset with an interior point there is a compact set of hyperbolic space that
meets exactly the orbits over the subset, and an open set inside it, over the interior, on which
no element of the group but the identity overlaps with itself. -/
theorem exists_compact_forall_proj_mem_iff (S : CompleteStructure X) {K : Set X}
    (hK : IsCompact K) (hK' : (interior K).Nonempty) :
    ∃ C B : Set Canon.UpperHalfSpace3, IsCompact C ∧ IsOpen B ∧ B.Nonempty ∧ B ⊆ C ∧
      (∀ g : otherGroup S.Γ, ∀ y ∈ B, g • y ∈ B → g = 1) ∧
      (∀ p, S.proj p ∈ K ↔ ∃ g ∈ otherGroup S.Γ, g (toOther p) ∈ C) ∧
      ∀ y ∈ B, S.proj (toOther.symm y) ∈ interior K := by
  obtain ⟨C₀, hC₀, hC₀K⟩ := exists_compact_image_proj_eq S hK
  obtain ⟨x₀, hx₀⟩ := hK'
  obtain ⟨p₀, rfl⟩ := S.proj_surj x₀
  obtain ⟨U, hUo, hpU, hU⟩ := S.isUniformizingGroup.exists_nhds_disjoint_smul (toOther p₀)
  have hcont : Continuous fun y => S.proj (toOther.symm y) :=
    S.proj_continuous.comp toOther.symm.continuous
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hUo.inter (isOpen_interior.preimage hcont)).mem_nhds
      ⟨hpU, by simpa using hx₀⟩ :
      U ∩ (fun y => S.proj (toOther.symm y)) ⁻¹' interior K ∈ 𝓝 (toOther p₀))
  have hC : ∀ y ∈ toOther '' C₀ ∪ Metric.closedBall (toOther p₀) r,
      S.proj (toOther.symm y) ∈ K := by
    rintro y (⟨q, hq, rfl⟩ | hy)
    · simpa using hC₀K.subset (mem_image_of_mem _ hq)
    · exact interior_subset (hrsub hy).2
  refine ⟨toOther '' C₀ ∪ Metric.closedBall (toOther p₀) r, Metric.ball (toOther p₀) r,
    (hC₀.image toOther.continuous).union (isCompact_closedBall _ _), Metric.isOpen_ball,
    ⟨_, Metric.mem_ball_self hr⟩, Metric.ball_subset_closedBall.trans subset_union_right,
    fun g y hy hgy => hU g y (hrsub (Metric.ball_subset_closedBall hy)).1
      (hrsub (Metric.ball_subset_closedBall hgy)).1,
    fun p => ⟨fun hp => ?_, ?_⟩, fun y hy => (hrsub (Metric.ball_subset_closedBall hy)).2⟩
  · obtain ⟨q, hq, hqp⟩ := hC₀K.superset hp
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    exact ⟨isometryGroupEquiv γ, Subgroup.mem_map_of_mem _ hγ,
      Or.inl ⟨γ p, hq, (isometryGroupEquiv_apply γ p).symm⟩⟩
  · rintro ⟨g, ⟨γ, hγ, rfl⟩, hg⟩
    rw [MulEquiv.coe_toMonoidHom, isometryGroupEquiv_apply] at hg
    simpa [S.proj_apply_of_mem hγ] using hC _ hg

end Manifold3.GromovThurston

end
