import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.CirclePreconnectedCompl

/-!
# Rims of discs

A space homeomorphic to the closed disc is a disc with its manifold boundary as rim. A function
that changes sign at a zero on a rim has a second zero there.

## Main results

* `Canon.exists_isDiscMap_of_homeomorph_closedBall`
* `Canon.IsDiscMap.exists_second_zero`
-/

noncomputable section

open Set Metric Filter Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A set homeomorphic to the closed disc is the image of a disc map whose rim is its boundary. -/
theorem exists_isDiscMap_of_homeomorph_closedBall {S : Set X} (e : S ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ g : ℂ → X, IsDiscMap g ∧ g '' closedBall 0 1 = S ∧
      g '' sphere 0 1 = Subtype.val '' manifoldBoundary 2 S := by
  classical
  let g : ℂ → X := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then e.symm ⟨z, hz⟩
    else e.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have hg : ∀ z : closedBall (0 : ℂ) 1, g z = e.symm z := fun z => dif_pos z.2
  have hd : IsDiscMap g := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun a ha b hb h => ?_⟩
    · exact (continuous_subtype_val.comp e.symm.continuous).congr fun z => (hg z).symm
    · exact congrArg Subtype.val (e.symm.injective
        (Subtype.ext ((hg ⟨a, ha⟩).symm.trans (h.trans (hg ⟨b, hb⟩)))))
  refine ⟨g, hd, subset_antisymm (image_subset_iff.2 fun z hz => ?_)
    fun x hx => ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2, by rw [hg, e.symm_apply_apply]⟩, ?_⟩
  · rw [mem_preimage, hg ⟨z, hz⟩]
    exact (e.symm _).2
  set L := Complex.orthonormalBasisOneI.repr
  let E : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    e.trans (L.toHomeomorph.subtype fun z => by simp)
  rw [← image_manifoldBoundary E.symm]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨⟨L z, by simp [mem_sphere_zero_iff_norm.1 hz]⟩,
      mem_manifoldBoundary_closedBall_iff.2 (by simp [mem_sphere_zero_iff_norm.1 hz]), rfl⟩, ?_⟩
    rw [hg ⟨z, sphere_subset_closedBall hz⟩]
    refine congrArg (fun w => (e.symm w : X)) (Subtype.ext ?_)
    exact L.symm_apply_apply z
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv1 := mem_manifoldBoundary_closedBall_iff.1 hv
    have hzv : ‖L.symm v.1‖ = 1 := by rwa [L.symm.norm_map]
    refine ⟨L.symm v.1, mem_sphere_zero_iff_norm.2 hzv, ?_⟩
    rw [hg ⟨_, mem_closedBall_zero_iff.2 hzv.le⟩]
    rfl

namespace IsDiscMap

variable {g G : ℂ → X}

/-- A function that changes sign at a zero on the rim of a disc has another zero on it. -/
theorem exists_second_zero (hg : IsDiscMap g) {f : X → ℝ} (hf : ContinuousOn f (g '' sphere 0 1))
    {p : X} (hp : p ∈ g '' sphere 0 1) (hpos : ∃ᶠ y in 𝓝[g '' sphere 0 1] p, 0 < f y)
    (hneg : ∃ᶠ y in 𝓝[g '' sphere 0 1] p, f y < 0) (hp0 : f p = 0) :
    ∃ q ∈ g '' sphere 0 1, q ≠ p ∧ f q = 0 := by
  obtain ⟨z, hz, rfl⟩ := hp
  let γ : Circle → X := fun u => g u
  have hS : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hγ : Continuous γ := (hg.continuousOn.mono sphere_subset_closedBall).comp_continuous
    continuous_subtype_val hS
  let w : Circle := ⟨z, hz⟩
  have hC : IsPreconnected (γ '' {w}ᶜ) :=
    (Circle.isPreconnected_compl isClosed_singleton isPreconnected_singleton).image γ
      hγ.continuousOn
  have hne : ∀ y ∈ g '' sphere 0 1, y ≠ g z → y ∈ γ '' {w}ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hne
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    exact fun h => hne (congrArg g (congrArg Subtype.val h))
  by_contra! hno
  have hsub : ∀ y ∈ γ '' {w}ᶜ, y ∈ g '' sphere 0 1 ∧ f y ≠ 0 := by
    rintro _ ⟨v, hv, rfl⟩
    have hmem : γ v ∈ g '' sphere 0 1 := mem_image_of_mem g (hS v)
    refine ⟨hmem, hno _ hmem fun h => hv (Subtype.ext ?_)⟩
    exact hg.injOn (sphere_subset_closedBall (hS v)) (sphere_subset_closedBall hz) h
  -- the signs of a function without zeros on a preconnected set
  obtain ⟨a, hfa, ha⟩ := (hpos.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨b, hfb, hb⟩ := (hneg.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hy0⟩ := hC.intermediate_value (hne b hb fun h => hfb.ne (h ▸ hp0))
    (hne a ha fun h => hfa.ne' (h ▸ hp0)) (hf.mono fun y hy => (hsub y hy).1)
    (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨hfb.le, hfa.le⟩)
  exact (hsub y hy).2 hy0

end IsDiscMap

end Canon

end
