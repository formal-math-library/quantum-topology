/-
A family of sphere tubes carried by an ambient isotopy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeComm
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyCollapse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tubes carried by an ambient isotopy

An ambient isotopy in `O` carries sphere tubes with cores in `O` to such tubes, keeps the classes
of their cores, and changes neither the simple connectivity of `O` minus the cores nor the first
homology of the complement of a core.

## Main results

* `HandleCalculus.Wall.IsAmbientIsotopy.sphereTube`: the carried tube.
* `HandleCalculus.Wall.IsAmbientIsotopy.push₂_coreMap`: its class.
* `HandleCalculus.Wall.IsAmbientIsotopy.isSimplyConnected_diff_image`: its complement in `O`.
-/

open Set Function Topology Metric SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall.IsAmbientIsotopy

variable {M : ClosedFour} {O : Set M.carrier}
  {Φ : ℝ → M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier} {F : SphereModel → M.carrier}

/-- A carried sphere tube is a sphere tube. -/
theorem sphereTube (h : IsAmbientIsotopy M O Φ) (t : ℝ) (hF : IsSphereTube M F) :
    IsSphereTube M (Φ t ∘ F) :=
  hF.comp (fun q => (Φ t).isLocalDiffeomorph (F q)) (fun q => h.preserves t (F q))
    (Φ t).injective.injOn

/-- An ambient isotopy carries its set to itself. -/
theorem image_eq (h : IsAmbientIsotopy M O Φ) (t : ℝ) : Φ t '' O = O := by
  have hm : ∀ x, Φ t x ∈ O ↔ x ∈ O := fun x => by
    refine ⟨fun hx => by_contra fun hn => hn (h.apply_of_notMem t hn ▸ hx),
      fun hx => by_contra fun hn => hn ?_⟩
    exact ((Φ t).injective (h.apply_of_notMem t hn)).symm ▸ hx
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => he ▸ (hm x).2 hx,
    fun hy => ⟨(Φ t).symm y, (hm _).1 (by rwa [Diffeomorph.apply_symm_apply]),
      (Φ t).apply_symm_apply y⟩⟩

/-- A carried core stays in the set. -/
theorem sphereCore_subset (h : IsAmbientIsotopy M O Φ) (t : ℝ) (hF : sphereCore F ⊆ O) :
    sphereCore (Φ t ∘ F) ⊆ O := by
  rw [sphereCore, image_comp]
  exact (image_mono hF).trans (h.image_eq t).subset

/-- The complement in the set of carried cores is simply connected if that of the cores was. -/
theorem isSimplyConnected_diff_image (h : IsAmbientIsotopy M O Φ) (t : ℝ) {S : Set M.carrier}
    (hS : IsSimplyConnected (O \ S)) : IsSimplyConnected (O \ Φ t '' S) := by
  conv => arg 1; arg 1; rw [← h.image_eq t]
  show IsSimplyConnected ((Φ t).toHomeomorph '' O \ (Φ t).toHomeomorph '' S)
  rwa [← image_sdiff (Φ t).toHomeomorph.injective,
    (Φ t).toHomeomorph.isEmbedding.isSimplyConnected_image]

/-- A carried core has the class of the core. -/
theorem push₂_coreMap (h : IsAmbientIsotopy M O Φ) (t : ℝ) (hF : IsSphereTube M F) :
    push₂ (h.sphereTube t hF).coreMap = push₂ hF.coreMap := by
  refine push₂_congr ?_
  have hh := (h.homotopic_id t).comp (ContinuousMap.Homotopic.refl hF.coreMap)
  rwa [ContinuousMap.id_comp] at hh

end IsAmbientIsotopy

/-- The complement of a core carried by a homeomorphism has the first homology of that of the
core. -/
theorem subsingleton_integralH1_compl_comp {M : ClosedFour} {F : SphereModel → M.carrier}
    (g : M.carrier ≃ₜ M.carrier) (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ)) :
    Subsingleton (integralH1 ↥(sphereCore (g ∘ F))ᶜ) := by
  let e : ↥(sphereCore F)ᶜ ≃ₜ ↥(sphereCore (g ∘ F))ᶜ := g.subtype fun x => by
    show x ∉ F '' _ ↔ g x ∉ (g ∘ F) '' _
    rw [image_comp, g.injective.mem_set_image]
  refine (integralH1.surjective_map_of_comp_homotopic_id
    (f := (⟨e, e.continuous⟩ : C(_, _))) (g := ⟨e.symm, e.symm.continuous⟩) ?_).subsingleton
  rw [show ((⟨e, e.continuous⟩ : C(_, _)).comp ⟨e.symm, e.symm.continuous⟩) =
    ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply]

end HandleCalculus.Wall

end
