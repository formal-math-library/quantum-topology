/-
Isotopies of a capped surface fixing the disc restrict to isotopies of the bordered surface.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Restricting isotopies

An isotopy of a capped surface through diffeomorphisms which are the identity about the closed
discs restricts to an isotopy of the bordered surface relative to its boundary.

## Main results

* `StableMappingClass.mk_eq_mk_of_isotopy_fixing_disc`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] {n : ℕ} (κ : QuantumRep.Capping S X n)
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

/-- Diffeomorphisms of the bordered surface which are restrictions of the ends of an isotopy of
the capped surface fixing a neighbourhood of the closed discs have the same mapping class. -/
theorem mk_eq_mk_of_isotopy_fixing_disc (hκ : o.Preserves o' κ.map) (F : ℝ → X ≃ₜ X)
    (hF : ∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set X))
    (hFs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => F p.1 p.2))
    {V : Set X} (hV : IsOpen V) (hVd : ∀ i z, ‖z‖ ≤ 1 → κ.disc i z ∈ V)
    (hFV : ∀ t, ∀ y ∈ V, F t y = y) (f₀ f₁ : Surface.diffeoGroup o (∅ : Set S))
    (h₀ : ∀ x, κ.map ((f₀ : S ≃ₜ S) x) = F 0 (κ.map x))
    (h₁ : ∀ x, κ.map ((f₁ : S ≃ₜ S) x) = F 1 (κ.map x)) :
    (QuotientGroup.mk f₀ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f₁ := by
  choose f hf using fun t => κ.exists_diffeoGroup_map_eq hκ ⟨F t, hF t⟩ hV hVd (hFV t)
  refine Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => (f t : S ≃ₜ S), fun t => (f t).2, ?_,
    Homeomorph.ext fun x => κ.injective_map ((hf 0 x).trans (h₀ x).symm),
    Homeomorph.ext fun x => κ.injective_map ((hf 1 x).trans (h₁ x).symm)⟩
  -- joint smoothness
  set d : ℝ × S → S := fun p => (f p.1 : S ≃ₜ S) p.2 with hd
  have hdc : Continuous d := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff,
      show κ.map ∘ d = fun p : ℝ × S => F p.1 (κ.map p.2) from funext fun p => hf p.1 p.2]
    exact hFs.continuous.comp
      (continuous_fst.prodMk (κ.contMDiff_map.continuous.comp continuous_snd))
  rintro ⟨t, x⟩
  by_cases hb : x ∈ (𝓡∂ 2).boundary S
  · have hbV : κ.map x ∈ V := by
      have h : κ.map x ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
      rw [κ.image_boundary, mem_iUnion] at h
      obtain ⟨i, z, hz, hzb⟩ := h
      exact hzb ▸ hVd i z (by simpa using le_of_eq (mem_sphere_zero_iff_norm.1 hz))
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hV.preimage (κ.contMDiff_map.continuous.comp continuous_snd)).mem_nhds
      (x := (t, x)) hbV] with p hp
    exact κ.injective_map ((hf p.1 p.2).trans (hFV p.1 _ hp))
  · have hint : (𝓡∂ 2).IsInteriorPoint (d (t, x)) := by
      by_contra h
      have hm : d (t, x) ∈ (𝓡∂ 2).boundary S := by
        rw [← (𝓡∂ 2).compl_interior]
        exact h
      have e : (f t : S ≃ₜ S) x = x := (f t : S ≃ₜ S).injective ((f t).2.1.2 _ hm)
      exact hb (e ▸ hm)
    let hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hint
      (Eventually.of_forall fun y => κ.contMDiff_map y) (κ.bijective_mfderiv_map _)
    have hFd : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
        (fun p : ℝ × S => F p.1 (κ.map p.2)) (t, x) :=
      ((hFs.comp (ContMDiff.prodMk contMDiff_fst (κ.contMDiff_map.comp contMDiff_snd)))).contMDiffAt
    have hcomp : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × S => hloc.localInverse (F p.1 (κ.map p.2))) (t, x) :=
      ContMDiffAt.comp (g := hloc.localInverse) (t, x) (by
        show ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ hloc.localInverse (F t (κ.map x))
        rw [← hf t x]
        exact hloc.localInverse_contMDiffAt) hFd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hdc.continuousAt.preimage_mem_nhds
      (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)] with p hp
    show d p = hloc.localInverse (F p.1 (κ.map p.2))
    rw [← hf p.1 p.2]
    exact (hloc.localInverse_left_inv hp).symm

end StableMappingClass
