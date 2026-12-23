import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel

/-!
# Critical values of a function on a curve

On the curve where a map to the plane is zero and regular almost every value of a third function
is taken with the three functions independent.

## Main results

* `Canon.volume_image_dependent_eq_zero`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- On the regular zeros of a map to the plane the values of a function at which it is not
independent of the map form a null set. -/
theorem volume_image_dependent_eq_zero [SecondCountableTopology N] {f : N → ℝ × ℝ} {s : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    volume (s '' {x | f x = 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x) ∧
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (f y, s y)) x)}) = 0 := by
  refine measure_image_eq_zero_of_locally s fun z hz => ?_
  set c := extChartAt (𝓡 3) z
  refine ⟨c.source, extChartAt_source_mem_nhds z, ?_⟩
  have hT : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 3) z
  have hcs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) z
  set F : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := f ∘ c.symm
  set S : EuclideanSpace ℝ (Fin 3) → ℝ := s ∘ c.symm
  have hF : ContDiffOn ℝ ∞ F c.target := (hf.comp_contMDiffOn hcs).contDiffOn
  have hS : ContDiffOn ℝ ∞ S c.target := (hs.comp_contMDiffOn hcs).contDiffOn
  set O : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (c.target ∩ fderiv ℝ F ⁻¹' {L | Surjective L}) ×ˢ univ
  have hO : IsOpen O := ((hF.continuousOn_fderiv_of_isOpen hT (by simp)).isOpen_inter_preimage hT
    isOpen_setOf_surjective).prod isOpen_univ
  set Φ : EuclideanSpace ℝ (Fin 3) × ℝ → (ℝ × ℝ) × ℝ := fun p => (F p.1, S p.1 - p.2)
  have hsub : O ⊆ c.target ×ˢ univ := fun p hp => ⟨hp.1.1, hp.2⟩
  have hΦ : ContDiffOn ℝ ∞ Φ O :=
    (((hF.comp contDiffOn_fst fun p hp => hp.1).prodMk
      ((hS.comp contDiffOn_fst fun p hp => hp.1).sub contDiffOn_snd))).mono hsub
  have hdΦ : ∀ v t, v ∈ c.target → HasFDerivAt Φ
      (((fderiv ℝ F v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
        ((fderiv ℝ S v).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
      (v, t) := fun v t hv => by
    have h1 := ((hF.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hv)).hasFDerivAt
    have h2 := ((hS.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hv)).hasFDerivAt
    exact (h1.comp (v, t) (f := Prod.fst) hasFDerivAt_fst).prodMk
      ((h2.comp (v, t) (f := Prod.fst) hasFDerivAt_fst).sub hasFDerivAt_snd)
  have hsurj : ∀ p ∈ O, Φ p = 0 → Surjective (fderiv ℝ Φ p) := fun p hp _ => by
    rw [(hdΦ p.1 p.2 hp.1.1).fderiv]
    rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := hp.1.2 a
    exact ⟨(u, fderiv ℝ S p.1 u - b), Prod.ext hu (sub_sub_cancel _ _)⟩
  refine measure_mono_null ?_ (measure_setOf_singular_solution_eq_zero
    (X := EuclideanSpace ℝ (Fin 3)) volume
    (by simp) hO (hΦ.of_le (by simp)) hsurj)
  rintro _ ⟨x, ⟨⟨hx0, hxf, hxs⟩, hxc⟩, rfl⟩
  have hv : c x ∈ c.target := c.map_source hxc
  have hsymm : c.symm (c x) = x := c.left_inv hxc
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) c.symm (c x)
  have hA : Surjective A := by
    have hinv := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (x := z) hv)
    rw [show range (𝓡 3) = univ from ModelWithCorners.range_eq_univ _, mfderivWithin_univ] at hinv
    exact hinv.bijective.surjective
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G → fderiv ℝ (G ∘ c.symm) (c x) =
        (mfderiv (𝓡 3) 𝓘(ℝ, V) G x : EuclideanSpace ℝ (Fin 3) →L[ℝ] V).comp A :=
      fun {V} _ _ {G} hG => by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (c.symm (c x)) := (hG _).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv, mfderiv_comp (c x) h1
      ((hcs.contMDiffAt (hT.mem_nhds hv)).mdifferentiableAt (by simp)), hsymm]
    rfl
  refine ⟨c x, ⟨⟨hv, ?_⟩, trivial⟩, ?_, ?_⟩
  · show Surjective (fderiv ℝ F (c x))
    rw [hcomp hf]
    exact hxf.comp hA
  · exact Prod.ext (show f (c.symm (c x)) = 0 by rw [hsymm, hx0])
      (show s (c.symm (c x)) - s x = 0 by rw [hsymm, sub_self])
  · rw [(hdΦ _ _ hv).fderiv]
    by_contra hall
    refine hxs fun y => ?_
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ := (fderiv ℝ F (c x)).prod (fderiv ℝ S (c x))
    have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      by_contra hw0
      exact hall ⟨w, hw0, Prod.ext (congrArg Prod.fst hw :)
        (show fderiv ℝ S (c x) w - 0 = 0 by rw [sub_zero]; exact congrArg Prod.snd hw)⟩
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj y
    have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun q => (f q, s q)) x
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ).prod
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) :=
      ⟨((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.1.prodMk
        ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt.1,
        ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2.prodMk
        ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
    refine ⟨A w, ?_⟩
    rw [hd.mfderiv, ← hw]
    show _ = (fderiv ℝ (f ∘ c.symm) (c x) w, fderiv ℝ (s ∘ c.symm) (c x) w)
    rw [hcomp hf, hcomp hs]
    rfl

end Canon

end
