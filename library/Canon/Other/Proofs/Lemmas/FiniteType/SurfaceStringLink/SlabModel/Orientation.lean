import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile
import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation

/-!
# The orientation of a surface under an oriented cylinder

An orientation of the cylinder over a surface restricts to the product of the interior with the
open interval of heights, and so orients the interior.

## Main results

* `Canon.exists_orientation_of_cylinder`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

open SurfaceStringLink (cylinderPoint cylinderPoint_height)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A surface mapped locally diffeomorphically under an oriented cylinder is oriented. -/
theorem exists_orientation_of_cylinder
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) {ι : X → S}
    (hι : IsLocalDiffeomorph (𝓡 2) I ∞ ι) : Nonempty (ManifoldOrientation (𝓡 2) X) := by
  let f : X × openUnitInterval → S × unitInterval :=
    fun p => cylinderPoint (ι p.1) (p.2 : ℝ)
  have hval : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) 1
      (fun p : X × openUnitInterval => (p.2 : ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hι1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) I 1 (fun p : X × openUnitInterval => ι p.1) :=
    (hι.contMDiff.of_le (by simp)).comp contMDiff_fst
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (surfaceCylinderModel I) 1 f := fun p => by
    rw [ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
    exact (hι1 p).prodMk (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).contMDiffAt
      (Icc_mem_nhds p.2.2.1 p.2.2.2)).comp p (hval p))
  have hbij : ∀ p, Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (surfaceCylinderModel I) f p) := by
    intro p
    have hinj : Injective (differential ((𝓡 2).prod 𝓘(ℝ)) (surfaceCylinderModel I) f p) := by
      have hfst : MDifferentiableAt (surfaceCylinderModel I) I
          (Prod.fst : S × unitInterval → S) (f p) :=
        ((ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left _).2
          (contMDiffAt_fst (n := (1 : ℕ∞ω)))).mdifferentiableAt one_ne_zero
      have hsnd : MDifferentiableAt (surfaceCylinderModel I) 𝓘(ℝ)
          (fun q : S × unitInterval => (q.2 : ℝ)) (f p) :=
        ((ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left _).2
          (((contMDiff_subtypeVal_Icc (n := (1 : ℕ∞ω))).contMDiffAt).comp (f p)
            contMDiffAt_snd)).mdifferentiableAt one_ne_zero
      have hfd := (hf p).mdifferentiableAt one_ne_zero
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      unfold differential at hv
      have h1 := mfderiv_comp p hfst hfd
      have h2 := mfderiv_comp p hsnd hfd
      rw [show Prod.fst ∘ f = ι ∘ Prod.fst from rfl,
        mfderiv_comp p (hι.mdifferentiable (by simp) p.1) mdifferentiableAt_fst] at h1
      rw [show (fun q : S × unitInterval => (q.2 : ℝ)) ∘ f =
          Subtype.val ∘ Prod.snd from funext fun q =>
            cylinderPoint_height (ι q.1) (Ioo_subset_Icc_self q.2.2),
        mfderiv_comp p (contMDiff_subtype_val.mdifferentiable one_ne_zero p.2)
          mdifferentiableAt_snd] at h2
      rw [mfderiv_fst] at h1
      rw [mfderiv_snd] at h2
      refine Prod.ext ?_ ?_
      · refine (hι.mfderivToContinuousLinearEquiv (by simp) p.1).injective
          ((congrArg (fun T => T v) h1).trans
            (((congrArg (mfderiv (surfaceCylinderModel I) I Prod.fst (f p)) hv).trans
              (ContinuousLinearMap.map_zero _)).trans (ContinuousLinearEquiv.map_zero _).symm))
      · exact (ManifoldOrientation.bijective_differential_val (I := 𝓘(ℝ))
          openUnitInterval p.2).injective ((congrArg (fun T => T v) h2).trans
            (((congrArg (mfderiv (surfaceCylinderModel I) 𝓘(ℝ)
              (fun q : S × unitInterval => (q.2 : ℝ)) (f p)) hv).trans
                (ContinuousLinearMap.map_zero _)).trans (ContinuousLinearMap.map_zero _).symm))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential ((𝓡 2).prod 𝓘(ℝ)) (surfaceCylinderModel I) f p).toLinearMap)
      (by simp)).1 hinj⟩
  obtain ⟨oX, -⟩ := Skein.exists_thickeningOrientation_eq (o.comap f hf hbij)
  exact ⟨oX⟩

end Canon
