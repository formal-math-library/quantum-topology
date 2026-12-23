import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Manifold.Sphere.ChartOrientation
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Oriented tubes as tubes

An oriented tube restricts to a tube with the same core: Seifert framed if it is, and, in the
three-sphere, orientation preserving.

## Main results

* `Port.IsSeifertFramedTube.isSeifertFramed_restrict`
* `Port.IsOrientedTube.isOrientationPreservingTube_restrict`
-/

noncomputable section

open Topology Module Filter
open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- A Seifert-framed tube restricts to a Seifert-framed solid torus about the same knot. -/
theorem IsSeifertFramedTube.isSeifertFramed_restrict (h : IsSeifertFramedTube o K τ) :
    IsSeifertFramed (fun p : SolidTorus => τ (p.1, p.2)) ∧
      tubeCore (fun p : SolidTorus => τ (p.1, p.2)) = K := by
  obtain ⟨hτ, hl⟩ := h
  have hK : tubeCore (fun p : SolidTorus => τ (p.1, p.2)) = K := hτ.range_core
  refine ⟨⟨⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩, ?_⟩, hK⟩
  subst hK
  exact hl

/-- An oriented tube in the 3-sphere restricts to an orientation-preserving solid torus. -/
theorem IsOrientedTube.isOrientationPreservingTube_restrict {K : Set SphereThree}
    {τ : Circle × ℂ → SphereThree}
    (h : IsOrientedTube (ManifoldOrientation.sphere 3) K τ) :
    IsOrientationPreservingTube fun p : SolidTorus => τ (p.1, p.2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  refine ⟨τ, h.isOpenEmbedding, fun _ => rfl, fun v hv => ?_⟩
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u => ofSphereThree (τ (solidTorusCoord u))
  show IsOrientationPreservingAt g v
  have hcoord : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ solidTorusCoord := by
    refine (contMDiff_circleExp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff).prodMk ?_
    refine ContDiff.contMDiff ?_
    have : (fun u : EuclideanSpace ℝ (Fin 3) => (⟨u 1, u 2⟩ : ℂ)) =
        fun u => ((u 1 : ℝ) : ℂ) + (u 2 : ℝ) * Complex.I := funext fun u => by
      apply Complex.ext <;> simp
    rw [this]
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => ((u i : ℝ) : ℂ) :=
      fun i => Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (hp 1).add ((hp 2).mul contDiff_const)
  have hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) :=
    h.isLocalDiffeomorph.contMDiff.comp hcoord
  have hτd : MDifferentiableAt (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v :=
    hτ.mdifferentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g v := by
    have h1 : DifferentiableAt ℝ (fun u => (τ (solidTorusCoord u)).1) v :=
      mdifferentiableAt_iff_differentiableAt.1
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).comp v hτd)
    show DifferentiableAt ℝ (stereographicExtension ∘ fun u => (τ (solidTorusCoord u)).1) v
    exact (differentiableAt_stereographicExtension (x := (τ (solidTorusCoord v)).1)
      (fun e => hv ((SphereThree.eq_northPole_iff _).2 e))).comp v h1
  have hev : toSphereThree ∘ g =ᶠ[𝓝 v] τ ∘ solidTorusCoord := by
    filter_upwards [hτ.continuous.continuousAt.eventually_ne hv] with u hu
    exact toSphereThree_ofSphereThree hu
  obtain ⟨he, hframe⟩ := h.orientation v
  have hgT : PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
      (toSphereThree ∘ g) v := by
    refine PreservesOrientationAt.congr ?_ hev
    have hb : Function.Bijective (differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v) := by
      obtain ⟨f, hf, -, hpos⟩ := hframe
      have hli : LinearIndependent ℝ fun i => differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v
          (EuclideanSpace.single (Fin.cast he i) 1) := by
        by_contra hni
        exact hpos.ne' (f.map_linearDependent _ hni)
      have hsurj : Function.Surjective
          (differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v).toLinearMap := by
        rw [← LinearMap.range_eq_top, eq_top_iff,
          ← hli.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      exact ⟨(LinearMap.injective_iff_surjective
        (f := (differential (𝓡 3) (𝓡 3) (τ ∘ solidTorusCoord) v).toLinearMap)).2 hsurj, hsurj⟩
    refine (preservesOrientationAt_or_neg hb).resolve_right fun hn => ?_
    have := isPositiveFrame_differential_single hn
    exact hframe.not_neg this
  have hPg : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) g v :=
    PreservesOrientationAt.of_comp_left (preservesOrientationAt_toSphereThree (g v)) hgT
      (contMDiff_toSphereThree.mdifferentiableAt (by simp)) hgd.mdifferentiableAt
  have hdet : 0 < LinearMap.det (fderiv ℝ g v).toLinearMap := by
    have := (preservesOrientation_self_iff_det_pos _ _).1 hPg
    rwa [differential, mfderiv_eq_fderiv] at this
  have hL : HasFDerivAt g (fderiv ℝ g v) v := hgd.hasFDerivAt
  let L := ((fderiv ℝ g v).toLinearMap.equivOfDetNeZero hdet.ne').toContinuousLinearEquiv
  refine (isOrientationPreservingAt_iff_det_pos (L := L) hL ?_).2 hdet
  filter_upwards [hτ.continuous.continuousAt.eventually_ne hv] with u hu
  exact (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hu)).comp
    hτ.continuous.continuousAt

end Port

end
