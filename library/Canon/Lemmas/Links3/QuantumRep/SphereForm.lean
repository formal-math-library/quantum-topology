/-
A Hermitian form on the state space of the sphere for which mirror images are adjoint.
-/
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Lemmas.WRT.SkeinHermitianFormLaws
import Canon.Lemmas.WRT.SphereForm
import Canon.Lemmas.WRT.SphereKink
import Canon.Lemmas.WRT.SphereSplitting

/-!
# The Hermitian form of the sphere

The splitting of the 3-sphere into two hemispheres gives the 2-sphere a state space spanned by the
empty link. At a parameter of absolute value one it has a non-degenerate Hermitian form in which the
operator of the mirror image of a link is adjoint to the operator of the link.

## Main results

* `Published3.QuantumRep.exists_adjoint_form_sphere`: the form.
-/

open scoped Manifold ContDiff
open Metric Skein WRT QuantumRep

noncomputable section

namespace Published3.QuantumRep

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- At a parameter of absolute value one some splitting of the 3-sphere along the 2-sphere has a
non-degenerate Hermitian form for which mirror images of links are adjoint and the empty link has
the norm one. -/
theorem exists_adjoint_form_sphere {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧ B.Nondegenerate ∧
      (∀ L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ),
        (L' : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)) =
            Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set _) →
          ∀ v w, B (skeinOperator s ℂ A (SkeinModule.mk
              (thickenedOrientation (Manifold.sphereOrientation 2)) ℂ A L) v) w =
            B v (skeinOperator s ℂ A (SkeinModule.mk
              (thickenedOrientation (Manifold.sphereOrientation 2)) ℂ A L') w)) ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨oN, hoN⟩ := Hemisphere.exists_preserves_bicollar (Manifold.sphereOrientation 2) v
  let s : HeegaardSplitting (Manifold.sphereOrientation 2) 0 :=
    HeegaardSplitting.ofIsHeegaardSplitting oN (Hemisphere.lower v) (Hemisphere.upper v)
      (Hemisphere.bicollar v) (Hemisphere.isHeegaardSplitting v)
      (Hemisphere.isLocalDiffeomorph_bicollar v) (Hemisphere.injective_bicollar v) hoN
      (Hemisphere.image_bicollar_zero v)
      (fun p t ht => (Hemisphere.inner_bicollar_neg_iff v (p, t)).2 ht)
      fun p t ht => (Hemisphere.inner_bicollar_pos_iff v (p, t)).2 ht
  obtain ⟨r, hr, hinj, hor, hrb⟩ := Hemisphere.exists_reflection v hoN
  obtain ⟨ζ, hζe, hζ, -⟩ := s.exists_sphereValue ℂ A
  have hspan : ∀ w, w = ζ w • BHMVSpace.ofLink s ℂ A ∅ := fun w => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) w
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (Hemisphere.span_mk_empty (R := ℂ) v (show s.lower = Hemisphere.lower v from rfl)
        s.lowerOrientation A ▸ Submodule.mem_top :
          u ∈ Submodule.span ℂ {SkeinModule.mk s.lowerOrientation ℂ A ∅})
    change a • BHMVSpace.ofLink s ℂ A ∅ =
      ζ (a • BHMVSpace.ofLink s ℂ A ∅) • BHMVSpace.ofLink s ℂ A ∅
    rw [map_smul, hζe, smul_eq_mul, mul_one]
  have hval := s.sphereValue_mirrorConj hr hinj hor hrb hA hζ
  obtain ⟨B, hherm, -, hB⟩ := s.exists_mirror_form hspan hA hval 1
  have hleft : B.SeparatingLeft := fun v hv => by
    have h := hv (BHMVSpace.ofLink s ℂ A ∅)
    rw [hB, hζe] at h
    rw [hspan v, show ζ v = 0 by simpa using h, zero_smul]
  refine ⟨s, B, hherm, ⟨hleft, fun w hw => hleft w fun v => by rw [hherm v w, hw, map_zero]⟩,
    fun L L' hL v w => ?_, by rw [hB, hζe]; simp⟩
  have hL' := hval (SkeinModule.mk (thickenedOrientation (Manifold.sphereOrientation 2)) ℂ A L)
  rw [mirrorConj_mk _ hA hL] at hL'
  have hop : ∀ (T : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A) (w),
      ζ (T w) = ζ w * ζ (T (BHMVSpace.ofLink s ℂ A ∅)) := fun T w => by
    conv_lhs => rw [hspan w]
    rw [T.map_smul, ζ.map_smul, smul_eq_mul]
  rw [hB, hB, hop _ v, hop _ w, hL']
  simp only [map_mul, starRingEnd_self_apply]
  ring

end Published3.QuantumRep
