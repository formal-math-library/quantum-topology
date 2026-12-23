import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Surgeries with known result

Surgery along the meridian gives the space back, and in the standard genus one splitting of the
3-sphere the slopes `1 / n` of the unknot give the 3-sphere again.
-/

noncomputable section

open Topology

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- Surgery along a tube, given by a homeomorphism onto the exterior of a second tube: the slope
is that of the curve carried to the meridian of the second tube. -/
theorem IsTube.isDehnSurgery_of_homeomorph_exterior {Y : Type*} [TopologicalSpace Y] [T2Space X]
    [T2Space Y] (h : IsTube τ) {σ : SolidTorus → Y} (hσ : IsTube σ)
    (φ : knotExterior τ ≃ₜ knotExterior σ) (g : Torus ≃ₜ Torus)
    (hφ : ∀ t, φ (h.isTubeFamily.boundaryTorus () t) = hσ.isTubeFamily.boundaryTorus () (g t))
    (s : Slope) (hs : s.IsRepresentedBy (g ⁻¹' SolidTorus.meridian)) :
    IsDehnSurgery τ s Y := by
  refine ⟨h.isTubeFamily, fun x => (φ x : Y), fun _ => σ, ?_⟩
  have hval : ∀ t, (φ (h.isTubeFamily.boundaryTorus () t) : Y) = σ (boundaryMap (g t)) :=
    fun t => congrArg Subtype.val (hφ t)
  have hbd : Set.range (fun x => (φ x : Y)) = knotExterior σ := by
    rw [show (fun x => (φ x : Y)) = Subtype.val ∘ φ from rfl, φ.surjective.range_comp,
      Subtype.range_coe]
  refine
    { isEmbedding := fun _ => ?_
      isClosedEmbedding := hσ.isClosed_knotExterior.isClosedEmbedding_subtypeVal.comp
        φ.isClosedEmbedding
      isClosedEmbedding_solidTorus := fun _ => hσ.isEmbedding.continuous.isClosedEmbedding
        hσ.isEmbedding.injective
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      union_eq_univ := by rw [Set.iUnion_const, hbd, hσ.knotExterior_union_range]
      inter_eq := fun _ => by rw [hbd, hσ.knotExterior_inter_range]
      image_torus := fun _ => ?_
      meridian_slope := fun _ => ?_ }
  · exact IsEmbedding.of_comp ((h.isEmbedding.continuous.comp continuous_boundaryMap).subtype_mk _)
      continuous_subtype_val (h.isEmbedding.comp
        (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding)
  · rw [← Set.range_comp, SolidTorus.boundary, ← Set.range_comp]
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨g t, (hval t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨g.symm t, (hval _).trans (by rw [g.apply_symm_apply]; rfl)⟩
  · convert hs using 1
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply, hval]
    exact ⟨fun ⟨u, hu, e⟩ => boundaryMap_injective (hσ.isEmbedding.injective e) ▸ hu,
      fun ht => ⟨g t, ht, rfl⟩⟩

/-- Surgery along a tube, given by a self-homeomorphism of the exterior: the slope is that of
the curve carried to the meridian. -/
theorem IsTube.isDehnSurgery_of_homeomorph [T2Space X] (h : IsTube τ)
    (φ : knotExterior τ ≃ₜ knotExterior τ) (g : Torus ≃ₜ Torus)
    (hφ : ∀ t, φ (h.isTubeFamily.boundaryTorus () t) = h.isTubeFamily.boundaryTorus () (g t))
    (s : Slope) (hs : s.IsRepresentedBy (g ⁻¹' SolidTorus.meridian)) :
    IsDehnSurgery τ s X :=
  h.isDehnSurgery_of_homeomorph_exterior h φ g hφ s hs

/-- Surgery along the meridian gives the space back. -/
theorem IsTube.isDehnSurgery_meridian [T2Space X] (h : IsTube τ) :
    IsDehnSurgery τ Slope.meridian X :=
  h.isDehnSurgery_of_homeomorph (Homeomorph.refl _) (Homeomorph.refl _) (fun _ => rfl) _
    (Slope.ofCoprime_isRepresentedBy isCoprime_one_left meridian_eq_range_torusCurve)

/-- Surgery on the unknot along `μ - n λ` gives the 3-sphere: the Rolfsen twist. -/
theorem isDehnSurgery_standardTube_twist (n : ℤ) :
    IsDehnSurgery standardTube (Slope.ofCoprime 1 (-n) isCoprime_one_left) SphereThree := by
  have hemb : IsEmbedding (planeSwap ∘ standardTube) :=
    planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding
  let η : SolidTorus ≃ₜ knotExterior standardTube :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr knotExterior_standardTube.symm)
  refine isTube_standardTube.isDehnSurgery_of_homeomorph
    (η.symm.trans ((solidTorusTwist n).trans η)) (torusTwist n) (fun t => ?_) _ ?_
  · have hη : ∀ u : Torus, η (boundaryMap u) =
        isTube_standardTube.isTubeFamily.boundaryTorus () (u.2, u.1) := fun u =>
      Subtype.ext (planeSwap_standardTube_boundaryMap u.1 u.2)
    have h1 : η.symm (isTube_standardTube.isTubeFamily.boundaryTorus () t) =
        boundaryMap (t.2, t.1) := by
      rw [η.symm_apply_eq, hη]
    have h2 : solidTorusTwist n (boundaryMap (t.2, t.1)) = boundaryMap (t.2, t.2 ^ n * t.1) :=
      Prod.ext rfl (Subtype.ext (by simp [solidTorusTwist, boundaryMap]))
    simp only [Homeomorph.trans_apply, h1, h2, hη]
    rfl
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext ⟨a, b⟩
    show b ^ n * a = 1 ↔ _
    constructor
    · intro h
      exact ⟨b, by simp [torusCurve, eq_inv_of_mul_eq_one_right h]⟩
    · rintro ⟨u, hu⟩
      simp only [torusCurve, ContinuousMap.coe_mk, zpow_one, Prod.mk.injEq] at hu
      rw [← hu.1, ← hu.2, ← zpow_add, add_neg_cancel, zpow_zero]

/-- Two solid tori glued meridian to longitude make the 3-sphere. -/
theorem isDehnFilling_sphereThree_longitude :
    IsDehnFilling (fun _ : Unit => boundaryMap)
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) SphereThree := by
  have hswap : IsEmbedding (planeSwap ∘ standardTube) :=
    planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding
  have hbd : (planeSwap ∘ standardTube) '' SolidTorus.boundary =
      standardTube '' SolidTorus.boundary := by
    simp only [SolidTorus.boundary, ← Set.range_comp]
    ext x
    constructor <;> rintro ⟨⟨z, w⟩, rfl⟩ <;> exact ⟨(w, z), by
      simp only [Function.comp_apply, planeSwap_standardTube_boundaryMap]⟩
  refine ⟨standardTube, fun _ => planeSwap ∘ standardTube,
    { isEmbedding := fun _ =>
        (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding
      isClosedEmbedding := isTube_standardTube.isEmbedding.continuous.isClosedEmbedding
        isTube_standardTube.isEmbedding.injective
      isClosedEmbedding_solidTorus := fun _ => hswap.continuous.isClosedEmbedding hswap.injective
      disjoint := fun i k hik => absurd (Subsingleton.elim i k) hik
      union_eq_univ := by
        rw [Set.iUnion_const, ← knotExterior_standardTube, Set.union_comm,
          isTube_standardTube.knotExterior_union_range]
      inter_eq := fun _ => by
        rw [hbd, ← knotExterior_standardTube, Set.inter_comm,
          isTube_standardTube.knotExterior_inter_range]
      image_torus := fun _ => by rw [hbd]; rfl
      meridian_slope := fun _ => Slope.ofCoprime_isRepresentedBy _ ?_ }⟩
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply, torusCurve,
    ContinuousMap.coe_mk, Set.mem_range, zpow_zero, zpow_one, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, d⟩, hc, e⟩
    rw [planeSwap_standardTube_boundaryMap] at e
    have := boundaryMap_injective (isTube_standardTube.isEmbedding.injective e)
    simp only [SolidTorus.meridian, Set.mem_ofPred_eq] at hc
    exact ⟨a, rfl, by rw [← hc]; exact (Prod.mk.inj this).2⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨(1, u), rfl, planeSwap_standardTube_boundaryMap 1 u⟩

end Canon
