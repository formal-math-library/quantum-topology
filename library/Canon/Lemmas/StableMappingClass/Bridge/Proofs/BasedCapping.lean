/-
A surface with one boundary circle capped by a disc whose circle starts at the base point.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction

/-!
# Based cappings

A compact oriented surface with one boundary circle and a base point on it is capped in the
closed model by a disc whose circle starts at the base point.  The surface has the fundamental
group of the capped surface less the centre of the disc.

## Main definitions

* `StableMappingClass.toPunctured κ`: the surface in the capped surface less the centre.

## Main results

* `StableMappingClass.exists_basedCapping`, `StableMappingClass.exists_boundaryCircle`.
* `StableMappingClass.bijective_map_toPunctured`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- A surface with one boundary circle has a capping in the closed model in which the circle of
the disc starts at a given point of the boundary. -/
theorem exists_basedCapping (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1,
      o.Preserves (QuantumRep.closedModelOrientation g) κ.map ∧
      κ.disc 0 (Surface.circlePlane 1) = κ.map x₀ := by
  obtain ⟨y⟩ : Nonempty (Canon.HandlebodyProfile.Surface g) := inferInstance
  obtain ⟨ι, e, hι, hιi, hιd, hιo, he, hpair, hrange, hbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ : Fin 1 => y)
      (Function.injective_of_subsingleton _) (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ y⟩
  obtain ⟨z₀, hz₀, hz₀x⟩ : ∃ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, e 0 z = ι x₀ := by
    have h : ι x₀ ∈ ι '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hx₀
    rw [hbd, mem_iUnion] at h
    obtain ⟨i, z, hz, hzx⟩ := h
    exact ⟨z, hz, Subsingleton.elim i 0 ▸ hzx⟩
  -- the disc turned
  let a : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm z₀, mem_sphere_zero_iff_norm.2
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 hz₀)⟩
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
      Complex.orthonormalBasisOneI.repr
  have hR : R (Surface.circlePlane 1) = z₀ := by
    have h1 : Surface.circlePlane 1 = Complex.orthonormalBasisOneI.repr (1 : ℂ) := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [Surface.circlePlane]
    rw [h1]
    change Complex.orthonormalBasisOneI.repr (rotation a
      (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr 1))) = z₀
    rw [LinearIsometryEquiv.symm_apply_apply, rotation_apply, mul_one]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z₀
  have hd : ∀ z, HasMFDerivAt (𝓡 2) (𝓡 2) R z
      (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun z => R.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  have himg : ∀ s, (fun i => (e i ∘ R) '' s) = fun i => e i '' (R '' s) := fun s =>
    funext fun i => image_comp _ _ _
  let κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1 :=
    ⟨ι, fun i => e i ∘ R, hι, hιi, hιd,
      fun i => (he i).1.comp R.toContinuousLinearEquiv.contDiff.contMDiff,
      fun i => (he i).2.1.comp R.injective,
      fun i z => by
        rw [mfderiv_comp z ((he i).1.mdifferentiableAt (by simp)) (hd z).mdifferentiableAt,
          (hd z).mfderiv]
        exact ((he i).2.2.1 _).comp R.toContinuousLinearEquiv.bijective,
      Subsingleton.pairwise, by
        rw [hrange, show (⋃ i, (e i ∘ R) '' ball 0 1) = ⋃ i, e i '' (R '' ball 0 1) from
          congrArg iUnion (himg _), LinearIsometryEquiv.image_ball, map_zero], by
        rw [hbd, show (⋃ i, (e i ∘ R) '' sphere 0 1) = ⋃ i, e i '' (R '' sphere 0 1) from
          congrArg iUnion (himg _), LinearIsometryEquiv.image_sphere, map_zero]⟩
  exact ⟨κ, hιo, show e 0 (R (Surface.circlePlane 1)) = ι x₀ by rw [hR, hz₀x]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (κ : QuantumRep.Capping S X 1)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The open disc is the complement of the surface. -/
theorem range_map_eq : range κ.map = (κ.disc 0 '' ball 0 1)ᶜ := by
  rw [κ.range_map, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary is the circle of the disc. -/
theorem image_boundary_eq : κ.map '' (𝓡∂ 2).boundary S = κ.disc 0 '' sphere 0 1 := by
  rw [κ.image_boundary, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The circle of the disc, in the surface. -/
theorem exists_boundaryCircle [CompactSpace S] [T2Space X] :
    ∃ c : C(Circle, S), Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
      ∀ z, κ.map (c z) = κ.disc 0 (Surface.circlePlane z) := by
  have hcirc : ∀ z, ∃ b ∈ (𝓡∂ 2).boundary S, κ.map b = κ.disc 0 (Surface.circlePlane z) := by
    intro z
    have h : κ.disc 0 (Surface.circlePlane z) ∈ κ.disc 0 '' sphere 0 1 :=
      mem_image_of_mem _ (by simp [Surface.norm_circlePlane])
    rwa [← image_boundary_eq κ] at h
  choose b hb hιb using hcirc
  have hbc : Continuous b := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff,
      show κ.map ∘ b = κ.disc 0 ∘ Surface.circlePlane from funext hιb]
    exact (κ.contMDiff_disc 0).continuous.comp Surface.continuous_circlePlane
  refine ⟨⟨b, hbc⟩, fun u v huv => ?_, Subset.antisymm (range_subset_iff.2 hb) fun y hy => ?_,
    hιb⟩
  · exact Surface.injective_circlePlane
      (κ.injective_disc 0 ((hιb u).symm.trans ((congrArg κ.map huv).trans (hιb v))))
  · have h : κ.map y ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hy
    rw [image_boundary_eq κ] at h
    obtain ⟨z, hz, hzy⟩ := h
    obtain ⟨w, rfl⟩ : z ∈ range Surface.circlePlane := by
      rw [Surface.range_circlePlane]
      simpa using hz
    exact ⟨w, κ.injective_map ((hιb w).trans hzy)⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The surface misses the centre. -/
theorem map_ne_centre (x : S) : κ.map x ∈ ({κ.disc 0 0}ᶜ : Set X) := fun h => by
  have := κ.one_le_norm_of_eq (i := 0) (z := 0) (mem_singleton_iff.1 h)
  norm_num at this

/-- The surface in the capped surface less the centre of the disc. -/
def toPunctured : C(S, ({κ.disc 0 0}ᶜ : Set X)) :=
  ⟨fun x => ⟨κ.map x, map_ne_centre κ x⟩, κ.contMDiff_map.continuous.subtype_mk _⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The surface has the fundamental group of the capped surface less the centre. -/
theorem bijective_map_toPunctured [CompactSpace S] [T2Space X] (x : S) :
    Bijective (FundamentalGroup.map (toPunctured κ) x) := by
  have hemb : IsOpenEmbedding (κ.disc 0) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))
  let e : S ≃ₜ ((κ.disc 0 '' ball 0 1)ᶜ : Set X) :=
    κ.isClosedEmbedding_map.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_map_eq κ))
  let eC : C(S, ((κ.disc 0 '' ball 0 1)ᶜ : Set X)) := ⟨e, e.continuous⟩
  have he : Bijective (FundamentalGroup.map eC x) := FundamentalGroup.map_homeomorph_bijective e x
  have hb := Canon.bijective_map_compl_image_ball hemb (eC x)
  have h1 : ∀ a, FundamentalGroup.map (toPunctured κ) x a =
      FundamentalGroup.map (Canon.complBallToPunctured (κ.disc 0)) (eC x)
        (FundamentalGroup.map eC x a) := fun a =>
    FundamentalGroup.map_comp_apply (Canon.complBallToPunctured (κ.disc 0)) eC x a
  refine ⟨fun a b hab => he.1 (hb.1 (by rw [← h1, ← h1, hab])), fun c => ?_⟩
  obtain ⟨b, rfl⟩ := hb.2 c
  obtain ⟨a, rfl⟩ := he.2 b
  exact ⟨a, h1 a⟩

end StableMappingClass
