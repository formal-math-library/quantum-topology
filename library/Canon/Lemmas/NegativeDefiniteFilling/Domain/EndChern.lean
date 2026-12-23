/-
The first Chern class of an almost complex pair along a framed map.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.EndClass
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Chern

/-!
# The first Chern class along a framed map

Complex structures read in a positive frame of a four-manifold along a map are a map to the space
of the complex structures of `ℝ³ × ℝ`.  The planes of the structures have a first Chern class that
does not depend on the frame, and it is the pull-back of one class of that space.  For positive
structures the map is homotopic to the one through the sphere of directions.

## Main results

* `FloerAnalysis.IsTubeReading.chernClass_planes_eq`: independence of the frame.
* `FloerAnalysis.exists_map_isChernClass_eq`: the class through the direction.
-/

open Set Function Module
open scoped Manifold ContDiff Topology
open FloerAnalysis.LoopSurgery AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {Z : Type} [TopologicalSpace Z] {b : Z → X} {b' : Z → X'}
  {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}
  {A' : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b' z)}
  {n m : ℕ} {ι : X → EuclideanSpace ℝ (Fin n)} {ι' : X' → EuclideanSpace ℝ (Fin m)}

/-- A complex structure of `ℝ³ × ℝ` squares to `-1`. -/
theorem LoopSurgery.TubeStructure.sq (M : TubeStructure) (v : TubeVector) :
    M.1 (M.1 v) = -v := by
  simpa using congrArg (fun J : TubeVector →L[ℝ] TubeVector => J v) M.2

namespace IsTubeReading

/-- The map along which a frame is given is continuous. -/
theorem continuous_base (h : IsTubeReading oX b A) : Continuous b :=
  (FiberBundle.continuous_proj _ _).comp
    (h.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun z => (⟨b z, A z 0⟩ : TangentBundle (𝓡∂ 4) X))

/-- A written structure is continuous on continuous fields. -/
theorem continuousAt_tubeWrite (h : IsTubeReading oX b A) (M : C(Z, TubeStructure))
    (u : ∀ z, TangentSpace (𝓡∂ 4) (b z)) (z₀ : Z)
    (hu : ContinuousAt (fun z => (⟨b z, u z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt
      (fun z => (⟨b z, tubeWrite (A z) (M z).1 (u z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := by
  rw [← continuousWithinAt_univ] at hu ⊢
  exact h.continuousWithinAt_tubeWrite
    (continuous_subtype_val.comp M.continuous).continuousWithinAt hu

/-- The planes of a family of structures written in a frame. -/
def planes (h : IsTubeReading oX b A) (M : C(Z, TubeStructure)) (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) : PlaneFamily Z n :=
  tangentPlanes (fun z => tubeWrite (A z) (M z).1) (fun z => h.tubeWrite_sq z (M z).sq)
    (h.continuousAt_tubeWrite M) h.continuous_base hι hinj

/-- **The first Chern class of the planes does not depend on the frame.** -/
theorem chernClass_planes_eq [SecondCountableTopology Z] (h : IsTubeReading oX b A)
    (h' : IsTubeReading oX' b' A') (M : C(Z, TubeStructure)) (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) (hι' : ContMDiff (𝓡∂ 4) (𝓡 m) ∞ ι')
    (hinj' : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 m) ι' x)) :
    (h.planes M hι hinj).chernClass ℤ = (h'.planes M hι' hinj').chernClass ℤ := by
  -- a vector of coordinates under the complexified differentials
  let p : ∀ z, TubeVector → Fin n → ℂ := fun z v =>
    complexifiedDiff ι (tubeWrite (A z) (M z).1) (A z v)
  let q : ∀ z, TubeVector → Fin m → ℂ := fun z v =>
    complexifiedDiff ι' (tubeWrite (A' z) (M z).1) (A' z v)
  have hp : ∀ v, Continuous fun z => p z v := fun v => continuous_iff_continuousAt.2 fun z₀ => by
    have hv : ContinuousAt (fun z => (⟨b z, A z v⟩ : TangentBundle (𝓡∂ 4) X)) z₀ :=
      (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact continuousAt_complexifiedDiff (J := fun z => tubeWrite (A z) (M z).1) hι hv
      (h.continuousAt_tubeWrite M _ z₀ hv)
  have hq : ∀ v, Continuous fun z => q z v := fun v => continuous_iff_continuousAt.2 fun z₀ => by
    have hv : ContinuousAt (fun z => (⟨b' z, A' z v⟩ : TangentBundle (𝓡∂ 4) X')) z₀ :=
      (h'.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact continuousAt_complexifiedDiff (J := fun z => tubeWrite (A' z) (M z).1) hι' hv
      (h'.continuousAt_tubeWrite M _ z₀ hv)
  -- complex combinations of coordinates
  let u : Z → TubeVector → TubeVector → ℂ × ℂ → TubeVector := fun z v w c =>
    c.1.re • v + c.1.im • (M z).1 v + c.2.re • w + c.2.im • (M z).1 w
  have hu : ∀ z v w c, A z (u z v w c) =
      combThrough (tubeWrite (A z) (M z).1) (A z v) (A z w) c := fun z v w c => by
    simp only [u, combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      h.tubeWrite_apply]
  have hu' : ∀ z v w c, A' z (u z v w c) =
      combThrough (tubeWrite (A' z) (M z).1) (A' z v) (A' z w) c := fun z v w c => by
    simp only [u, combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      h'.tubeWrite_apply]
  have hpu : ∀ z v w c, p z (u z v w c) = c.1 • p z v + c.2 • p z w := fun z v w c => by
    show complexifiedDiff ι _ (A z (u z v w c)) = _
    rw [hu, complexifiedDiff_combThrough (h.tubeWrite_sq z (M z).sq)]
  have hqu : ∀ z v w c, q z (u z v w c) = c.1 • q z v + c.2 • q z w := fun z v w c => by
    show complexifiedDiff ι' _ (A' z (u z v w c)) = _
    rw [hu', complexifiedDiff_combThrough (h'.tubeWrite_sq z (M z).sq)]
  refine PlaneFamily.chernClass_eq_of_linked _ _ (fun z => range fun v => (p z v, q z v))
    (fun z => ?_) (fun z => ?_) fun z₀ => ?_
  · rw [← range_comp]
    exact ((h.bijective z).2.range_comp (complexifiedDiff ι (tubeWrite (A z) (M z).1))).symm
  · rw [← range_comp]
    exact ((h'.bijective z).2.range_comp (complexifiedDiff ι' (tubeWrite (A' z) (M z).1))).symm
  obtain ⟨v', w', hvw⟩ := exists_plucker_complexifiedDiff_ne_zero
    (J := tubeWrite (A z₀) (M z₀).1) hinj (h.tubeWrite_sq z₀ (M z₀).sq)
  obtain ⟨v, rfl⟩ := (h.bijective z₀).2 v'
  obtain ⟨w, rfl⟩ := (h.bijective z₀).2 w'
  have hc : Continuous fun z => plucker (p z v) (p z w) :=
    continuous_pi fun i => continuous_pi fun k =>
      (((continuous_apply i).comp (hp v)).mul ((continuous_apply k).comp (hp w))).sub
        (((continuous_apply k).comp (hp v)).mul ((continuous_apply i).comp (hp w)))
  refine ⟨{z | plucker (p z v) (p z w) ≠ 0}, isOpen_ne_fun hc continuous_const, hvw,
    fun z => p z v, fun z => p z w, fun z => q z v, fun z => q z w,
    ⟨(hp v).continuousOn, (hp w).continuousOn, (hq v).continuousOn, (hq w).continuousOn⟩,
    fun z hz => ?_⟩
  have hbij := bijective_combThrough (h.tubeWrite_sq z (M z).sq) hz
  refine ⟨hz, plucker_ne_zero_iff.2 fun a c hac => ?_, ?_⟩
  · rw [← hqu z v w (a, c)] at hac
    have h0 : u z v w (a, c) = 0 := (h'.bijective z).1
      (complexifiedDiff_injective hinj' (by
        rw [map_zero, map_zero]
        exact hac))
    have h1 := hu z v w (a, c)
    rw [h0, map_zero] at h1
    exact Prod.ext_iff.1 (hbij.1 (h1.symm.trans (map_zero _).symm))
  · have hsurj : Surjective (u z v w) := fun x => by
      obtain ⟨c, hc⟩ := hbij.2 (A z x)
      exact ⟨c, (h.bijective z).1 ((hu z v w c).trans hc)⟩
    refine (hsurj.range_comp _).symm.trans (congrArg range (funext fun c => ?_))
    exact Prod.ext (hpu z v w c) (hqu z v w c)

/-- The planes of a family of structures are those of all structures at one point, pulled back. -/
theorem exists_chernClass_planes_eq [SecondCountableTopology Z] [Nonempty Z]
    (h : IsTubeReading oX b A) (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) :
    ∃ κ : singularCohomologyB ℤ TubeStructure ℤ 2, ∀ M : C(Z, TubeStructure),
      (h.planes M hι hinj).chernClass ℤ = singularCohomologyB.map ℤ ℤ 2 M κ := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have h₁ : IsTubeReading oX (fun _ : TubeStructure => b z₀) fun _ => A z₀ :=
    h.comp continuous_const
  have h₂ : IsTubeReading oX (fun _ : Z => b z₀) fun _ => A z₀ := h.comp continuous_const
  refine ⟨(h₁.planes (ContinuousMap.id _) hι hinj).chernClass ℤ, fun M => ?_⟩
  rw [h.chernClass_planes_eq h₂ M hι hinj hι hinj, ← PlaneFamily.chernClass_comap,
    show h₂.planes M hι hinj = (h₁.planes (ContinuousMap.id _) hι hinj).comap M from
      PlaneFamily.eq_of_plane rfl]

end IsTubeReading

variable {Y : Type} [TopologicalSpace Y] {j : C(Y, X)}
  {B : ∀ y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)} (S : AlmostComplexPair oX)
  (h : IsTubeReading oX j B) (hP : ∀ y, j y ∉ S.punctures)

/-- The structures of a pair along a framed map, read in the frame. -/
def AlmostComplexPair.readStructure : C(Y, TubeStructure) :=
  ⟨fun y => ⟨tubeRead (B y) (S.J (j y)), ContinuousLinearMap.ext fun v => by
      simpa using h.tubeRead_sq y (S.J_J (hP y)) v⟩, by
    refine Continuous.subtype_mk (continuousOn_univ.1 (h.continuousOn_tubeRead fun v => ?_)) _
    exact (continuous_iff_continuousAt.2 fun y => S.continuousAt_J hP
      (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).continuousOn⟩

/-- The first Chern class of a pair along a framed map is that of the planes of its readings. -/
theorem AlmostComplexPair.map_isChernClass_eq_planes [SecondCountableTopology X]
    [SecondCountableTopology Y] (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c) :
    singularCohomologyB.map ℤ ℤ 2 j (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
      (h.planes (S.readStructure h hP) hι hinj).chernClass ℤ := by
  let r : C(Y, ↥(S.punctures : Set X)ᶜ) := ⟨fun y => ⟨j y, hP y⟩, j.continuous.subtype_mk _⟩
  have hpl : h.planes (S.readStructure h hP) hι hinj = (S.planeFamily ι hι hinj).comap r :=
    PlaneFamily.eq_of_plane (funext fun y =>
      congrArg (fun J => range (complexifiedDiff ι J)) (h.tubeWrite_tubeRead y (S.J (j y))))
  rw [S.isChernClass_iff hι hinj] at hc
  have hj : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S.punctures : Set X)ᶜ, X)).comp r = j :=
    rfl
  rw [hpl, PlaneFamily.chernClass_comap, ← hc, ← hj, singularCohomologyB.map_comp,
    LinearMap.comp_apply]

include h hP in
/-- **The first Chern class of a pair along a framed map comes from the sphere** by the direction
of the structure in the frame. -/
theorem exists_map_isChernClass_eq [T2Space X] [CompactSpace X] [SecondCountableTopology Y]
    [Nonempty Y] {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    {e : C(Y, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (he : ∀ y, (e y : EuclideanSpace ℝ (Fin 3)) = direction (tubeRead (B y) (S.J (j y)))) :
    ∃ κ : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2,
      singularCohomologyB.map ℤ ℤ 2 j (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
        singularCohomologyB.map ℤ ℤ 2 e κ := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  obtain ⟨κ, hκ⟩ := h.exists_chernClass_planes_eq hι hinj
  have hpos : ∀ y, IsPositiveTubeMap (tubeRead (B y) (S.J (j y))) := fun y =>
    (h.isPositiveTubeMap_iff y (S.J_J (hP y))).2
      (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) (hP y)).2
  have hM : (S.readStructure h hP).Homotopic (sphereStructure.comp e) :=
    homotopic_standardStructure_direction (M := S.readStructure h hP) hpos he
  refine ⟨singularCohomologyB.map ℤ ℤ 2 sphereStructure κ, ?_⟩
  rw [S.map_isChernClass_eq_planes h hP hι hinj hc, hκ,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 hM]
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply]

end FloerAnalysis

end
