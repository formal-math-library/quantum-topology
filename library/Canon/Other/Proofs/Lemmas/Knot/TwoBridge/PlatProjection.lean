import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TunnelSlide
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.CollarAction
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Collar
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingBox
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The upper handlebody in the complement of a plat

The inclusion of the upper handlebody in the complement of a plat is onto on skein modules, and
there a plane skein that lifts the ellipse round the feet of the circle in `y = -1`, moved by the
plane diffeomorphism of the plat, acts as the scalar `-(A² + A⁻²)`.

## Main results

* `Canon.PlatModel.surjective_platProjection`
* `Canon.PlatModel.platProjection_collarAction_slide`
* `Canon.PlatModel.platProjection_collarAction_skein`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff
open Canon.Skein (spaceFramedPoint vertical thickeningOrientation
  twicePuncturedDisc)
open Canon.Skein.TwicePuncturedDisc (discModel discToSpace discToSpace_mem contMDiff_discToSpace)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {K : Knot} (hf : f '' endPoints = endPoints)
  (hK : K.1.image = platSet f)

include hf in
lemma mapsTo_upperHandlebody : MapsTo id (upperHandlebody : Set E) (platSet f)ᶜ :=
  fun _ hq hc => hq.2 ((mem_platSet_iff_of_nonneg hf hq.1.le).1 hc)

/-- The inclusion of the upper handlebody in the complement of the plat. -/
def upperInclusion : upperHandlebody → K.sphereComplement :=
  complementMap hK id (mapsTo_upperHandlebody hf)

lemma contMDiff_upperInclusion : ContMDiff (𝓡 3) (𝓡 3) ∞ (upperInclusion hf hK) :=
  contMDiff_complementMap hK _ contDiff_id

lemma injective_upperInclusion : Injective (upperInclusion hf hK) :=
  injective_complementMap hK (g := id) _ fun _ => rfl

lemma isOrientationPreserving_upperInclusion :
    IsOrientationPreserving upperOrientation K.complementOrientation (upperInclusion hf hK) := by
  intro x
  have hx : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : PreservesOrientationAt upperOrientation (ManifoldOrientation.sphere 3)
      (toSphereThree ∘ Subtype.val) x :=
    (preservesOrientationAt_toSphereThree x.1).comp
      (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) _ x)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp)) hx
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) hcomp
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Skeins of the upper handlebody as skeins of the complement of the plat. -/
def platProjection :
    SkeinModule upperOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A :=
  SkeinModule.map R A (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
    (isOrientationPreserving_upperInclusion hf hK)

/-- Every skein of the complement of a plat comes from the upper handlebody. -/
theorem surjective_platProjection : Surjective (platProjection hf hK R A) := by
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ _ _⟩
  | hmk r L =>
    obtain ⟨L', h⟩ := exists_isIsotopic_map_platEmbedding hf hK L
    let j : twicePuncturedDisc × openUnitInterval → upperHandlebody := fun x =>
      ⟨handlebodyMap (discToSpace x), image_handlebodyMap.le ⟨_, discToSpace_mem x, rfl⟩⟩
    have hj : ContMDiff discModel (𝓡 3) ∞ j := contMDiff_upperHandlebody_iff.2
      (contDiffOn_handlebodyMap.contMDiffOn.comp_contMDiff contMDiff_discToSpace discToSpace_mem)
    have hji : Injective j := fun x y e => by
      have := injOn_handlebodyMap (discToSpace_mem x) (discToSpace_mem y) (congrArg Subtype.val e)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
    have hjd : ∀ x, Injective (mfderiv discModel (𝓡 3) j x) := fun x => by
      refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) (upperInclusion hf hK) (j x)) ?_
      rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x
        ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))]
      exact (isOrientationPreserving_platEmbedding hf hK).injective_mfderiv x
    refine ⟨r • SkeinModule.mk _ R A (L'.map hj hji hjd), ?_⟩
    rw [map_smul, platProjection, SkeinModule.map_mk, SkeinModule.mk_eq_mk_of_isIsotopic h]
    refine congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    simp only [FramedLink.support_map, image_image]
    exact image_congr fun v _ => (tangentMap_comp_at v
      ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))).symm

variable {A' B h : ℝ}

/-- A plane skein that lifts to the height `h` the ellipse of semiaxes `A'`, `B` round the feet of
the circle in `y = -1`, moved by the plane diffeomorphism, acts on the complement of the plat as
the scalar `-(A² + A⁻²)`. -/
theorem platProjection_collarAction_slide (hA : 1 < A') (hB0 : 0 < B) (hB : B < 2)
    (h0 : 0 < h) (hh : h ≤ 1 / 16)
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap)
    (G : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fourPuncturedPlane × openUnitInterval))
    (hG : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (G.map (contMDiff_layerMap isLayer_collar)
        (injective_layerMap _) (isOrientationPreserving_layerMap _).injective_mfderiv).support =
      range fun t => tangentMap (𝓡 3) (𝓡 3) (slideMap f A' B h)
        (spaceFramedPoint (halfCircle t) vertical))
    (v : SkeinModule upperOrientation R A) :
    platProjection hf hK R A
        (collarAction R A (op (SkeinAlgebra.mk planarOrientation R A G)) v) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • platProjection hf hK R A v := by
  induction v using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, smul_add, ha, hb]
  | hmk r M =>
    rw [map_smul, map_smul, map_smul, smul_comm _ r]
    congr 1
    set L := M.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
      (isOrientationPreserving_heightMap _).injective_mfderiv
    have hone : platProjection hf hK R A (SkeinModule.mk upperOrientation R A M) =
        platProjection hf hK R A (SkeinModule.mk upperOrientation R A L) := by
      conv_lhs => rw [show SkeinModule.mk upperOrientation R A M =
        collarUnion R A 1 (SkeinModule.mk upperOrientation R A M) from (collarUnion_one R A _).symm,
        SkeinAlgebra.one_eq_mk, collarUnion_mk]
      refine congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
      exact FramedLink.empty_union _ _ rfl _
    rw [show collarAction R A (op (SkeinAlgebra.mk planarOrientation R A G))
        (SkeinModule.mk upperOrientation R A M) =
      collarUnion R A (SkeinAlgebra.mk planarOrientation R A G)
        (SkeinModule.mk upperOrientation R A M) from rfl,
      collarUnion_mk, hone, platProjection, SkeinModule.map_mk, SkeinModule.map_mk]
    set L' := L.map (contMDiff_upperInclusion hf hK) (injective_upperInclusion hf hK)
      (isOrientationPreserving_upperInclusion hf hK).injective_mfderiv
    have hL' : ∀ p ∈ L'.image, ∀ q : E, toSphereThree q = p.1 → h < q 2 := by
      rintro p hp q hq
      rw [FramedLink.image_map, FramedLink.image_map, image_image] at hp
      obtain ⟨x, -, rfl⟩ := hp
      obtain rfl : q = ((heightMap isHeightMap_pushHeight x : upperHandlebody) : E) :=
        toSphereThree_injective hq
      rw [heightMap_apply_two]
      exact hh.trans_lt (sixteenth_lt_pushHeight x.2.1)
    rw [← mk_union_slideLoop hf hK hA hB0 hB (⟨by linarith, by linarith⟩ : h ∈ Icc (-5 : ℝ) (1 / 8))
      hL' hdet (by linarith) R A]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    refine K.injective_tangentMap_val.image_injective ?_
    simp only [FramedLink.support_map, FramedLink.support_union, image_union, image_image]
    rw [union_comm]
    congr 1
    · simp only [L', L, FramedLink.support_map, image_image]
    refine Eq.trans ?_ (tangentMap_val_support_slideLoop hf hK hA hB0 hB _).symm
    have e := congrArg (Set.image (tangentMap (𝓡 3) (𝓡 3) toSphereThree)) hG
    simp only [FramedLink.support_map, image_image, ← range_comp] at e
    refine Eq.trans ?_ (e.trans (congrArg range (funext fun t => (tangentMap_comp_at _
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contDiff_slideMap_at f A' B h).contMDiff.mdifferentiableAt (by simp))).symm)))
    refine image_congr fun x _ => ?_
    rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_upperInclusion hf hK).mdifferentiableAt (by simp))]
    exact tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- In space the lift of a vertical vector at the middle height, sixteen times as long, is the
vertical unit vector over the point. -/
lemma tangentMap_val_layerMap_sixteen (p : fourPuncturedPlane) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
        (layerMap isLayer_collar) ⟨(p, middleHeight), (16 : ℝ) • (((0, 0), 1) : (ℝ × ℝ) × ℝ)⟩) =
      spaceFramedPoint !₂[(p : ℝ × ℝ).1, (p : ℝ × ℝ).2, 1 / 32] vertical := by
  have h1 := tangentMap_layerMap_vertical isLayer_collar p middleHeight
  have hproj : ((layerMap isLayer_collar (p, middleHeight) : upperHandlebody) : E) =
      !₂[(p : ℝ × ℝ).1, (p : ℝ × ℝ).2, 1 / 32] := by
    ext i
    fin_cases i <;> simp [layerMap, layerSpace, middleHeight]
    norm_num
  refine Bundle.TotalSpace.ext hproj (heq_of_eq ?_)
  have h2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (layerMap isLayer_collar) (p, middleHeight)
      (((0, 0), 1) : (ℝ × ℝ) × ℝ) = (EuclideanSpace.single 2 (1 / 16 : ℝ) : E) :=
    eq_of_heq (Bundle.TotalSpace.mk.injEq .. |>.mp h1).2
  show mfderiv (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E) _ (mfderiv _ (𝓡 3)
    (layerMap isLayer_collar) (p, middleHeight) ((16 : ℝ) • (((0, 0), 1) : (ℝ × ℝ) × ℝ))) = _
  erw [mfderiv_opens_val, map_smul, h2]
  show (16 : ℝ) • (EuclideanSpace.single 2 (1 / 16 : ℝ) : E) = vertical
  ext i
  fin_cases i <;> simp [vertical]

/-- A curve of the plane over the image of the circle of radius `8 / 5` about `(0, -1)` acts on
the complement of the plat as the scalar `-(A² + A⁻²)`. -/
theorem platProjection_collarAction_skein
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap)
    (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (hδ : (range fun t => (δ t : ℝ × ℝ)) = range fun t =>
      f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t)))
    (v : SkeinModule upperOrientation R A) :
    platProjection hf hK R A (collarAction R A (op (δ.skein planarOrientation R A)) v) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • platProjection hf hK R A v := by
  obtain ⟨Γ, hΓ, h0, h1, -⟩ := δ.flatLift.exists_isSmoothFamily_scaleFraming (c := 16) (by norm_num)
  have hiso : δ.flatLift.IsIsotopic (hΓ.member 1) :=
    .trans _ (hΓ.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i =>
      funext fun t => h0 i t) hΓ.isIsotopic
  rw [SimpleClosedCurve.skein, SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hiso]
  refine platProjection_collarAction_slide hf hK R A (A' := 8 / 5) (B := 8 / 5) (h := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdet _ ?_ v
  have hslide : ∀ t, tangentMap (𝓡 3) (𝓡 3) (slideMap f (8 / 5) (8 / 5) (1 / 32))
      (spaceFramedPoint (halfCircle t) vertical) = spaceFramedPoint
        !₂[(f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).1,
          (f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).2,
          1 / 32] vertical := fun t => by
    have hpt : ∀ u : ℝ, slideMap f (8 / 5) (8 / 5) (1 / 32) (halfCircle t + u • vertical) =
        !₂[(f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).1,
          (f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).2,
          1 / 32] + u • vertical := fun u => by
      rw [slideMap_apply]
      simp only [halfCircle, vertical]
      ext i
      fin_cases i <;> simp <;> ring_nf
    refine Bundle.TotalSpace.ext (by simpa [spaceFramedPoint] using hpt 0) (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (slideMap f (8 / 5) (8 / 5) (1 / 32)) (halfCircle t) vertical =
      vertical
    rw [mfderiv_eq_fderiv]
    have hline : HasDerivAt (fun u : ℝ => halfCircle t + u • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (halfCircle t)
    have e := ((contDiff_slideMap_at f (8 / 5) (8 / 5) (1 / 32)).differentiable (by simp)
      (halfCircle t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine e.unique ?_
    rw [show slideMap f (8 / 5) (8 / 5) (1 / 32) ∘ (fun u : ℝ => halfCircle t + u • vertical) = _
      from funext hpt]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add
      (!₂[(f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).1,
        (f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t))).2,
        1 / 32] : E)
  simp only [hslide]
  rw [FramedLink.support_map, image_image]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨t, rfl⟩ := hi
    obtain ⟨s, hs⟩ := hδ.le ⟨t, rfl⟩
    refine ⟨s, ?_⟩
    show spaceFramedPoint _ _ = tangentMap _ _ _ (tangentMap _ _ _ (Γ i (1, t)))
    erw [h1]
    simp only at hs
    rw [hs]
    exact (tangentMap_val_layerMap_sixteen (δ t)).symm
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hδ.ge ⟨s, rfl⟩
    refine ⟨_, mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, t, rfl⟩, ?_⟩
    show tangentMap _ _ _ (tangentMap _ _ _ (Γ _ (1, t))) = spaceFramedPoint _ _
    erw [h1]
    refine (tangentMap_val_layerMap_sixteen (δ t)).trans ?_
    simp only at ht
    rw [ht]

end Canon.PlatModel

end
