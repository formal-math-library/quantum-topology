import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapCongr
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.KnotSphereValue
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceForm

/-!
# Round circles beside a knot

A circle in space that is the image of the model circle under a positive affine map, framed by the
image of the vertical, is a trivial circle beside every link that misses the image of the box: in
the complement of a knot if the knot stays away from the image of a larger box, and in the
three-sphere without any condition on the knot.

## Main results

* `Canon.Knot.mk_union_roundCircle`
* `Canon.Knot.sphereValue_union_roundCircle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Knot

variable {K : Knot} (c : E) (f : E ≃L[ℝ] E)

/-- The affine chart cut down to a bounded box, in the sphere. -/
def roundChart (q : E) : SphereThree := toSphereThree (c + f (Skein.boxMap 1 1 q))

lemma boxMap_eq_self {q : E} (hq : q ∈ Skein.modelBox) : Skein.boxMap 1 1 q = q := by
  rw [Skein.boxMap_of_mem hq]
  ext i; fin_cases i <;> simp

lemma isPositiveEmbedding_roundChart
    (hf : 0 < Matrix.det (Matrix.of fun i j => f (EuclideanSpace.single j 1) i)) :
    Skein.IsPositiveEmbedding (ManifoldOrientation.sphere 3) (roundChart c f) := by
  have hg : ContDiff ℝ ∞ fun q => c + f (Skein.boxMap 1 1 q) :=
    contDiff_const.add (f.contDiff.comp (Skein.contDiff_boxMap 1 1))
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (contMDiff_toSphereThree.comp hg.contMDiff)
    (fun u v e => Skein.injective_boxMap one_ne_zero one_ne_zero
      (f.injective (add_left_cancel (toSphereThree_injective e))))
    fun u => (preservesOrientationAt_toSphereThree _).comp ?_
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp))
  unfold PreservesOrientationAt
  rw [Skein.Closure.differential_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show fderiv ℝ (fun q => c + f (Skein.boxMap 1 1 q)) u =
      (f : E →L[ℝ] E).comp (fderiv ℝ (Skein.boxMap 1 1) u) from
      ((f.hasFDerivAt.comp u ((Skein.contDiff_boxMap 1 1).differentiable
        (by simp) u).hasFDerivAt).const_add c).fderiv,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos ?_ ?_
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    refine lt_of_lt_of_eq hf (congrArg Matrix.det ?_)
    ext i j
    simp [LinearMap.toMatrix_apply]
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.fderiv_boxMap_apply]
    exact mul_pos (mul_pos (Skein.Torus.deriv_squash_pos _) (Skein.Torus.deriv_squash_pos _))
      (Skein.Torus.deriv_squash_pos _)

/-- The circle and its framing in the chart. -/
lemma localPiece_roundChart :
    Skein.localPiece (roundChart c f) Skein.unknotModel = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint
        (c + f !₂[Skein.Closure.cn t / 2, Skein.Closure.sn t / 2, 0]) (f Skein.vertical)) := by
  have hloc : ∀ q ∈ Skein.modelBox,
      tangentMap (𝓡 3) (𝓡 3) (roundChart c f) ⟨q, Skein.vertical⟩ =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint (c + f q)
          (f Skein.vertical)) := by
    intro q hq
    have hU : IsOpen Skein.modelBox := by
      simp only [Skein.modelBox, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    have he : roundChart c f =ᶠ[𝓝 q] toSphereThree ∘ fun p => c + f p := by
      filter_upwards [hU.mem_nhds hq] with p hp
      rw [roundChart, boxMap_eq_self hp]
      rfl
    have hA : ContDiff ℝ ∞ fun p => c + f p := contDiff_const.add f.contDiff
    rw [show tangentMap (𝓡 3) (𝓡 3) (roundChart c f) ⟨q, Skein.vertical⟩ =
        tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ fun p => c + f p) ⟨q, Skein.vertical⟩ from
        tangentMap_eq_of_eventuallyEq he,
      tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (hA.contMDiff.mdifferentiableAt (by simp))]
    congr 1
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (fun p => c + f p) q Skein.vertical = _
    rw [mfderiv_eq_fderiv, (f.hasFDerivAt.const_add c).fderiv]
    rfl
  ext x
  constructor
  · rintro ⟨q, ⟨⟨h1, h2⟩, hq⟩, rfl⟩
    obtain ⟨t, hs, hc⟩ := Skein.Closure.exists_sn_cn (S := 2 * q 1) (C := 2 * q 0)
      (by linear_combination 4 * h1)
    refine ⟨t, Eq.trans ?_ (hloc q hq).symm⟩
    dsimp only
    rw [show !₂[Skein.Closure.cn t / 2, Skein.Closure.sn t / 2, 0] = q from by
      ext i; fin_cases i <;> simp [hs, hc, h2]]
  · rintro ⟨t, rfl⟩
    have hmem : (!₂[Skein.Closure.cn t / 2, Skein.Closure.sn t / 2, 0] : E) ∈
        Skein.unknotModel ∩ Skein.modelBox := by
      refine ⟨⟨?_, by simp⟩, fun i => ?_⟩
      · simp
        linear_combination (1 / 4 : ℝ) * Skein.Closure.sn_sq_add_cn_sq t
      · have h1 : |Skein.Closure.cn t| ≤ 1 := Real.abs_cos_le_one _
        have h2 : |Skein.Closure.sn t| ≤ 1 := Real.abs_sin_le_one _
        fin_cases i <;> simp [abs_div] <;> linarith
    exact ⟨_, hmem, hloc _ hmem.2⟩

variable {c f}
  (hf : 0 < Matrix.det (Matrix.of fun i j => f (EuclideanSpace.single j 1) i))
  {L ν : FramedLink (𝓡 3) K.sphereComplement}
  (hν : K.IsSpaceBand ν (fun t => c + f !₂[Skein.Closure.cn t / 2, Skein.Closure.sn t / 2, 0])
    fun _ => f Skein.vertical)
  (hL : ∀ p ∈ L.image, ∀ q ∈ Skein.modelBox, toSphereThree (c + f q) ≠ p.1)
  (hd : Disjoint L.image ν.image) {R : Type*} [CommRing R] (A : Rˣ)
include hf hν hL

/-- A round circle whose larger box misses the knot is a trivial circle in the complement beside
every link that misses its box. -/
theorem mk_union_roundCircle (hK : ∀ q : E, (∀ i, |q i| ≤ 3) → c + f q ∉ K.1.image) :
    SkeinModule.mk K.complementOrientation R A (L.union ν hd) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • SkeinModule.mk K.complementOrientation R A L := by
  have hmem : ∀ q, roundChart c f q ∈ K.sphereComplement := fun q ⟨x, hx, e⟩ => by
    obtain ⟨b0, b1, b2⟩ := Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero q
    rw [abs_one, mul_one] at b0 b1 b2
    refine hK _ (fun i => ?_) (toSphereThree_injective e ▸ hx)
    fin_cases i
    exacts [b0.le, b1.le, b2.le]
  set φ : E → K.sphereComplement := fun q => ⟨roundChart c f q, hmem q⟩
  have hφ₀ := isPositiveEmbedding_roundChart c f hf
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun u =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ u).1 (hφ₀.2.1 u)
  have hφ : Skein.IsPositiveEmbedding K.complementOrientation φ :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving hφs
      (fun u v e => hφ₀.1.injective (congrArg Subtype.val e)) fun u =>
      PreservesOrientationAt.of_comp_left (g := Subtype.val)
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
        (hφ₀.isOrientationPreserving u)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hφs.mdifferentiableAt (by simp))
  refine (SkeinModule.mk_trivialCircleExtension (L := L) ⟨φ, hφ, ?_, ?_⟩).trans (by rw [neg_add'])
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨q, hq, e⟩
    refine hL v.proj ⟨v, hv, rfl⟩ q hq ?_
    rw [← congrArg Subtype.val e]
    show _ = roundChart c f q
    rw [roundChart, boxMap_eq_self hq]
  · rw [FramedLink.support_union]
    congr 1
    refine K.injective_tangentMap_val.image_injective ?_
    rw [hν.image_support, ← localPiece_roundChart, Skein.localPiece, Skein.localPiece, image_image]
    exact image_congr fun q _ => (tangentMap_comp_at (⟨q, Skein.vertical⟩ : TangentBundle (𝓡 3) E)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hφs.mdifferentiableAt (by simp))).trans rfl

/-- In the three-sphere a round circle multiplies the value of every link that misses its box by
that of a trivial loop. -/
theorem sphereValue_union_roundCircle :
    K.sphereValue A (SkeinModule.mk _ R A (L.union ν hd)) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * K.sphereValue A (SkeinModule.mk _ R A L) := by
  rw [sphereValue_mk, sphereValue_mk, ← smul_eq_mul, ← map_smul]
  refine congrArg _ ((SkeinModule.mk_trivialCircleExtension
    ⟨roundChart c f, isPositiveEmbedding_roundChart c f hf, ?_, ?_⟩).trans (by rw [neg_add']))
  · refine disjoint_left.2 ?_
    rw [FramedLink.support_map]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨q, hq, e⟩
    refine hL v.proj ⟨v, hv, rfl⟩ q hq ?_
    rw [roundChart, boxMap_eq_self hq] at e
    exact e
  · rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_union, image_union,
      hν.image_support, ← localPiece_roundChart]

end Knot

end Canon

end
