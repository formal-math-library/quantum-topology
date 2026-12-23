/-
Frames of three-manifolds with a neck in a cylinder.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.SurgeryFrame.OrientedFrame
import Mathlib.Analysis.Quaternion

/-!
# Frames of hypersurfaces

Let a closed three-manifold `K` have a neck in the cylinder over a three-manifold with a frame.  The
frame makes the tangent spaces of the cylinder copies of the quaternions.  The imaginary parts of
the quotients of the tangent vectors of `K` by the normal vector make up a coframe of `K`.

## Main result

* `Supplements.nonempty_orientedFrame_of_neck`: `K` has a positive frame.
-/

open Bundle Function InstantonFloer.Closed Manifold Module Set
open scoped ContDiff Quaternion

noncomputable section

namespace Supplements

/-- The imaginary part of the quotient of two quaternions, up to a factor. -/
def imaginaryQuotient (n : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := !₂[(star n * a).imI, (star n * a).imJ, (star n * a).imK]
  map_add' a b := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' r a := by
    ext i
    fin_cases i <;> simp

theorem continuous_imaginaryQuotient :
    Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => imaginaryQuotient p.1 p.2 := by
  have h : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => star p.1 * p.2 :=
    (continuous_star.comp continuous_fst).mul continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Quaternion.continuous_imI.comp h, Quaternion.continuous_imJ.comp h,
    Quaternion.continuous_imK.comp h]

/-- Quaternions with a real quotient are proportional. -/
theorem exists_eq_smul_of_imaginaryQuotient_eq_zero {n a : ℍ[ℝ]} (hn : n ≠ 0)
    (h : imaginaryQuotient n a = 0) : ∃ r : ℝ, a = r • n := by
  have h1 (i) := congrFun (congrArg WithLp.ofLp h) i
  have h2 : star n * a = ((star n * a).re : ℍ[ℝ]) := by
    ext
    exacts [rfl, h1 0, h1 1, h1 2]
  refine ⟨(star n * a).re / Quaternion.normSq n, ?_⟩
  have h3 : Quaternion.normSq n ≠ 0 := Quaternion.normSq_ne_zero.2 hn
  have h4 : Quaternion.normSq n • a = (star n * a).re • n := by
    rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.self_mul_star, mul_assoc, h2,
      Quaternion.mul_coe_eq_smul]
    simp
  rw [div_eq_inv_mul, mul_smul, ← h4, inv_smul_smul₀ h3]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The tangent spaces of a cylinder as copies of the quaternions. -/
def cylinderQuaternion (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (p : ℝ × Y) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →ₗ[ℝ] ℍ[ℝ] where
  toFun u := ⟨u.1, hf.coeff 0 p.2 u.2, hf.coeff 1 p.2 u.2, hf.coeff 2 p.2 u.2⟩
  map_add' u v := by
    ext
    exacts [rfl, map_add (hf.coeff 0 p.2) u.2 v.2, map_add (hf.coeff 1 p.2) u.2 v.2,
      map_add (hf.coeff 2 p.2) u.2 v.2]
  map_smul' r u := by
    ext
    exacts [rfl, map_smul (hf.coeff 0 p.2) r u.2, map_smul (hf.coeff 1 p.2) r u.2,
      map_smul (hf.coeff 2 p.2) r u.2]

theorem cylinderQuaternion_injective
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (p : ℝ × Y) :
    Injective (cylinderQuaternion hf p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => Prod.ext (congrArg (·.re) hu) ?_
  have h (j) : hf.coeff j p.2 u.2 = 0 := by
    fin_cases j
    exacts [congrArg (·.imI) hu, congrArg (·.imJ) hu, congrArg (·.imK) hu]
  exact (hf.coeff_sum_eq (fun _ => u.2) (mem_univ p.2)).trans
    (Finset.sum_eq_zero fun j _ => by rw [h, zero_smul])

theorem continuous_cylinderQuaternion
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    Continuous fun u : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) =>
      cylinderQuaternion hf u.1 u.2 := by
  have h1 := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3) (M' := Y)
    (n := ∞)).continuous
  have h2 := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).continuous.comp
    (continuous_fst.comp h1)
  have h3 := (contMDiff_frame_coeff_totalSpace hf).continuous.comp (continuous_snd.comp h1)
  have h4 : Continuous fun u : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) =>
      Quaternion.linearIsometryEquivTuple (cylinderQuaternion hf u.1 u.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [h2, continuous_pi_iff.1 h3 0, continuous_pi_iff.1 h3 1, continuous_pi_iff.1 h3 2]
  exact (Quaternion.linearIsometryEquivTuple.toHomeomorph.comp_continuous_iff).1 h4

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] [T2Space K] [CompactSpace K] [ConnectedSpace K]

/-- A closed three-manifold with a neck in a cylinder over one with a frame has a positive frame. -/
theorem nonempty_orientedFrame_of_neck (o : Manifold.Orientation (𝓡 3) K)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {c : ℝ × K → ℝ × Y}
    {U : Set (ℝ × K)} (hU : IsOpen U) (h0 : ∀ y, (0, y) ∈ U)
    (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c U)
    (hi : ∀ y : K, Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) c (0, y))) :
    Nonempty (OrientedFrame o) := by
  let L (y : K) := cylinderQuaternion hf (c (0, y)) ∘ₗ
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) c (0, y)).toLinearMap
  have hL (y : K) : Injective (L y) := (cylinderQuaternion_injective hf _).comp (hi y)
  let A (y : K) : TangentSpace (𝓡 3) y →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    imaginaryQuotient (L y (1, 0)) ∘ₗ L y ∘ₗ LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  have hA (y : K) : Injective (A y) := by
    have hn : L y (1, 0) ≠ 0 := fun h =>
      one_ne_zero (congrArg Prod.fst (hL y (h.trans (map_zero (L y)).symm)))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨r, hr⟩ := exists_eq_smul_of_imaginaryQuotient_eq_zero hn hv
    exact congrArg Prod.snd (hL y (hr.trans (map_smul (L y) r _).symm)) |>.trans (smul_zero r)
  have hT : ContinuousOn (fun u : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K) =>
      cylinderQuaternion hf (c u.1) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) c u.1 u.2))
      (TotalSpace.proj ⁻¹' U) :=
    ((continuous_cylinderQuaternion hf).comp_continuousOn
      (hc.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn)).congr fun u hu =>
        congrArg (fun B => cylinderQuaternion hf (c u.1) (B u.2)) (mfderivWithin_of_isOpen hU hu).symm
  have hs (s : ℝ) {g : TangentBundle (𝓡 3) K → TangentBundle (𝓡 3) K} (hg : Continuous g) :
      Continuous fun v => L (g v).1 (s, (g v).2) :=
    hT.comp_continuous ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3)
      (M' := K) (n := ∞)).continuous.comp
        ((continuous_const (y := (⟨0, s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))).prodMk hg)) fun v => h0 (g v).1
  have h1 : Continuous fun v : TangentBundle (𝓡 3) K => L v.1 (1, 0) :=
    hs 1 (g := fun v => ⟨v.1, 0⟩) ((Trivialization.continuous_zeroSection ℝ).comp (FiberBundle.continuous_proj _ _))
  have h2 : Continuous fun v : TangentBundle (𝓡 3) K => L v.1 (0, v.2) := hs 0 continuous_id
  have h3 : Continuous fun v : TangentBundle (𝓡 3) K => A v.1 v.2 :=
    (continuous_imaginaryQuotient.comp (h1.prodMk h2)).congr fun v => rfl
  obtain ⟨e, he⟩ := FurtherProofs.SurgeryFrame.exists_isLocalFrameOn A
    (fun y => ⟨hA y, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin 3))).1
      (hA y)⟩) h3
  exact FurtherProofs.SurgeryFrame.nonempty_orientedFrame_of_isLocalFrameOn o he

end Supplements
