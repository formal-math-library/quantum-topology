/-
The orientation of a square-root double.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SquareRootDouble.Basic

/-!
# Orientations of square-root doubles

An orientation of `M` gives one of the double of the region `f ≥ 0`: it is that of `M` on the
sheet `0 < t` and the opposite one on the sheet `t < 0`, and the exchange of the sheets reverses
it.  It is the orientation of the double as a level set of `t ^ 2 - f` in `M × ℝ`.

## Main results

* `Manifold.RegularZero.dense_height_ne_zero`: the fold is nowhere dense.
* `Manifold.RegularZero.exists_orientation`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Manifold.RegularZero

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} (h : RegularZero n f)
include h

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of `t ^ 2 - f p` does not vanish on the double. -/
theorem exists_mvfderiv_squareRootFun_pos (y : h.Double) :
    ∃ N : EuclideanSpace ℝ (Fin n) × ℝ,
      0 < mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y) N := by
  obtain ⟨v, hv⟩ := h.isRegularZeroSet.surjective (h.incl y) y.2 fun _ => 1
  exact ⟨v, lt_of_lt_of_eq one_pos (hv 0).symm⟩

/-- The differential of `t ^ 2 - f p` kills the tangent spaces of the double. -/
theorem mvfderiv_squareRootFun_incl (y : h.Double) (v : TangentSpace (𝓡 n) y) :
    mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y)
      (mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y v) = 0 :=
  mvfderiv_mfderiv_eq_zero (h.contMDiff_incl.of_le (by simp))
    ((h.isRegularZeroSet.contMDiff 0).of_le (by simp)) (fun z => z.2 0) y v

/-- The differential of the inclusion, as its two components. -/
theorem mfderiv_incl_apply (y : h.Double) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y v =
      ((show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) h.proj y v),
        (show ℝ from mvfderiv (𝓡 n) h.height y v)) := by
  have hi : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y :=
    h.contMDiff_incl.mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt (𝓡 n) (𝓡 n) h.proj y _ :=
    (hasMFDerivAt_fst (h.incl y)).comp y hi.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) h.height y _ :=
    (hasMFDerivAt_snd (h.incl y)).comp y hi.hasMFDerivAt
  rw [mvfderiv, h1.mfderiv, h2.mfderiv]
  rfl

/-- The points off the fold are dense. -/
theorem dense_height_ne_zero : Dense {y : h.Double | h.height y ≠ 0} := by
  refine dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_
  by_contra hne
  have h0 : h.height =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact not_not.1 fun hz' => hne ⟨z, hz, hz'⟩
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), mvfderiv (𝓡 n) h.height y v = (0 : ℝ) := fun v => by
    rw [mvfderiv, h0.mfderiv_eq, mfderiv_const]
    rfl
  obtain ⟨N, hN⟩ := h.exists_mvfderiv_squareRootFun_pos y
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y
  let φ : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
    mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y)
  have hφ : ∀ v, φ (ι v) = 0 := h.mvfderiv_squareRootFun_incl y
  obtain ⟨⟨v, s⟩, hvs⟩ := (bijective_normalExtension (ι := ι) (φ := φ)
    (h.injective_mfderiv_incl y) hφ (by simp) (ne_of_gt hN : φ N ≠ 0)).2
    ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
  rw [normalExtension_apply] at hvs
  have ht : (h.incl y).2 = 0 := h0.self_of_nhds
  have hs : s * φ N = 0 := by
    have h3 := congrArg φ hvs
    rw [map_add, map_smul, hφ, zero_add, smul_eq_mul] at h3
    refine h3.trans ((h.mfderiv_squareRootFun (h.incl y) ((0 : EuclideanSpace ℝ (Fin n)),
      (1 : ℝ))).trans ?_)
    show 2 * (h.incl y).2 * 1 - mvfderiv (𝓡 n) f _ (0 : TangentSpace (𝓡 n) _) = (0 : ℝ)
    rw [ht, map_zero, mul_zero, zero_mul, sub_zero]
  rw [(mul_eq_zero.1 hs).resolve_right (ne_of_gt hN : φ N ≠ 0), zero_smul, add_zero] at hvs
  exact one_ne_zero (α := ℝ) ((congrArg Prod.snd hvs).symm.trans
    ((congrArg Prod.snd (h.mfderiv_incl_apply y v)).trans (hd v)))

/-- **The orientation of the double**: that of `M` on the sheet `0 < t`, the opposite one on the
sheet `t < 0`, reversed by the exchange of the sheets. -/
theorem exists_orientation (o : Orientation (𝓡 n) M) :
    ∃ R : Orientation (𝓡 n) h.Double,
      (∀ y, 0 < h.height y → R.PreservesAt o h.proj y) ∧
      (∀ y, h.height y < 0 → R.PreservesAt (-o) h.proj y) ∧
      R.Reverses R h.reflection := by
  let w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := (finBasis ℝ ℝ).orientation
  obtain ⟨R, hR⟩ := (o.prod (Orientation.ofModel 𝓘(ℝ, ℝ) w₁)).exists_coorientation (I := 𝓡 n)
    (F := squareRootFun f 0) w₁ (h.contMDiff_incl.of_le (by simp))
    ((h.isRegularZeroSet.contMDiff 0).of_le (by simp)) (fun y => y.2 0) h.injective_mfderiv_incl
    (fun y he => by
      obtain ⟨N, hN⟩ := h.exists_mvfderiv_squareRootFun_pos y
      rw [he] at hN
      exact lt_irrefl (0 : ℝ) hN)
    (by simp)
  have hext : ∀ (y : h.Double) (c : ℝ),
      normalExtension (E := EuclideanSpace ℝ (Fin n)) (E' := EuclideanSpace ℝ (Fin n) × ℝ)
          (mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y) (0, c) =
        ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            mfderiv (𝓡 n) (𝓡 n) h.proj y).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).prod
          ((show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mvfderiv (𝓡 n) h.height y).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
            c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := fun y c => by
    refine ContinuousLinearMap.ext fun v => ?_
    refine ((normalExtension_apply (E := EuclideanSpace ℝ (Fin n))
      (E' := EuclideanSpace ℝ (Fin n) × ℝ) _ _ v).trans
      (congrArg (· + v.2 • ((0 : EuclideanSpace ℝ (Fin n)), c))
      (h.mfderiv_incl_apply y v.1))).trans ?_
    refine Prod.ext ?_ ?_
    · show _ + v.2 • (0 : EuclideanSpace ℝ (Fin n)) = _
      rw [smul_zero, add_zero]
      rfl
    · show _ + v.2 * c = _ + c * v.2
      rw [mul_comm c]
      rfl
  have hpos : ∀ (y : h.Double) (c : ℝ), 0 < h.height y * c →
      0 < mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y)
        ((0 : EuclideanSpace ℝ (Fin n)), c) := fun y c hc => by
    refine lt_of_lt_of_eq ?_ (h.mfderiv_squareRootFun (h.incl y)
      ((0 : EuclideanSpace ℝ (Fin n)), c)).symm
    show 0 < 2 * h.height y * c - mvfderiv (𝓡 n) f _ (0 : TangentSpace (𝓡 n) _)
    rw [map_zero, sub_zero, mul_assoc]
    exact mul_pos two_pos hc
  have hcases : ∀ y, h.height y ≠ 0 →
      R.PreservesAt o h.proj y ∨ R.PreservesAt (-o) h.proj y := fun y hy =>
    Orientation.preservesAt_or_neg R o
      ((h.isLocalDiffeomorphAt_proj hy).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hup : ∀ y, 0 < h.height y → R.PreservesAt o h.proj y := fun y hy => by
    refine (hcases y hy.ne').resolve_right fun hneg => ?_
    have h1 := hR y _ (hpos y 1 (by rwa [mul_one]))
    rw [hext y 1] at h1
    have h2 := CarriesOrientation.triangular_pos (E := EuclideanSpace ℝ (Fin n))
      (E' := EuclideanSpace ℝ (Fin n)) hneg w₁
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mvfderiv (𝓡 n) h.height y) one_pos
    erw [_root_.Orientation.prod_neg_left] at h2
    exact CarriesOrientation.not_neg (E := EuclideanSpace ℝ (Fin n) × ℝ)
      (E' := EuclideanSpace ℝ (Fin n) × ℝ) h1 h2
  have hdown : ∀ y, h.height y < 0 → R.PreservesAt (-o) h.proj y := fun y hy => by
    refine (hcases y hy.ne).resolve_left fun hpo => ?_
    have h1 := hR y _ (hpos y (-1) (by rw [mul_neg_one]; exact neg_pos.2 hy))
    rw [hext y (-1)] at h1
    exact CarriesOrientation.not_neg (E := EuclideanSpace ℝ (Fin n) × ℝ)
      (E' := EuclideanSpace ℝ (Fin n) × ℝ) h1
      (CarriesOrientation.triangular_neg (E := EuclideanSpace ℝ (Fin n))
        (E' := EuclideanSpace ℝ (Fin n)) hpo w₁
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mvfderiv (𝓡 n) h.height y)
        (neg_neg_iff_pos.2 one_pos))
  refine ⟨R, hup, hdown, fun y => ?_⟩
  have hσ : ∀ z, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h.reflection z := fun z =>
    h.reflection.isLocalDiffeomorph z
  refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hσ y)
    (closure_mono (fun z hz => ?_) (h.dense_height_ne_zero y))
  refine (Orientation.preservesAt_or_neg R R
    ((hσ z).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left fun hp => ?_
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) h.proj (h.reflection z) :=
    h.contMDiff_proj.mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt (𝓡 n) (𝓡 n) h.reflection z :=
    (hσ z).mdifferentiableAt (by simp)
  have he : h.proj ∘ h.reflection = h.proj := funext h.proj_reflection
  rcases lt_or_gt_of_ne (α := ℝ) hz with hn | hq
  · have h1 := (hup (h.reflection z) (by simpa using hn)).comp hp hd hσd
    rw [he] at h1
    exact h1.not_neg (hdown z hn)
  · have h1 := (hdown (h.reflection z) (by simpa using hq)).comp hp hd hσd
    rw [he] at h1
    exact (hup z hq).not_neg h1

end Manifold.RegularZero
