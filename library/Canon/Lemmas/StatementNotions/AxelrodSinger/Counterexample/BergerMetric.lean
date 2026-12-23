/-
The Berger metrics of the quotients of the three-sphere.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.BergerFrame

/-!
# The Berger metrics of the quotients of the three-sphere

Let a group of left translations of the unit quaternions keep the fibres `e^{iθ} x`.  Then the
metric of the sphere whose fibres have length `t` descends to the quotient, with an orthonormal
framing.

* `StatementNotions.Berger.exists_framing_of_equivariant`: frames of the sphere descend.
* `StatementNotions.Berger.exists_bergerMetric`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Filter Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Left multiplication by `Γ` keeps the fibres `e^{iθ} x`. -/
def PreservesFibre (Γ : Subgroup S3) : Prop :=
  ∀ γ ∈ Γ, turn γ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∨
    turn γ (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1

/-- A rotation that keeps the first axis commutes with the dilations along it. -/
theorem turn_shrink {γ : S3} (h : turn γ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∨
    turn γ (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) : turn γ (shrink t a) = shrink t (turn γ a) := by
  have hs : ∀ a : EuclideanSpace ℝ (Fin 3),
      shrink t a = a + ((t⁻¹ - 1) * a 0) • EuclideanSpace.single 0 1 := fun a => by
    ext i
    fin_cases i <;> simp [shrink]
    ring
  have hi : ∀ b : EuclideanSpace ℝ (Fin 3), b 0 = ⟪b, EuclideanSpace.single 0 1⟫ := fun b => by
    simp [EuclideanSpace.inner_single_right]
  have h0 : ⟪turn γ a, turn γ (EuclideanSpace.single 0 1)⟫ = a 0 :=
    ((turnEquiv γ).inner_map_map a _).trans (hi a).symm
  rw [hs, hs, map_add, map_smul, hi (turn γ a)]
  rcases h with h | h <;> rw [h] at h0 ⊢
  · rw [h0]
  · rw [inner_neg_right] at h0
    rw [← h0, mul_neg, neg_smul_neg]

/-- The rotation is smooth in the quaternion. -/
theorem contMDiff_turn (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x : S3 => turn x a := by
  have hs : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) := (LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun c a => by simp } :
      ℍ[ℝ] →L[ℝ] ℍ[ℝ]).contDiff
  have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => imagCoord (q * (imag a * star q)) :=
    imagCoord.contDiff.comp (contDiff_id.mul (contDiff_const.mul hs))
  exact h1.contMDiff.comp (contMDiff_coe_sphere (m := ∞))

/-- A field with smooth coordinates in the right-invariant frame is smooth. -/
theorem contMDiff_rightFrame_apply {b : S3 → EuclideanSpace ℝ (Fin 3)}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ b) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x : S3 => (⟨x, rightFrame x (b x)⟩ : TangentBundle (𝓡 3) S3) := by
  have h := ContMDiff.sum_section (s := Finset.univ) fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp
      hb).smul_section (contMDiff_rightFrame (EuclideanSpace.single i 1))
  refine h.congr fun x => congrArg (Bundle.TotalSpace.mk x) ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (b x), map_sum]
  simp

/-- The dilations along the first axis keep the orientation. -/
theorem det_shrink_pos {t : ℝ} (ht : 0 < t) : 0 < LinearMap.det ((shrinkEquiv ht) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, shrinkEquiv, shrink, ht]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Quotient

variable {Γ : Subgroup S3} {π : S3 → M} (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
  (hs : Function.Surjective π) (heq : ∀ x y, π x = π y ↔ ∃ γ ∈ Γ, y = γ * x)

include hπ hs heq

/-- **Frames descend to the quotient.**  Smooth linear coordinates of the right-invariant frame that
left translations by `Γ` turn as they turn the frame give a framing of the quotient. -/
theorem exists_framing_of_equivariant
    {B : S3 → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ v, ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x => B x v)
    (hΓ : ∀ γ ∈ Γ, ∀ x a, B (γ * x) a = turn γ (B x a)) :
    ∃ τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ p (EuclideanSpace.single i 1)) univ ∧
      ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (B x a)) := by
  let A : S3 → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    ((B x).trans (rightFrame x)).trans
      (hπ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hA : ∀ x a, A x a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (B x a)) := fun x a => rfl
  have hinv : ∀ γ ∈ Γ, ∀ x, A (γ * x) = A x := fun γ hγ x => by
    refine LinearEquiv.ext fun a => ?_
    have h1 := mfderiv_comp x (hπ.mdifferentiable (by simp) (γ * x))
      ((contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ) x).mdifferentiableAt (by simp))
    have h2 : π ∘ (fun y => γ * y) = π := funext fun y => ((heq y (γ * y)).2 ⟨γ, hγ, rfl⟩).symm
    rw [h2] at h1
    rw [hA, hA, hΓ γ hγ, ← mfderiv_mul_left_rightFrame]
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      T (rightFrame x (B x a))) h1).symm
  let τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun p =>
    A (hs p).choose
  have hτ : ∀ x a, τ (π x) a = A x a := fun x a => by
    obtain ⟨γ, hγ, h⟩ := (heq x (hs (π x)).choose).1 (hs (π x)).choose_spec.symm
    show A (hs (π x)).choose a = A x a
    rw [h, hinv γ hγ]
  refine ⟨τ, Manifold.TranslationFilling.isLocalFrameOn_of_contMDiffOn fun v =>
    contMDiffOn_univ.2 fun p => ?_, hτ⟩
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨Φ, hx, hΦ⟩ := hπ x
  have hG : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x : S3 => (⟨π x, A x v⟩ : TangentBundle (𝓡 3) M) :=
    (hπ.contMDiff.contMDiff_tangentMap (by simp)).comp (contMDiff_rightFrame_apply (hB v))
  have hpx : π x ∈ Φ.target := hΦ hx ▸ Φ.toPartialEquiv.map_source hx
  have hτG : ∀ (z : S3) (y : M), π z = y →
      (⟨y, τ y v⟩ : TangentBundle (𝓡 3) M) = ⟨π z, A z v⟩ := by
    rintro z _ rfl
    exact congrArg (Bundle.TotalSpace.mk (π z)) (hτ z v)
  refine (hG.comp_contMDiffOn Φ.contMDiffOn_invFun).contMDiffAt
    (Φ.open_target.mem_nhds hpx) |>.congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hpx] with y hy
  exact hτG _ y ((hΦ (Φ.toPartialEquiv.map_target hy)).trans (Φ.toPartialEquiv.right_inv hy))

/-- **The Berger metric** of a quotient of the sphere, with an orthonormal framing. -/
theorem exists_bergerMetric (hΓ : PreservesFibre Γ) {o : Manifold.Orientation (𝓡 3) M}
    (ho : ∀ (x : S3) (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (π x)),
      (∀ a, A a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a)) →
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
          ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun (π x))
    {t : ℝ} (ht : 0 < t) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x))
      (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      IsOrthonormalFraming g o τ ∧
      ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))) := by
  let B : S3 → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (turnEquiv x).toLinearEquiv.trans (shrinkEquiv ht)
  obtain ⟨τ, hsmooth, hτ⟩ := exists_framing_of_equivariant hπ hs heq (B := B)
    (fun v => (shrinkEquiv ht).toLinearMap.toContinuousLinearMap.contMDiff.comp (contMDiff_turn v))
    fun γ hγ x a => by
      show shrink t (turn (γ * x) a) = turn γ (shrink t (turn x a))
      rw [turn_mul, turn_shrink (hΓ γ hγ)]
  have hpos : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (τ p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p := fun p => by
    obtain ⟨x, rfl⟩ := hs p
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
    let D : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (π x) :=
      (rightFrame x).trans (hπ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    have h1 : _root_.Orientation.congr (B x) x₀ = x₀ := by
      rw [_root_.Orientation.congr_self]
      refine (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
      rw [LinearEquiv.coe_trans, LinearMap.det_comp]
      exact mul_pos (det_shrink_pos ht) ((det_turn x).symm ▸ one_pos)
    have h2 : τ (π x) = (B x).trans D := LinearEquiv.ext fun a => hτ x a
    rw [← hx₀, ← congr_eq_map, h2, _root_.Orientation.congr_trans_apply, h1, congr_eq_map, hx₀]
    exact ho x D fun a => rfl
  obtain ⟨g, hg⟩ := exists_metric_isOrthonormalFraming hsmooth hpos
  exact ⟨g, τ, hg, hτ⟩

end Quotient

end StatementNotions.Berger

end
