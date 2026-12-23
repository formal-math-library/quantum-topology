/-
The three-sphere without a point as a three-space, with given coordinates near the point.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereConnected
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The three-sphere without a ball

A ball in the three-sphere may be turned inside out: its complement is a ball as well, and the
coordinates of the first one are carried to those of the second one by the inversion.

## Main result

* `Manifold.exists_inversion_chart`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Manifold

/-- The stereographic projections from opposite points differ by the inversion. -/
theorem neg_stereoInv_neg_inversion {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    -Knot.stereoInv (-EuclideanGeometry.inversion 0 1 x) = Knot.stereoInv x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hi : EuclideanGeometry.inversion 0 1 x = (‖x‖⁻¹ ^ 2) • x := by
    simp [EuclideanGeometry.inversion, dist_zero_right]
  have hni : ‖-EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
    rw [norm_neg, hi, norm_smul, norm_pow, norm_inv, norm_norm]
    field_simp
  apply Subtype.ext
  rw [coe_neg_sphere, Knot.stereoInv_apply, Knot.stereoInv_apply, hni, hi]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stereoInv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Knot.stereoInv :=
  fun x => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
    (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
    (Knot.mfderiv_stereoInv_bijective x)

/-- The three-sphere without the image of the origin, in the coordinates of the opposite
stereographic projection. -/
theorem exists_inversion_chart_stereoInv :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
      InjOn f {Knot.stereoInv 0}ᶜ ∧ f '' {Knot.stereoInv 0}ᶜ = univ ∧
      (∀ y ≠ Knot.stereoInv 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y) ∧
      ∀ x, x ≠ 0 → f (Knot.stereoInv x) = EuclideanGeometry.inversion 0 1 x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => -Knot.stereoInv (-x) with hψ
  have hinj : Injective ψ := fun x y h => neg_injective (Knot.stereoInv_injective (neg_injective h))
  have hran : range ψ = {Knot.stereoInv 0}ᶜ := by
    ext y
    have h1 : y ∈ range ψ ↔ -y ∈ range Knot.stereoInv := by
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨-x, (neg_neg _).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨-x, by simp [hψ, hx]⟩
    have h2 : Knot.spherePole = -Knot.stereoInv 0 := by
      apply Subtype.ext
      rw [coe_neg_sphere, Knot.stereoInv_zero]
      ext i
      fin_cases i <;> simp [Knot.spherePole]
    rw [h1, Knot.range_stereoInv_eq_compl_pole, h2, mem_compl_singleton_iff, neg_injective.ne_iff,
      mem_compl_singleton_iff]
  have hneg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => -x :=
    (ContinuousLinearEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).toDiffeomorph.isLocalDiffeomorph
  let A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun x =>
    ((hneg x).comp _ _ (isLocalDiffeomorph_stereoInv (-x))).comp _ _ (A.isLocalDiffeomorph _)
  have hleft : ∀ x, invFun ψ (ψ x) = x := leftInverse_invFun hinj
  refine ⟨invFun ψ, ?_, ?_, ?_, ?_⟩
  · rw [← hran]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hleft, hleft] at h
    rw [h]
  · rw [← hran]
    exact eq_univ_of_forall fun x => ⟨ψ x, mem_range_self x, hleft x⟩
  · intro y hy
    obtain ⟨x, rfl⟩ : y ∈ range ψ := by
      rw [hran]
      exact hy
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (hloc x)
      ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x)
      (Filter.Eventually.of_forall hleft)
  · intro x hx
    rw [← neg_stereoInv_neg_inversion hx]
    exact hleft _

/-- A ball in the three-sphere preserves the orientation, possibly after the point reflection. -/
theorem exists_preserves_comp_isometry
    {b : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hbs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), (∀ x, R (R x) = x) ∧
      (Orientation.euclidean 3).Preserves (sphereOrientation 3) (b ∘ R) := by
  rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg (sphereOrientation 3) (n := ∞)
    (by simp) (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))) (fun x _ => hbs x) with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ _, fun x => rfl, fun x => h x trivial⟩
  refine ⟨LinearIsometryEquiv.neg ℝ, fun x => neg_neg x, fun x => ?_⟩
  have hn : (Orientation.euclidean 3).Reverses (Orientation.euclidean 3)
      (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [Orientation.euclidean_reverses_continuousLinearEquiv_iff,
      show ((ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
        EuclideanSpace ℝ (Fin 3)).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
        (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by simp, LinearMap.det_smul]
    norm_num
  exact Orientation.PreservesAt.comp (g := b) (f := fun x : EuclideanSpace ℝ (Fin 3) => -x)
    (Orientation.preservesAt_neg_left_iff.2 (h (-x) trivial)) (hn x)
    ((hbs _).contMDiffAt.mdifferentiableAt (by simp))
    ((ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)).differentiableAt.mdifferentiableAt)

/-- **The complement of a ball in the three-sphere is a ball.** -/
theorem exists_inversion_chart
    {b : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : IsOpenEmbedding b) (hbs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3),
      InjOn f {b 0}ᶜ ∧ f '' {b 0}ᶜ = univ ∧
      (∀ y ≠ b 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y) ∧
      ∀ x, x ≠ 0 → ‖x‖ ≤ 2 → f (b x) = EuclideanGeometry.inversion 0 1 x := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := connectedSpace_sphere 3
  obtain ⟨R, hR, hRo⟩ := exists_preserves_comp_isometry hbs
  obtain ⟨f, hfi, hfu, hfs, hf⟩ := exists_inversion_chart_stereoInv
  let D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hD : ∀ x, D x = (2 : ℝ) • x := fun x => rfl
  have hDo : (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) D := by
    rw [Orientation.euclidean_preserves_continuousLinearEquiv_iff,
      show (D.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = (2 : ℝ) • LinearMap.id from
        LinearMap.ext fun v => hD v, LinearMap.det_smul]
    norm_num
  have hDs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D := D.toDiffeomorph.isLocalDiffeomorph
  have hRs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (b ∘ R) := fun x =>
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hbs _)
  obtain ⟨g, -, -, hg⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected (sphereOrientation 3)
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
    (i := (b ∘ R) ∘ D) (i' := Knot.stereoInv ∘ D)
    (fun x => (hDs x).comp _ _ (hRs _)) ((hb.injective.comp R.injective).comp D.injective)
    (fun x => (hRo (D x)).comp (hDo x) ((hRs _).contMDiffAt.mdifferentiableAt (by simp))
      ((hDs x).contMDiffAt.mdifferentiableAt (by simp))) (fun _ => mem_univ _)
    (fun x => (hDs x).comp _ _ (isLocalDiffeomorph_stereoInv _))
    (Knot.stereoInv_injective.comp D.injective)
    (fun x => (Knot.preserves_stereoInv (D x)).comp (hDo x)
      ((isLocalDiffeomorph_stereoInv _).contMDiffAt.mdifferentiableAt (by simp))
      ((hDs x).contMDiffAt.mdifferentiableAt (by simp))) (fun _ => mem_univ _)
  have hgb : ∀ x, ‖x‖ ≤ 2 → g (b x) = Knot.stereoInv (R x) := fun x hx => by
    have h := hg ((2 : ℝ)⁻¹ • R x) (by
      rw [mem_closedBall_zero_iff, norm_smul, R.norm_map]
      norm_num
      linarith)
    simpa [hD, hR] using h
  have hg0 : ∀ y, y ≠ b 0 → g y ≠ Knot.stereoInv 0 := fun y hy h => hy (g.injective (h.trans (by
    simpa using (hgb 0 (by simp)).symm)))
  refine ⟨R ∘ f ∘ g, fun y hy z hz h => g.injective (hfi (hg0 y hy) (hg0 z hz) (R.injective h)),
    eq_univ_of_forall fun x => ?_, fun y hy => ?_, fun x hx hx2 => ?_⟩
  · obtain ⟨z, hz, hzx⟩ : R x ∈ f '' {Knot.stereoInv 0}ᶜ := hfu ▸ mem_univ _
    refine ⟨g.symm z, fun h => hz ?_, ?_⟩
    · rw [mem_singleton_iff] at h ⊢
      rw [← g.apply_symm_apply z, h, hgb 0 (by simp), map_zero]
    · rw [comp_apply, comp_apply, g.apply_symm_apply, hzx, hR]
  · exact ((g.isLocalDiffeomorph y).comp _ _ (hfs _ (hg0 y hy))).comp _ _
      (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
  · rw [comp_apply, comp_apply, hgb x hx2, hf _ (by simpa using hx)]
    have h : R (EuclideanGeometry.inversion 0 1 (R x)) = EuclideanGeometry.inversion 0 1 x := by
      simp [EuclideanGeometry.inversion, hR]
    exact h

end Manifold

end
