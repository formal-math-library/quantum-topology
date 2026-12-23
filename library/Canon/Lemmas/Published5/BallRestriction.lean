/-
Diffeomorphisms of Euclidean space that keep the unit ball, on the unit sphere.
-/
import Canon.Lemmas.Knot.AmbientIsotopyDet
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Manifold.CompactIsotopy

/-!
# Restriction to the boundary of the ball

An isotopy of Euclidean space whose last stage keeps the unit ball preserves the orientation of the
unit sphere.

## Main results

* `Published5.det_fderiv_pos`: the stages of an isotopy preserve the orientation of the space.
* `Published5.preserves_of_det_pos`: if a map keeps the ball and the orientation of the space, then
  it keeps the orientation of the sphere.
-/

open Manifold Metric Module Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5

/-- A continuous real function without zeros has one sign. -/
theorem pos_of_continuous_of_ne_zero {D : ℝ → ℝ} (hD : Continuous D) (h0 : ∀ s, D s ≠ 0)
    (h : 0 < D 0) (s : ℝ) : 0 < D s := by
  by_contra hs
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hD ⟨s, not_lt.1 hs⟩ ⟨0, h.le⟩
  exact h0 r hr

variable {n : ℕ}

/-- The stages of an isotopy of Euclidean space have differentials with positive determinants. -/
theorem det_fderiv_pos {ψ : ℝ → EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)}
    (hψ : IsCompactlySupportedIsotopy (𝓡 n) ψ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < (fderiv ℝ (ψ s) x).det := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) => ψ p.1 p.2 := by
    have h1 := hψ.1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact h1.contDiff
  refine pos_of_continuous_of_ne_zero (D := fun s => (fderiv ℝ (ψ s) x).det) ?_ (fun s h0 => ?_)
    ?_ s
  · refine ContinuousLinearMap.continuous_det.comp ?_
    have h1 (s : ℝ) := Knot.fderiv_slice (Φ := fun s => ψ s) hs s x
    simp only [h1]
    exact ((hs.continuous_fderiv (by simp)).comp (Continuous.prodMk_left x)).clm_comp
      continuous_const
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h1 : HasFDerivAt ((ψ s).symm ∘ ψ s) _ x :=
      ((ψ s).symm.contMDiff.contDiff.differentiable (by simp) (ψ s x)).hasFDerivAt.comp x
        ((ψ s).contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [show (ψ s).symm ∘ ψ s = id from funext fun y => (ψ s).symm_apply_apply y] at h1
    have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_id x)) v
    have h3 : fderiv ℝ (ψ s) x v = 0 := hv
    rw [ContinuousLinearMap.comp_apply, h3, map_zero] at h2
    exact hv0 h2.symm
  · show 0 < (fderiv ℝ (ψ 0) x).det
    rw [hψ.2.1, show ⇑(Diffeomorph.refl (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞) = id from rfl,
      fderiv_id]
    simp [ContinuousLinearMap.det]

/-- The determinant of vectors that are all orthogonal to one unit vector vanishes. -/
theorem det_eq_zero_of_inner {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (h : ∀ j, ⟪v j, y⟫ = 0) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v = 0 := by
  rw [Basis.det_apply]
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨y, fun h0 => ?_, funext fun j => ?_⟩
  · have : y = 0 := by
      ext i
      exact congrFun h0 i
    simp [this] at hy
  · refine Eq.trans ?_ (h j)
    simp [Matrix.vecMul, dotProduct, PiLp.inner_apply, Basis.toMatrix_apply]

/-- Of the first vector only the part along the normal of the others counts in a determinant. -/
theorem det_cons_eq {y v : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1)
    {w : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (h : ∀ j, ⟪w j, y⟫ = 0) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons v w) =
      ⟪v, y⟫ * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (Fin.cons y w) := by
  have h1 : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (v - ⟪v, y⟫ • y) w) = 0 :=
    det_eq_zero_of_inner hy (Fin.cases (by simp [inner_sub_left, inner_smul_left, hy]) h)
  have h2 := MultilinearMap.cons_add
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det.toMultilinearMap w
    (v - ⟪v, y⟫ • y) (⟪v, y⟫ • y)
  rw [MultilinearMap.cons_smul, sub_add_cancel] at h2
  exact h2.trans ((congrArg (· + _) h1).trans (zero_add _))

/-- A map that keeps the unit ball does not turn the outer normal of the sphere inwards. -/
theorem inner_fderiv_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → E}
    {x : E} (hf : DifferentiableAt ℝ f x) (hx : ‖x‖ = 1) (hfx : ‖f x‖ = 1)
    (h : ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ 1) : 0 ≤ ⟪fderiv ℝ f x x, f x⟫ := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f x x) 1 :=
    HasFDerivAt.comp_hasDerivAt 1 (by simpa using hf.hasFDerivAt) h1
  have h3 := h2.norm_sq
  rw [one_smul] at h3
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left (nhdsLT_le_nhdsNE 1)
  have h5 : 0 ≤ 2 * ⟪f x, fderiv ℝ f x x⟫ := by
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    rw [slope_def_field, one_smul, hfx]
    have h6 : ‖f (t • x)‖ ≤ 1 := h _ (by
      rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2.le)
    exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (f (t • x))]) (by linarith [ht.2])
  rw [real_inner_comm]
  linarith

/-- If a map of Euclidean space keeps the unit ball and preserves the orientation, then so does its
restriction to the unit sphere. -/
theorem preserves_of_det_pos [NeZero n]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : Differentiable ℝ f) (hb : ∀ y, ‖y‖ ≤ 1 → ‖f y‖ ≤ 1) (hd : ∀ x, 0 < (fderiv ℝ f x).det)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hΦ : MDifferentiable (𝓡 n) (𝓡 n) Φ)
    (h : ∀ x, (Φ x : EuclideanSpace ℝ (Fin (n + 1))) = f x) :
    (sphereOrientation n).Preserves (sphereOrientation n) Φ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro x
  let ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    Subtype.val
  have hι (y) : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) ι y :=
    (contMDiff_coe_sphere y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := ⟨⟨0, by simp [NeZero.pos n]⟩⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    (finBasis ℝ (EuclideanSpace ℝ (Fin n))).adjustToOrientation ((sphereOrientation n).toFun x)
  have hbo : b.orientation = (sphereOrientation n).toFun x :=
    Basis.orientation_adjustToOrientation _ _
  rw [Orientation.preservesAt_sphere_iff_det_pos finrank_euclideanSpace_fin (hΦ x) b hbo]
  have h1 := (basis_orientation_eq_sphereOrientation_iff n x b).1 hbo
  set u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun j =>
    mvfderiv (𝓡 n) ι x (b (finCongr finrank_euclideanSpace_fin.symm j))
  set A := fderiv ℝ f x
  have hfι : (fun p => (Φ p : EuclideanSpace ℝ (Fin (n + 1)))) = f ∘ ι := funext h
  have h2 (v : TangentSpace (𝓡 n) x) :
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun p => (Φ p : EuclideanSpace ℝ (Fin (n + 1)))) x v :
        EuclideanSpace ℝ (Fin (n + 1))) = A (mvfderiv (𝓡 n) ι x v) := by
    rw [hfι, mfderiv_comp x (hf x).mdifferentiableAt (hι x), mfderiv_eq_fderiv]
    rfl
  have h3 (v : TangentSpace (𝓡 n) x) :
      ⟪A (mvfderiv (𝓡 n) ι x v), (Φ x : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 := by
    have h4 : mvfderiv (𝓡 n) ι (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v) ∈
        (ℝ ∙ (Φ x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
      range_mvfderiv_subtypeVal (n := n) (Φ x) ▸ ⟨_, rfl⟩
    rw [← h2]
    refine (congrArg (⟪·, _⟫) ?_).trans (Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_span_singleton_self _) h4)
    exact DFunLike.congr_fun (mfderiv_comp x (hι (Φ x)) (hΦ x)) v
  have h4 : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (A x) fun j => A (u j)) := by
    have h5 := Basis.det_comp (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
      (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (Fin.cons x u)
    refine lt_of_lt_of_eq (mul_pos (hd x) h1) (h5.symm.trans (congrArg _ (funext ?_)))
    exact Fin.cases rfl fun j => rfl
  rw [det_cons_eq (norm_eq_of_mem_sphere (Φ x)) fun j => h3 _] at h4
  have h5 := inner_fderiv_nonneg (hf x) (norm_eq_of_mem_sphere x)
    (h x ▸ norm_eq_of_mem_sphere (Φ x)) hb
  rw [← h x] at h5
  refine lt_of_lt_of_eq (pos_of_mul_pos_right h4 h5) (congrArg _ ?_)
  exact congrArg (Fin.cons _) (funext fun j => (h2 _).symm)

end Published5
