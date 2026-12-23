/-
Polar coordinates of a glueing in standard position.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.LinearAlgebra.RayMapRigidity
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polar coordinates of a glueing in standard position

The polar coordinates of glueing data may be precomposed with a rotation and with the reflection
in the first axis.  So they can be chosen such that both local coordinates carry a given
orientation of the plane to that of the surface and the first axis to the two marked rays.

## Main results

* `FarTopology.ConformalBlocks.exists_polar_position`: the coordinates in standard position.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Module
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotation of the plane by an angle adds it to the directions. -/
theorem exists_polar_rotation (β : ℝ) :
    ∃ L : E₂ ≃ₗ[ℝ] E₂, ∀ r θ, L (polar r θ) = polar r (θ + β) := by
  let L : E₂ →ₗ[ℝ] E₂ :=
    { toFun := fun v =>
        !₂[Real.cos β * v 0 - Real.sin β * v 1, Real.sin β * v 0 + Real.cos β * v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }
  let L' : E₂ →ₗ[ℝ] E₂ :=
    { toFun := fun v =>
        !₂[Real.cos β * v 0 + Real.sin β * v 1, -(Real.sin β * v 0) + Real.cos β * v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp <;> ring }
  have h := Real.sin_sq_add_cos_sq β
  have h₁ : L.comp L' = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    ext i
    fin_cases i
    · simp [L, L']; linear_combination (v 0) * h
    · simp [L, L']; linear_combination (v 1) * h
  have h₂ : L'.comp L = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    ext i
    fin_cases i
    · simp [L, L']; linear_combination (v 0) * h
    · simp [L, L']; linear_combination (v 1) * h
  refine ⟨LinearEquiv.ofLinearMap L L' h₁ h₂, fun r θ => ?_⟩
  ext i
  fin_cases i <;> simp [L, polar, Real.cos_add, Real.sin_add] <;> ring

/-- The reflection of the plane in the first axis reverses the directions and the
orientations. -/
theorem exists_polar_reflection :
    ∃ R : E₂ ≃ₗ[ℝ] E₂, (∀ r θ, R (polar r θ) = polar r (-θ)) ∧
      ∀ o : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂)), Orientation.map _ R o = -o := by
  let R : E₂ →ₗ[ℝ] E₂ :=
    { toFun := fun v => !₂[v 0, -v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }
  have h : R.comp R = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    ext i
    fin_cases i <;> simp [R]
  refine ⟨LinearEquiv.ofLinearMap R R h h, fun r θ => ?_, fun o => ?_⟩
  · ext i
    fin_cases i <;> simp [R, polar]
  · rw [Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)]
    show LinearMap.det R < 0
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, R]

/-- A linear map of the plane which moves the directions by `f` moves their rays by `f`. -/
theorem rayMap_planeRay_of_polar (L : E₂ ≃ₗ[ℝ] E₂) {f : ℝ → ℝ}
    (hL : ∀ r θ, L (polar r θ) = polar r (f θ)) (θ : ℝ) :
    Module.Ray.map L (planeRay θ) = planeRay (f θ) := by
  rw [planeRay, Module.Ray.map_apply]
  exact (ray_eq_iff _ _).2 (hL 1 θ ▸ SameRay.refl _)

/-- The map of rays of a composite is the composite of the maps of rays. -/
theorem rayMap_trans {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] (L : V₁ ≃ₗ[ℝ] V₂) (M : V₂ ≃ₗ[ℝ] V₃)
    (u : Module.RaySpace V₁) :
    Module.Ray.map (L.trans M) u = Module.Ray.map M (Module.Ray.map L u) := by
  induction u using Module.Ray.ind with
  | h v hv => rfl

/-- The differential at the origin of a map of the plane precomposed with a linear map. -/
theorem mfderiv_comp_linear {M : Type*} [TopologicalSpace M] [ChartedSpace E₂ M] {P : E₂ → M}
    (L : E₂ ≃ₗ[ℝ] E₂) (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (v : E₂) :
    mfderiv (𝓡 2) (𝓡 2) (fun w => P (L w)) 0 v = mfderiv (𝓡 2) (𝓡 2) P 0 (L v) := by
  have hL : HasMFDerivAt (𝓡 2) (𝓡 2) L (0 : E₂) L.toContinuousLinearEquiv.toContinuousLinearMap :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hP' : HasMFDerivAt (𝓡 2) (𝓡 2) P (L 0) (mfderiv (𝓡 2) (𝓡 2) P 0) := by
    rw [map_zero]
    exact hP.hasMFDerivAt
  exact DFunLike.congr_fun (hP'.comp 0 hL).mfderiv v

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Polar coordinates in standard position**: the two local coordinates of glueing data can be
chosen to carry a given orientation of the plane to that of the surface and the first axis to
the marked rays. -/
theorem exists_polar_position (G : S.Glueing p q c S')
    (o : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂))) :
    ∃ (P Q : E₂ → S.surface.carrier)
      (A : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier))
      (B : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier))
      (Ψ : ℝ × ℝ → S'.surface.carrier) (ε : ℝ), 0 < ε ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = p ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = q ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    (∀ θ, Ψ (0, θ) = G.seam (Module.Ray.map A (planeRay θ))) ∧
    (∀ r θ, 0 < r → r < ε → G.collapse (Ψ (r, θ)) = P (polar r θ)) ∧
    (∀ r θ, -ε < r → r < 0 → G.collapse (Ψ (r, θ)) = Q (polar (-r) (-θ))) ∧
    Orientation.map _ A o = S.surface.orientation.toFun p ∧
    Orientation.map _ B o = S.surface.orientation.toFun q ∧
    Module.Ray.map A (planeRay 0) = S.ray p ∧ Module.Ray.map B (planeRay 0) = S.ray q := by
  by_contra hG
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hc, hΨ, hΨ0, hpos, hneg⟩ :=
    G.exists_polar
  obtain ⟨-, C, hC, hCo, hCr⟩ := G.isGlueingMap
  obtain ⟨R, hR, hRo⟩ := exists_polar_reflection
  obtain ⟨β, hβ⟩ := exists_planeRay_eq (Module.Ray.map A.symm (S.ray p))
  obtain ⟨T, hT⟩ := exists_polar_rotation β
  -- the change of directions: a rotation, after a reflection if needed
  obtain ⟨σ, L, hσ, hL, hLo⟩ : ∃ (σ : ℝ) (L : E₂ ≃ₗ[ℝ] E₂), (σ = 1 ∨ σ = -1) ∧
      (∀ r θ, L (polar r θ) = polar r (σ * θ + β)) ∧
      Orientation.map _ (L.trans A) o = S.surface.orientation.toFun p := by
    have : FiniteDimensional ℝ (TangentSpace (𝓡 2) (p : S.surface.carrier)) :=
      inferInstanceAs (FiniteDimensional ℝ E₂)
    rcases Orientation.eq_or_eq_neg (Orientation.map _ (T.trans A) o)
      (S.surface.orientation.toFun p) (Fintype.card_fin _) with h | h
    · exact ⟨1, T, Or.inl rfl, fun r θ => by rw [one_mul, hT], h⟩
    · refine ⟨-1, R.trans T, Or.inr rfl, fun r θ => by
        rw [neg_one_mul, LinearEquiv.trans_apply, hR, hT], ?_⟩
      rw [LinearEquiv.trans_assoc, Manifold.Orientation.map_trans_apply, hRo,
        Orientation.map_neg, h]
      exact neg_neg (S.surface.orientation.toFun (p : S.surface.carrier))
  obtain ⟨L', hL'⟩ : ∃ L' : E₂ ≃ₗ[ℝ] E₂, ∀ r θ, L' (polar r θ) = polar r (σ * θ - β) := by
    obtain ⟨T', hT'⟩ := exists_polar_rotation (-β)
    rcases hσ with rfl | rfl
    · exact ⟨T', fun r θ => by rw [hT', one_mul, sub_eq_add_neg]⟩
    · exact ⟨R.trans T', fun r θ => by
        rw [LinearEquiv.trans_apply, hR, hT', neg_one_mul, sub_eq_add_neg]⟩
  let Λ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
    (LinearEquiv.smulOfNeZero ℝ ℝ σ (by rcases hσ with rfl | rfl <;> norm_num)))
      |>.toContinuousLinearEquiv
  let φ : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
    { toEquiv := Λ.toEquiv.trans (Equiv.addRight ((0 : ℝ), β))
      contMDiff_toFun := (Λ.contDiff.add contDiff_const).contMDiff
      contMDiff_invFun := (Λ.symm.contDiff.comp
        (contDiff_id.add (contDiff_const (c := -((0 : ℝ), β))))).contMDiff }
  have hφ : ∀ r θ, φ (r, θ) = (r, σ * θ + β) := fun r θ => by
    show (r + 0, σ * θ + β) = _
    rw [add_zero]
  have hrayA : Module.Ray.map A (planeRay β) = S.ray p := by
    rw [hβ]
    exact (Module.Ray.map A).apply_symm_apply _
  have hdP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0 := hP.mdifferentiableAt (by simp)
  have hdQ : MDifferentiableAt (𝓡 2) (𝓡 2) Q 0 := hQ.mdifferentiableAt (by simp)
  have hc' : ∀ θ, c (Module.Ray.map (L.trans A) (planeRay θ)) =
      Module.Ray.map (L'.trans B) (planeRay (-θ)) := fun θ => by
    rw [rayMap_trans, rayMap_trans, rayMap_planeRay_of_polar L hL, hc,
      rayMap_planeRay_of_polar L' hL', mul_neg, neg_add, sub_eq_add_neg]
  -- the orientation at the second point
  have horQ : Orientation.map _ (L'.trans B) o = S.surface.orientation.toFun q := by
    have hrays : ∀ u, Module.Ray.map ((L.trans A).trans C) u =
        Module.Ray.map (R.trans (L'.trans B)) u := fun u => by
      obtain ⟨θ, rfl⟩ := exists_planeRay_eq u
      rw [rayMap_trans (L.trans A), ← hC, hc', rayMap_trans R,
        rayMap_planeRay_of_polar R hR]
    have h := LinearEquiv.orientationMap_eq_of_rayMap_eq hrays o
    rw [Manifold.Orientation.map_trans_apply, hLo, hCo, Manifold.Orientation.map_trans_apply,
      hRo, Orientation.map_neg] at h
    exact (neg_injective h).symm
  refine hG ⟨fun w => P (L w), fun w => Q (L' w), L.trans A, L'.trans B, fun x => Ψ (φ x), ε, hε,
    hP.comp L.toContinuousLinearEquiv.contDiff.contMDiff, by simp [hP0],
    fun v => (hA _).trans (mfderiv_comp_linear L hdP v).symm,
    hQ.comp L'.toContinuousLinearEquiv.contDiff.contMDiff, by simp [hQ0],
    fun v => (hB _).trans (mfderiv_comp_linear L' hdQ v).symm,
    fun θ => IsLocalDiffeomorphAt.comp (𝓡 2) S'.surface.carrier (φ.isLocalDiffeomorph (0, θ))
      (g := Ψ) (by rw [hφ]; exact hΨ _),
    fun θ => ?_, fun r θ h1 h2 => ?_, fun r θ h1 h2 => ?_, hLo, horQ, ?_, ?_⟩
  · show Ψ (φ (0, θ)) = _
    rw [hφ, hΨ0, rayMap_trans, rayMap_planeRay_of_polar L hL]
  · show G.collapse (Ψ (φ (r, θ))) = P (L _)
    rw [hφ, hpos r _ h1 h2, hL]
  · show G.collapse (Ψ (φ (r, θ))) = Q (L' _)
    rw [hφ, hneg r _ h1 h2, hL', mul_neg, neg_add, sub_eq_add_neg]
  · rw [rayMap_trans, rayMap_planeRay_of_polar L hL, mul_zero, zero_add, hrayA]
  · rw [← hCr, ← hrayA, hc, rayMap_trans, rayMap_planeRay_of_polar L' hL', mul_zero, zero_sub]

end FarTopology.ConformalBlocks
