import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert

/-!
# The corner of a minimal projection

Let a star algebra act on `U` by `Π` and on `H` by `π`, let `e` be an element whose corner is made
of scalar multiples of `e` and which `π` sends to the projection onto a cyclic unit vector `s`, and
let `E` be a space mapped isometrically into `Π e U`. Then `H ⊗ E` is mapped isometrically into `U`
by `π m s ⊗ x ↦ Π m x`, intertwining `π ⊗ 1` with `Π` and carrying whatever commutes with `Π` to
its restriction to `E`.

## Main results

* `VonNeumannAlgebra.exists_isometry_of_minimal`: the isometry.
-/

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {𝒜 : Type*} [Semiring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
  {H E U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

/-- **The isometry of a minimal corner.** -/
theorem exists_isometry_of_minimal (Φ : 𝒜 →⋆ₐ[ℂ] (U →L[ℂ] U)) (π : 𝒜 →⋆ₐ[ℂ] (H →L[ℂ] H))
    (e : 𝒜) (hmin : ∀ m, ∃ c : ℂ, e * m * e = c • e) (hstar : star e = e) (s : H) (hs : ‖s‖ = 1)
    (hfix : π e s = s) (horb : ∀ h, ∃ m, π m s = h) (J : E →ₗᵢ[ℂ] U)
    (hJ : ∀ x, Φ e (J x) = J x) :
    ∃ V : HilbertTensor H E →ₗᵢ[ℂ] U,
      (∀ m x, V (tensorVector (π m s) x) = Φ m (J x)) ∧
      (∀ m z, V (leftAmp (π m) z) = Φ m (V z)) ∧
      ∀ (b : U →L[ℂ] U) (b₀ : E →L[ℂ] E), (∀ m, b ∘L Φ m = Φ m ∘L b) →
        (∀ x, b (J x) = J (b₀ x)) → ∀ z, b (V z) = V (rightAmp b₀ z) := by
  have hinner : ∀ m m' x y,
      ⟪Φ m (J x), Φ m' (J y)⟫_ℂ = ⟪π m s, π m' s⟫_ℂ * ⟪x, y⟫_ℂ := by
    intro m m' x y
    obtain ⟨c, hc⟩ := hmin (star m * m')
    have h1 : ⟪Φ m (J x), Φ m' (J y)⟫_ℂ = c * ⟪x, y⟫_ℂ := by
      have h : ⟪Φ (m * e) (J x), Φ (m' * e) (J y)⟫_ℂ = c * ⟪x, y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right (Φ (m * e)),
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
          star_mul, hstar, ← mul_assoc, mul_assoc e, hc, map_smul, smul_apply, inner_smul_right,
          hJ, J.inner_map_map]
      rwa [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hJ, hJ] at h
    have h2 : ⟪π m s, π m' s⟫_ℂ = c := by
      have h : ⟪π (m * e) s, π (m' * e) s⟫_ℂ = c := by
        rw [← ContinuousLinearMap.adjoint_inner_right (π (m * e)),
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
          star_mul, hstar, ← mul_assoc, mul_assoc e, hc, map_smul, smul_apply, inner_smul_right,
          hfix, inner_self_eq_norm_sq_to_K, hs]
        simp
      rwa [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hfix] at h
    rw [h1, h2]
  have huniq : ∀ m m', π m s = π m' s → ∀ x, Φ m (J x) = Φ m' (J x) := by
    intro m m' h x
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, hinner, h]
    ring
  choose g hg using horb
  let f : H →ₗ[ℂ] E →ₗ[ℂ] U :=
    LinearMap.mk₂ ℂ (fun h x => Φ (g h) (J x))
      (fun h h' x => by
        rw [huniq (g (h + h')) (g h + g h') (by rw [map_add, add_apply, hg, hg, hg]) x, map_add,
          add_apply])
      (fun c h x => by
        rw [huniq (g (c • h)) (c • g h) (by rw [map_smul, smul_apply, hg, hg]) x, map_smul,
          smul_apply])
      (fun h x y => by rw [map_add, map_add]) (fun c h x => by rw [map_smul, map_smul])
  obtain ⟨V, hV⟩ := exists_isometry f fun h h' x y => by
    show ⟪Φ (g h) (J x), Φ (g h') (J y)⟫_ℂ = _
    rw [hinner, hg, hg]
  have hVm : ∀ m x, V (tensorVector (π m s) x) = Φ m (J x) := fun m x =>
    (hV _ x).trans (huniq _ m (hg _) x)
  refine ⟨V, hVm, fun m => DFunLike.congr_fun (?_ : V.toContinuousLinearMap ∘L leftAmp (π m) =
    Φ m ∘L V.toContinuousLinearMap), fun b b₀ hb hb₀ => DFunLike.congr_fun
      (?_ : b ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L rightAmp b₀)⟩
  · refine HilbertTensor.ext fun h x => ?_
    show V (leftAmp (π m) (tensorVector h x)) = Φ m (V (tensorVector h x))
    conv_lhs => rw [← hg h, leftAmp_eq_map, map_tensorVector, one_apply_eq_self,
      ← mul_apply_eq_comp, ← map_mul, hVm, map_mul, mul_apply_eq_comp]
    exact congrArg (Φ m) (hV h x).symm
  · refine HilbertTensor.ext fun h x => ?_
    show b (V (tensorVector h x)) = V (rightAmp b₀ (tensorVector h x))
    rw [rightAmp_eq_map, map_tensorVector, one_apply_eq_self, ← hg h, hVm, hVm, ← hb₀]
    exact DFunLike.congr_fun (hb (g h)) (J x)

end VonNeumannAlgebra
