/-
Symmetries of the cube and piecewise linear families of maps of the 3-sphere.
-/
import Canon.Lemmas.PiecewiseLinear.CubeInverse

/-!
# Symmetries of the cube

A linear isometry of Euclidean `4`-space that permutes the coordinates and changes some of their
signs is a symmetry of the cube `[-1, 1]⁴`: it preserves the maximum norm, so it commutes with the
radial projection of the round sphere onto the boundary of the cube.  Conjugation by such a
symmetry therefore keeps a family of maps of the sphere piecewise linear.

* `Knot.signedPerm σ ε`: the linear map `v ↦ (i ↦ ε i * v (σ i))` of `Fin 4 → ℝ`.
* `Knot.cubeNormalize_signedPerm`: it commutes with the projection to the cube when the factors
  `ε i` are signs.
* `Knot.exists_selection_conj_signedPerm`: the conjugate of a piecewise linear family of maps of
  the round sphere by a symmetry of the cube is piecewise linear.
-/

namespace Knot

open Metric

/-- The linear map of `ℝ⁴` that permutes the coordinates by `σ` and multiplies them by the
factors `ε`: the vector `v` goes to `i ↦ ε i * v (σ i)`. -/
def signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun i => ε i • LinearMap.proj (σ i)

/-- The coordinates of the image of a vector under `Knot.signedPerm`. -/
theorem signedPerm_apply (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    signedPerm σ ε v i = ε i * v (σ i) :=
  rfl

/-- A permutation of the coordinates with changes of sign preserves the maximum norm. -/
theorem norm_signedPerm (σ : Equiv.Perm (Fin 4)) {ε : Fin 4 → ℝ} (hε : ∀ i, |ε i| = 1)
    (v : Fin 4 → ℝ) : ‖signedPerm σ ε v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    rw [signedPerm_apply, Real.norm_eq_abs, abs_mul, hε i, one_mul, ← Real.norm_eq_abs]
    exact norm_le_pi_norm v (σ i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    have h := norm_le_pi_norm (signedPerm σ ε v) (σ.symm j)
    rwa [signedPerm_apply, Real.norm_eq_abs, abs_mul, hε, one_mul, Equiv.apply_symm_apply,
      ← Real.norm_eq_abs] at h

/-- A permutation of the coordinates with changes of sign commutes with the radial projection to
the boundary of the cube. -/
theorem cubeNormalize_signedPerm (σ : Equiv.Perm (Fin 4)) {ε : Fin 4 → ℝ} (hε : ∀ i, |ε i| = 1)
    (v : Fin 4 → ℝ) : cubeNormalize (signedPerm σ ε v) = signedPerm σ ε (cubeNormalize v) := by
  rw [cubeNormalize_eq, cubeNormalize_eq, norm_signedPerm σ hε, map_smul]

/-- If a linear isometry of Euclidean `4`-space permutes the coordinates by `σ` and multiplies
them by the factors `ε`, these factors are signs. -/
theorem abs_eq_one_of_linearIsometryEquiv_apply
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ℝ) (hR : ∀ x i, R x i = ε i * x (σ i)) (i : Fin 4) : |ε i| = 1 := by
  have h1 := R.norm_map (EuclideanSpace.single (σ i) (1 : ℝ))
  have h2 : R (EuclideanSpace.single (σ i) (1 : ℝ)) = EuclideanSpace.single i (ε i) := by
    ext j
    rw [hR]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, σ.injective.ne hj]
  rw [h2] at h1
  simpa using h1

/-- The inverse of a linear isometry of Euclidean `4`-space that permutes the coordinates by `σ`
and multiplies them by the factors `ε` permutes them by the inverse of `σ`, with the factors
`ε ∘ σ⁻¹`. -/
theorem linearIsometryEquiv_symm_apply
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ℝ) (hR : ∀ x i, R x i = ε i * x (σ i)) (z : EuclideanSpace ℝ (Fin 4))
    (j : Fin 4) : R.symm z j = ε (σ.symm j) * z (σ.symm j) := by
  have h1 := hR (R.symm z) (σ.symm j)
  rw [R.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have h2 := abs_eq_one_of_linearIsometryEquiv_apply R σ ε hR (σ.symm j)
  have h3 : ε (σ.symm j) * ε (σ.symm j) = 1 := by
    rw [← abs_mul_abs_self, h2, one_mul]
  rw [h1, ← mul_assoc, h3, one_mul]

/-- The conjugate of a piecewise linear family of maps of the round sphere by a symmetry of the
cube is piecewise linear.  Here `R` is a linear isometry of Euclidean `4`-space that permutes the
coordinates and changes some of their signs, and `f`, `g` are the maps of the sphere induced by
`R` and by its inverse. -/
theorem exists_selection_conj_signedPerm
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))}
    (hA : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
      ∃ a ∈ A, cubeNormalize (h p : EuclideanSpace ℝ (Fin 4)).ofLp =
        a (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)))
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ℝ) (hR : ∀ x i, R x i = ε i * x (σ i))
    {f g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ∀ x, (f x : EuclideanSpace ℝ (Fin 4)) = R x)
    (hg : ∀ x, (g x : EuclideanSpace ℝ (Fin 4)) = R.symm x) :
    ∃ A' : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)),
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
        ∃ a' ∈ A', cubeNormalize (f (h (g p.1, p.2)) : EuclideanSpace ℝ (Fin 4)).ofLp =
          a' (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) := by
  classical
  have hε := abs_eq_one_of_linearIsometryEquiv_apply R σ ε hR
  have hε' : ∀ j, |(ε ∘ σ.symm) j| = 1 := fun j => hε (σ.symm j)
  have hRofLp : ∀ x : EuclideanSpace ℝ (Fin 4), (R x).ofLp = signedPerm σ ε x.ofLp :=
    fun x => funext fun i => hR x i
  have hSofLp : ∀ z : EuclideanSpace ℝ (Fin 4),
      (R.symm z).ofLp = signedPerm σ.symm (ε ∘ σ.symm) z.ofLp :=
    fun z => funext fun j => linearIsometryEquiv_symm_apply R σ ε hR z j
  have hB : ∀ x, ∃ b ∈ ({(signedPerm σ.symm (ε ∘ σ.symm)).toAffineMap} :
        Finset ((Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))),
      cubeNormalize (g x : EuclideanSpace ℝ (Fin 4)).ofLp =
        b (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) := by
    intro x
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [hg, hSofLp, cubeNormalize_signedPerm σ.symm hε']
    rfl
  obtain ⟨A₁, hA₁⟩ := exists_selection_comp hA hB (AffineMap.id ℝ ℝ) (s := id)
    (T := Set.univ) (fun t _ => rfl)
  refine ⟨A₁.image fun a => (signedPerm σ ε).toAffineMap.comp a, fun p => ?_⟩
  obtain ⟨a, ha, h1⟩ := hA₁ p trivial
  refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
  rw [hf, hRofLp, cubeNormalize_signedPerm σ hε]
  exact congrArg (signedPerm σ ε) h1

end Knot
