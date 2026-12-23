/-
Tests of Brieskorn manifolds.
-/
import Canon.Manifold3.Brieskorn
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Checks.Manifold3.IcosahedralLink
import Canon.Lemmas.Manifold3.Brieskorn
import Canon.Lemmas.Manifold3.Brieskorn.LensLink
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests of Brieskorn manifolds

Every triple of positive exponents has its link as an oriented manifold, so `Σ(2,3,5)` and
`Σ(2,3,7)` exist; `Σ(2,3,5)` is the orbit space of the binary icosahedral group.  For the exponents
`1, 1, 1` the surface is a plane and the link is the 3-sphere with its standard orientation, as the
boundary of the ball of that plane; the reversed orientation is not the one of the link along the
same embedding.  For `2, 2, 4` the link is the chiral lens space `L(4, 1)`, and only one of its
orientations is that of the link.
-/

namespace Manifold3.BrieskornSanity

open scoped Manifold ContDiff
open Module Complex Metric

/-- Example. The Poincaré sphere `Σ(2,3,5)` and the sphere `Σ(2,3,7)`: their links are Brieskorn
manifolds with the orientations of links of singularities. -/
theorem exists_isBrieskornManifold_two_three :
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (brieskornLink ![2, 3, 5]))
      (_ : IsManifold (𝓡 3) ∞ (brieskornLink ![2, 3, 5]))
      (o : Manifold.Orientation (𝓡 3) (brieskornLink ![2, 3, 5])),
      IsBrieskornManifold ![2, 3, 5] (brieskornLink ![2, 3, 5]) o) ∧
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (brieskornLink ![2, 3, 7]))
      (_ : IsManifold (𝓡 3) ∞ (brieskornLink ![2, 3, 7]))
      (o : Manifold.Orientation (𝓡 3) (brieskornLink ![2, 3, 7])),
      IsBrieskornManifold ![2, 3, 7] (brieskornLink ![2, 3, 7]) o :=
  ⟨exists_isBrieskornManifold fun i => by fin_cases i <;> simp,
    exists_isBrieskornManifold fun i => by fin_cases i <;> simp⟩

/-- Example. The point `(1, i, 0)/√2` lies on the link of `z₀² + z₁² + z₂²`. -/
theorem mem_brieskornLink_two :
    (WithLp.toLp 2 ![((√2)⁻¹ : ℂ), I * ((√2)⁻¹ : ℂ), 0] : EuclideanSpace ℂ (Fin 3)) ∈
      brieskornLink ![2, 2, 2] := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three, mul_pow]

/-- Non-example. The origin is on no link. -/
theorem zero_not_mem_brieskornLink (p : Fin 3 → ℕ) :
    (0 : EuclideanSpace ℂ (Fin 3)) ∉ brieskornLink p := fun h => by
  have := h.1
  simp at this

/-- Non-example. The first unit vector is not on the link of `z₀² + z₁³ + z₂⁵`. -/
theorem single_not_mem_brieskornLink :
    EuclideanSpace.single (0 : Fin 3) (1 : ℂ) ∉ brieskornLink ![2, 3, 5] := fun h => by
  have := h.2
  simp [Fin.sum_univ_three] at this

/-- Property. The outward vector is tangent to the surface and its real product with the point is
positive. -/
theorem brieskornOutward_spec {p : Fin 3 → ℕ} (hp : ∀ i, 1 ≤ p i)
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ brieskornLink p) :
    ∑ i, (p i : ℂ) * z i ^ (p i - 1) * brieskornOutward p z i = 0 ∧
      0 < (inner ℂ z (brieskornOutward p z)).re := by
  refine ⟨?_, ?_⟩
  · rw [← equationDeriv_apply, equationDeriv_brieskornOutward hp z]
    exact hz.2
  · have hz0 : z ≠ 0 := fun h => zero_not_mem_brieskornLink p (h ▸ hz)
    obtain ⟨r, hr, h⟩ := inner_brieskornOutward hp hz0
    simpa [h] using hr

/-- Value. On the standard frame `(e₀, ie₀, e₁, ie₁)` of a complex plane the form is `1`, and on
the frame `(e₀, e₁, ie₀, ie₁)` it is `-1`. -/
theorem kahlerSquare_standard :
    let e : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun i => EuclideanSpace.single i 1
    kahlerSquare ![e 0, I • e 0, e 1, I • e 1] = 1 ∧
      kahlerSquare ![e 0, e 1, I • e 0, I • e 1] = -1 := by
  simp [kahlerSquare, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]

/-- Non-example. With a zero exponent there is no Brieskorn manifold. -/
theorem not_isBrieskornManifold_zero_exponent (p : Fin 3 → ℕ) (i : Fin 3) (hi : p i = 0)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    ¬ IsBrieskornManifold p M o := fun h => by
  have := h.1 i
  omega

/-- Property. A Brieskorn manifold is compact, as its image is closed in the unit sphere. -/
theorem compactSpace_of_isBrieskornManifold (p : Fin 3 → ℕ)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (h : IsBrieskornManifold p M o) : CompactSpace M := by
  obtain ⟨-, F, hF, hrange, -⟩ := h
  have hclosed : IsClosed (brieskornLink p) := by
    refine (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq ?_ continuous_const)
    fun_prop
  have hc : IsCompact (brieskornLink p) :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 3)) 1).of_isClosed_subset hclosed
      fun z hz => by simpa using hz.1
  rw [← hrange, ← Set.image_univ] at hc
  exact ⟨hF.isEmbedding.isInducing.isCompact_iff.2 hc⟩

/-- Non-example. Euclidean space is no Brieskorn manifold. -/
theorem not_isBrieskornManifold_euclidean (p : Fin 3 → ℕ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsBrieskornManifold p (EuclideanSpace ℝ (Fin 3)) o := fun h => by
  have := compactSpace_of_isBrieskornManifold p _ o h
  exact not_compactSpace_iff.2 inferInstance this

/-- Example and non-example. Along the affine map `x ↦ (1 + i x₀, x₁ + i x₂, 0)` of `ℝ³` the
orientation condition, for the exponents `1, 1, 1`, holds for the standard orientation, as the
vectors `(i, 0, 0)`, `(0, 1, 0)`, `(0, i, 0)` follow the outward `(1, 0, 0)` positively; for the
reversed orientation it fails. -/
theorem isLinkOrientationAlong_affine :
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun x =>
      WithLp.toLp 2 ![1 + (x 0 : ℂ) * I, (x 1 : ℂ) + (x 2 : ℂ) * I, 0]
    IsLinkOrientationAlong (fun _ => 1) F (Manifold.Orientation.euclidean 3) ∧
      ¬ IsLinkOrientationAlong (fun _ => 1) F (-Manifold.Orientation.euclidean 3) := by
  intro F
  let L₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![(x 0 : ℂ) * I, (x 1 : ℂ) + (x 2 : ℂ) * I, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have hF : F = fun x => EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
      LinearMap.toContinuousLinearMap L₀ x := by
    funext x
    ext i
    fin_cases i <;> simp [F, L₀]
  have hderiv : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x =
      LinearMap.toContinuousLinearMap L₀ := fun x => by
    rw [mfderiv_eq_fderiv, hF]
    exact ((LinearMap.toContinuousLinearMap L₀).hasFDerivAt.const_add _).fderiv
  let σ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 :=
    finCongr finrank_euclideanSpace_fin
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex σ.symm
  have horient : ∀ x, e.orientation = (Manifold.Orientation.euclidean 3).toFun x := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation_reindex σ.symm
  have hvalue : ∀ (x : EuclideanSpace ℝ (Fin 3))
      (b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)),
      kahlerSquare (Fin.cons (brieskornOutward (fun _ => 1) (F x)) fun i : Fin 3 =>
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x
            (b (finCongr finrank_euclideanSpace_fin.symm i))) = e.det b := fun x b => by
    have hdet : e.det b = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (b ∘ σ.symm) := by
      simp [e, Basis.det_reindex]
    have hcons : ∀ (a : EuclideanSpace ℂ (Fin 3)) (f : Fin 3 → EuclideanSpace ℂ (Fin 3)),
        kahlerSquare (Fin.cons a f) = (inner ℂ a (f 0)).im * (inner ℂ (f 1) (f 2)).im -
          (inner ℂ a (f 1)).im * (inner ℂ (f 0) (f 2)).im +
          (inner ℂ a (f 2)).im * (inner ℂ (f 0) (f 1)).im := fun _ _ => rfl
    rw [hdet, hderiv, Basis.det_apply, Matrix.det_fin_three]
    refine (hcons _ fun i => WithLp.toLp 2 ![((b (σ.symm i)) 0 : ℂ) * I,
      ((b (σ.symm i)) 1 : ℂ) + ((b (σ.symm i)) 2 : ℂ) * I, 0]).trans ?_
    simp [brieskornOutward, F, σ, Basis.toMatrix_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hdetpos : ∀ (x : EuclideanSpace ℝ (Fin 3))
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
      b.orientation = (Manifold.Orientation.euclidean 3).toFun x → 0 < e.det b := by
    intro x b hb
    rw [← horient x] at hb
    have h := (e.orientation_eq_iff_det_pos b).1 hb.symm
    exact h
  refine ⟨fun x b hb => ?_, fun hneg => ?_⟩
  · exact lt_of_lt_of_eq (hdetpos x b hb) (hvalue x b).symm
  · have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨σ.symm 0⟩
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let b := e.adjustToOrientation (-e.orientation)
    have hb : b.orientation = -e.orientation := e.orientation_adjustToOrientation _
    have h1 := hneg x₀ b (hb.trans (congrArg Neg.neg (horient x₀)))
    have h1' : 0 < e.det b := lt_of_lt_of_eq h1 (hvalue x₀ b)
    exact Module.Ray.ne_neg_self e.orientation
      (((e.orientation_eq_iff_det_pos b).2 h1').trans hb)

/-- The identification of `ℝ⁴ = ℂ²` with the complex plane `z₀ + z₁ + z₂ = 0` of `ℂ³` by an
orthonormal complex frame of that plane. -/
theorem exists_planeMap :
    ∃ J : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 3),
      (∀ x y, (inner ℂ (J x) (J y)).re = inner ℝ x y) ∧
      (∀ x y, (inner ℂ (J x) (J y)).im = x 0 * y 1 - x 1 * y 0 + (x 2 * y 3 - x 3 * y 2)) ∧
      Set.range J = {z | ∑ i, z i = 0} := by
  set c : ℝ := (√2)⁻¹ with hc
  set d : ℝ := (√6)⁻¹ with hd
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, inv_pow, Real.sq_sqrt] <;> norm_num
  have hd2 : d ^ 2 = 1 / 6 := by rw [hd, inv_pow, Real.sq_sqrt] <;> norm_num
  let A : EuclideanSpace ℝ (Fin 4) → ℂ := fun x => (x 0 : ℂ) + (x 1 : ℂ) * I
  let B : EuclideanSpace ℝ (Fin 4) → ℂ := fun x => (x 2 : ℂ) + (x 3 : ℂ) * I
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ (Fin 3) := fun x =>
    WithLp.toLp 2 ![(c : ℂ) * A x + (d : ℂ) * B x, -((c : ℂ) * A x) + (d : ℂ) * B x,
      -2 * ((d : ℂ) * B x)]
  let J₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) :=
    { toFun := f
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [f, A, B] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [f, A, B] <;> ring }
  refine ⟨LinearMap.toContinuousLinearMap J₀, fun x y => ?_, fun x y => ?_, ?_⟩
  · simp [J₀, f, A, B, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    linear_combination 2 * (x 0 * y 0 + x 1 * y 1) * hc2 + 6 * (x 2 * y 2 + x 3 * y 3) * hd2
  · simp [J₀, f, A, B, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination 2 * (x 0 * y 1 - x 1 * y 0) * hc2 + 6 * (x 2 * y 3 - x 3 * y 2) * hd2
  · ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, rfl⟩
      simp [J₀, f, Fin.sum_univ_three]
      ring
    · have hz' : z 0 + z 1 + z 2 = 0 := by simpa [Fin.sum_univ_three] using hz
      have hcC : (c : ℂ) ^ 2 = 1 / 2 := by
        have := congrArg (fun t : ℝ => (t : ℂ)) hc2
        push_cast at this
        exact this
      have hdC : (d : ℂ) ^ 2 = 1 / 6 := by
        have := congrArg (fun t : ℝ => (t : ℂ)) hd2
        push_cast at this
        exact this
      set a : ℂ := (c : ℂ) * (z 0 - z 1) with ha
      set b : ℂ := (d : ℂ) * (z 0 + z 1 - 2 * z 2) with hb
      refine ⟨WithLp.toLp 2 ![a.re, a.im, b.re, b.im], ?_⟩
      ext i
      fin_cases i <;> simp [J₀, f, A, B, re_add_im]
      · rw [ha, hb]
        linear_combination (z 0 - z 1) * hcC + (z 0 + z 1 - 2 * z 2) * hdC - (1 / 3) * hz'
      · rw [ha, hb]
        linear_combination -(z 0 - z 1) * hcC + (z 0 + z 1 - 2 * z 2) * hdC - (1 / 3) * hz'
      · rw [hb]
        linear_combination -2 * (z 0 + z 1 - 2 * z 2) * hdC - (1 / 3) * hz'

/-- Example and non-example. For the exponents `1, 1, 1` the link is the 3-sphere with its
standard orientation: an embedding onto the link carries this orientation to that of the link and
does not carry the reversed one. -/
theorem isBrieskornManifold_one_sphere :
    IsBrieskornManifold (fun _ => 1) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) ∧
      ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℂ (Fin 3),
        IsLinkOrientationAlong (fun _ => 1) F (Manifold.sphereOrientation 3) ∧
          ¬ IsLinkOrientationAlong (fun _ => 1) F (-Manifold.sphereOrientation 3) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  obtain ⟨J, hre, him, hrange⟩ := exists_planeMap
  set ι : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := Subtype.val with hι
  set F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℂ (Fin 3) := J ∘ ι with hFdef
  have hnorm : ∀ x, ‖J x‖ = ‖x‖ := fun x => by
    have h := hre x x
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((inner_self_eq_norm_sq (𝕜 := ℂ) (J x)).symm.trans h)
  have hJinj : Function.Injective J := fun x y h => by
    have h0 := hnorm (x - y)
    rw [map_sub, h, sub_self, norm_zero] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
  have hιs : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ι := contMDiff_coe_sphere
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F := J.contMDiff.comp hιs
  have hderiv : ∀ x v, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x v =
      J (mvfderiv (𝓡 3) ι x v) := fun x v => by
    have h1 := mfderiv_comp x
      (J.hasFDerivAt.differentiableAt (x := ι x)).mdifferentiableAt
      ((hιs x).mdifferentiableAt (by simp))
    rw [hFdef, h1, mfderiv_eq_fderiv, J.fderiv]
    rfl
  have hFinj : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x) :=
    fun x v w h => injective_mvfderiv_subtypeVal_sphere x (hJinj (by rwa [hderiv, hderiv] at h))
  have hout : ∀ x, brieskornOutward (fun _ => 1) (F x) = F x := fun x => by
    ext i
    simp [brieskornOutward]
  have hform : ∀ u : Fin 4 → EuclideanSpace ℝ (Fin 4),
      kahlerSquare (fun i => J (u i)) =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det u := fun u => by
    rw [Basis.det_apply, Matrix.det_succ_row_zero]
    simp [kahlerSquare, him, Matrix.det_fin_three, Fin.sum_univ_succ, Basis.toMatrix_apply,
      Fin.succAbove, Matrix.submatrix_apply]
    ring
  have hkey : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
      kahlerSquare (Fin.cons (brieskornOutward (fun _ => 1) (F x)) fun i : Fin 3 =>
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x
            (b (finCongr finrank_euclideanSpace_fin.symm i))) =
        Manifold.sphereForm 3 x b := fun x b => by
    have e : (Fin.cons (brieskornOutward (fun _ => 1) (F x)) fun i : Fin 3 =>
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x
          (b (finCongr finrank_euclideanSpace_fin.symm i))) =
        fun i => J ((Fin.cons (ι x) fun j : Fin 3 =>
          mvfderiv (𝓡 3) ι x (b (finCongr finrank_euclideanSpace_fin.symm j)) :
            Fin 4 → EuclideanSpace ℝ (Fin 4)) i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact hout x
      · simp [hderiv]
    rw [e, hform]
    rfl
  have hpos : IsLinkOrientationAlong (fun _ => 1) F (Manifold.sphereOrientation 3) := by
    intro x b hb
    rw [hkey]
    have h1 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b b.det (Manifold.sphereForm 3 x)
      b.det_ne_zero (Manifold.sphereForm_ne_zero 3 x)).1 hb
    rwa [b.det_self, one_mul] at h1
  refine ⟨⟨fun _ => le_rfl, F, ?_, ?_, hpos⟩, F, hpos, fun hneg => ?_⟩
  · exact Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hFs
      (hJinj.comp Subtype.val_injective) hFinj
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(hnorm _).trans (norm_eq_of_mem_sphere x), ?_⟩
      have hm : J (ι x) ∈ Set.range J := ⟨_, rfl⟩
      rw [hrange] at hm
      simpa [hFdef] using hm
    · rintro ⟨h1, h2⟩
      have hm : z ∈ Set.range J := by rw [hrange]; simpa using h2
      obtain ⟨y, rfl⟩ := hm
      exact ⟨⟨y, by simpa [hnorm] using h1⟩, rfl⟩
  · let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by simp⟩⟩
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x₀) :=
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))
    let b := b₀.adjustToOrientation ((-Manifold.sphereOrientation 3).toFun x₀)
    have hb : b.orientation = (-Manifold.sphereOrientation 3).toFun x₀ :=
      b₀.orientation_adjustToOrientation _
    have h1 := hneg x₀ b hb
    rw [hkey] at h1
    have hb' : rayOfNeZero ℝ b.det b.det_ne_zero =
        rayOfNeZero ℝ (-Manifold.sphereForm 3 x₀)
          (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x₀)) := by
      rw [← neg_rayOfNeZero]
      exact hb
    have h2 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b b.det (-Manifold.sphereForm 3 x₀)
      b.det_ne_zero (neg_ne_zero.2 (Manifold.sphereForm_ne_zero 3 x₀))).1 hb'
    rw [b.det_self, one_mul, AlternatingMap.neg_apply] at h2
    linarith

open scoped Quaternion in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Example and non-example. For the exponents `2, 2, 4` the link is the lens space `L(4, 1)` with
the orientation opposite to the one of the 3-sphere; with that one it is no Brieskorn manifold,
as the lens space has no homeomorphism that reverses orientation. -/
theorem isBrieskornManifold_lens :
    IsBrieskornManifold ![2, 2, 4] (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
      ¬ IsBrieskornManifold ![2, 2, 4] (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  obtain ⟨F, hF, hr, ho⟩ := exists_lensLinkEmbedding
  have h : IsBrieskornManifold ![2, 2, 4] (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) :=
    ⟨fun i => by fin_cases i <;> simp, F, hF, hr, ho⟩
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨e, he⟩ := exists_homeomorph_reverses_of_linkOrientations h' h
  obtain ⟨hd, hp⟩ := he (SphereQuotient.mk _ 1)
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e _ hd hp

/-- Example. The Poincaré sphere: for the exponents `2, 3, 5` the link is the orbit space of the
binary icosahedral group, with the orientation opposite to the one of the 3-sphere of unit
quaternions. -/
theorem isBrieskornManifold_binaryIcosahedral :
    IsBrieskornManifold ![2, 3, 5] (SphereQuotient Quaternion.binaryIcosahedral)
      (-SphereQuotient.orientation Quaternion.binaryIcosahedral) := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (60 * Checks.Klein.root5) two_pos
  obtain ⟨F, hF, hr, ho⟩ := (Checks.Klein.isModel hk).exists_embedding
  exact ⟨fun i => by fin_cases i <;> simp, F, hF, hr, ho⟩

end Manifold3.BrieskornSanity
