import Canon.Lemmas.VonNeumann.MinimalProjection
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.SpatialTensor.Slice
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit
import Mathlib.Algebra.Order.Chebyshev

/-!
# Tensor products with a representation of finite-dimensional commutant

Let `F` be a von Neumann algebra on `H ⊗ K` that contains `R ⊗ 1` and has its elements in products
`R ⊗̄ N`. If some nonzero normal representation of `F` has a finite-dimensional commutant, then `R`
has a minimal projection, so that it is of type I when it is a factor.

The commutant takes a vector into a finite-dimensional space, and the projection onto this space
is the image of some `x` in `F`. A slice of `x* x` is a nonzero positive element of `R`, so it is at
least `c > 0` on some nonzero projection of `R`. On the smaller projections `g` the norm of `x g` is
bounded below, and it is bounded above by the sum of the values of `g` at an orthonormal basis of
the finite-dimensional space. So there is no infinite orthogonal family of them.

## Main results

* `VonNeumannAlgebra.exists_minimalProjection_of_finiteDimensional_commutant`: the minimal
  projection.
* `VonNeumannAlgebra.IsFactor.isTypeI_of_finiteDimensional_commutant`: a factor is of type I.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K L P V : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {R : VonNeumannAlgebra H}

omit [CompleteSpace V] in
/-- The square of the norm of an operator on a finite-dimensional subspace is at most a multiple of
the sum of the squares of its values at an orthonormal basis. -/
theorem norm_mul_starProjection_sq_le (W : Submodule ℂ V) [FiniteDimensional ℂ W] (T : V →L[ℂ] V) :
    ‖T * W.starProjection‖ ^ 2 ≤ Module.finrank ℂ W *
      ∑ i, ‖T (stdOrthonormalBasis ℂ W i : V)‖ ^ 2 := by
  have h : ‖T * W.starProjection‖ ≤ ∑ i, ‖T (stdOrthonormalBasis ℂ W i : V)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun v => ?_
    rw [mul_apply_eq_comp, (stdOrthonormalBasis ℂ W).starProjection_eq_sum_rankOne,
      sum_apply, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [InnerProductSpace.rankOne_apply, map_smul, norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
    rw [← Submodule.coe_norm, (stdOrthonormalBasis ℂ W).norm_eq_one, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]

/-- A nonzero operator `x` with `x* x` in `R ⊗̄ N` is bounded below, beside a vector of the second
factor, on the range of some nonzero projection of `R`. -/
theorem exists_isStarProjection_le_norm_tensorVector {N : VonNeumannAlgebra K}
    {x : HilbertTensor H K →L[ℂ] HilbertTensor H K} (hx : x ≠ 0)
    (hN : star x * x ∈ spatialTensor R N) :
    ∃ (k : K) (c : ℝ), 0 < c ∧ ∃ e ∈ R, IsStarProjection e ∧ e ≠ 0 ∧
      ∀ u, e u = u → c * ‖u‖ ^ 2 ≤ ‖x (tensorVector u k)‖ ^ 2 := by
  obtain ⟨a, k, hak⟩ : ∃ a k, x (tensorVector a k) ≠ 0 := by
    by_contra! h
    exact hx (HilbertTensor.ext fun a k => by rw [h, zero_apply])
  set s : H →L[ℂ] H := leftSlice k k (star x * x)
  have hin : ∀ b, ⟪b, s b⟫_ℂ = ((‖x (tensorVector b k)‖ ^ 2 : ℝ) : ℂ) := fun b => by
    rw [inner_leftSlice, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hspos : s.IsPositive := (ContinuousLinearMap.isPositive_iff_complex s).2 fun b => by
    rw [← inner_conj_symm, hin, Complex.conj_ofReal]
    exact ⟨rfl, sq_nonneg _⟩
  have hmono : ∀ {A B : H →L[ℂ] H}, A ≤ B → ∀ b, (⟪b, A b⟫_ℂ).re ≤ (⟪b, B b⟫_ℂ).re :=
    fun h b => by
    have := ((ContinuousLinearMap.le_def _ _).1 h).re_inner_nonneg_right b
    rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at this
    exact this
  have hsmul : ∀ (c : ℝ) (b b' : H), b' = b → (⟪b, c • b'⟫_ℂ).re = c * ‖b‖ ^ 2 :=
    fun c b b' h => by
    rw [h, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul,
      ← RCLike.ofReal_pow]
    rfl
  have ha : 0 < ‖a‖ ^ 2 := by
    have : a ≠ 0 := fun h => hak (by
      rw [norm_eq_zero.1 ((norm_tensorVector a k).trans (by rw [h, norm_zero, zero_mul])), map_zero])
    positivity
  have hxa : 0 < ‖x (tensorVector a k)‖ ^ 2 := by positivity
  set c : ℝ := ‖x (tensorVector a k)‖ ^ 2 / 2 / ‖a‖ ^ 2 with hc
  refine ⟨k, c, by positivity, ?_⟩
  rcases exists_isStarProjection_mul_mul_le R (neg_mem (leftSlice_mem k k hN))
    hspos.isSelfAdjoint.neg (-c) with h | ⟨e, he, hep, he0, hes⟩
  · rw [map_neg, neg_le_neg_iff, Algebra.algebraMap_eq_smul_one] at h
    have h1 := hmono h a
    rw [hin, Complex.ofReal_re, smul_apply, hsmul _ _ _ (one_apply_eq_self a), hc,
      div_mul_cancel₀ _ ha.ne'] at h1
    linarith
  · rw [mul_neg, neg_mul, neg_smul, neg_le_neg_iff] at hes
    refine ⟨e, he, hep, he0, fun u hu => ?_⟩
    have h := hmono hes u
    have he' : ∀ b, ⟪u, e b⟫_ℂ = ⟪u, b⟫_ℂ := fun b => by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hep.isSelfAdjoint.star_eq, hu]
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, hu, he', hin, Complex.ofReal_re, smul_apply,
      hsmul _ _ _ hu] at h

omit [CompleteSpace K] in
/-- An operator that is bounded below, beside a vector of the second factor, on the range of a
projection keeps the bound on its multiples by smaller projections. -/
theorem le_norm_mul_leftAmp_sq {x : HilbertTensor H K →L[ℂ] HilbertTensor H K} {k : K} {c : ℝ}
    {e g : H →L[ℂ] H} (hx : ∀ u, e u = u → c * ‖u‖ ^ 2 ≤ ‖x (tensorVector u k)‖ ^ 2)
    (hg : IsStarProjection g) (heg : e * g = g) (hg0 : g ≠ 0) :
    c ≤ ‖x * leftAmp g‖ ^ 2 * ‖k‖ ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra! h
    exact hg0 (ContinuousLinearMap.ext h)
  have h1 := hx (g v) (congrArg (· v) heg)
  set y : HilbertTensor H K →L[ℂ] HilbertTensor H K := x * leftAmp g with hy
  have h2 : x (tensorVector (g v) k) = y (tensorVector (g v) k) := by
    rw [hy, mul_apply_eq_comp, leftAmp_tensorVector, ← mul_apply_eq_comp g g,
      hg.isIdempotentElem.eq]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (y.le_opNorm (tensorVector (g v) k)) 2
  rw [norm_tensorVector, mul_pow, mul_pow, mul_comm (‖g v‖ ^ 2), ← mul_assoc] at h3
  have h4 : 0 < ‖g v‖ ^ 2 := by positivity
  rw [h2] at h1
  exact le_of_mul_le_mul_right (h1.trans h3) h4

/-- Pythagoras for the images of two operators with orthogonal ranges. -/
theorem norm_map_add_apply_sq {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (V →L[ℂ] V)) {g h : A} (hgh : star g * h = 0) (w : V) :
    ‖f (g + h) w‖ ^ 2 = ‖f g w‖ ^ 2 + ‖f h w‖ ^ 2 := by
  have h0 : ⟪f g w, f h w⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← mul_apply_eq_comp, ← map_mul, hgh, map_zero, zero_apply, inner_zero_right]
  rw [map_add, add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0

section FiniteDimensional

variable [Nontrivial V]

/-- A normal representation with finite-dimensional commutant takes some operator to the projection
onto a nonzero finite-dimensional subspace, and it keeps the norms of the multiples of this
operator. -/
theorem exists_norm_mul_eq_norm_starProjection_mul {F : VonNeumannAlgebra H}
    (f : F.toStarSubalgebra →⋆ₐ[ℂ] (V →L[ℂ] V)) (hf : IsNormalMap fun x => f x)
    [FiniteDimensional ℂ (IsNormalMap.range f hf).commutant.toStarSubalgebra] :
    ∃ (W : Submodule ℂ V) (_ : FiniteDimensional ℂ W) (x : F.toStarSubalgebra),
      (x : H →L[ℂ] H) ≠ 0 ∧
        ∀ y : F.toStarSubalgebra, ‖(x * y : H →L[ℂ] H)‖ = ‖W.starProjection * f y‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let T : (IsNormalMap.range f hf).commutant.toStarSubalgebra →ₗ[ℂ] V :=
    { toFun := fun c => (c : V →L[ℂ] V) v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨x₀, hx₀⟩ : ∃ x, f x = T.range.starProjection := by
    have h := closureProj_mem T.range (IsNormalMap.range f hf) (by
      rintro y hy _ ⟨c, rfl⟩
      exact ⟨⟨y, hy⟩ * c, rfl⟩)
    have hcl := (Submodule.closed_of_finiteDimensional T.range).submodule_topologicalClosure_eq
    simp only [hcl] at h
    exact IsNormalMap.mem_range.1 h
  obtain ⟨z, hzp, hz, hfz, -, hnorm⟩ := IsNormalMap.exists_central_projection_ker f hf
  have hx : ∀ y, f (x₀ * z * y) = T.range.starProjection * f y := fun y => by
    rw [map_mul, map_mul, hfz, mul_one, hx₀]
  refine ⟨T.range, inferInstance, x₀ * z, fun h => hv ?_, fun y => ?_⟩
  · have h1 : T.range.starProjection = 0 := by
      rw [← mul_one T.range.starProjection, ← map_one f, ← hx, mul_one,
        show x₀ * z = 0 from Subtype.ext h, map_zero]
    have h2 : T.range.starProjection v = v :=
      Submodule.starProjection_eq_self_iff.2 ⟨1, rfl⟩
    rw [← h2, h1, zero_apply]
  · have h : x₀ * z * y * z = x₀ * z * y := by
      rw [mul_assoc, (hz y).eq, ← mul_assoc, mul_assoc x₀, hzp.isIdempotentElem.eq]
    rw [← hx, hnorm, h]
    rfl

/-- **A von Neumann algebra that contains `R ⊗ 1`, has its elements in products `R ⊗̄ N` and has a
nonzero normal representation with finite-dimensional commutant gives `R` a minimal projection.** -/
theorem exists_minimalProjection_of_finiteDimensional_commutant
    {F : VonNeumannAlgebra (HilbertTensor H K)} (hR : ∀ r ∈ R, leftAmp r ∈ F)
    (hF : ∀ x ∈ F, ∃ N : VonNeumannAlgebra K, x ∈ spatialTensor R N)
    (f : F.toStarSubalgebra →⋆ₐ[ℂ] (V →L[ℂ] V)) (hf : IsNormalMap fun x => f x)
    [FiniteDimensional ℂ (IsNormalMap.range f hf).commutant.toStarSubalgebra] :
    ∃ e ∈ R, IsStarProjection e ∧ e ≠ 0 ∧
      ∀ g ∈ R, IsStarProjection g → e * g = g → g = 0 ∨ g = e := by
  classical
  obtain ⟨W, _, x, hx0, hx⟩ := exists_norm_mul_eq_norm_starProjection_mul f hf
  obtain ⟨N, hN⟩ := hF _ (star x * x).2
  obtain ⟨k, c, hc, e, he, hep, he0, hek⟩ := exists_isStarProjection_le_norm_tensorVector hx0 hN
  let ι : R.toStarSubalgebra →⋆ₐ[ℂ] F.toStarSubalgebra :=
    (leftAmpHom R K).codRestrict _ fun r => hR r r.2
  let w := stdOrthonormalBasis ℂ W
  let τ (g : H →L[ℂ] H) : ℝ := if hg : g ∈ R then
    Module.finrank ℂ W * ∑ i, ‖f (ι ⟨g, hg⟩) (w i)‖ ^ 2 * ‖k‖ ^ 2 else 0
  have hadd : ∀ g ∈ R, ∀ h ∈ R, IsStarProjection g → IsStarProjection h → g * h = 0 →
      τ (g + h) = τ g + τ h := fun g hg h hh hgp _ hgh => by
    have h0 : star (⟨g, hg⟩ : R.toStarSubalgebra) * ⟨h, hh⟩ = 0 :=
      Subtype.ext ((congrArg (· * h) hgp.isSelfAdjoint.star_eq).trans hgh)
    have h1 := norm_map_add_apply_sq (f.comp ι) h0
    simp only [τ, dif_pos hg, dif_pos hh, dif_pos (add_mem hg hh), ← mul_add,
      ← Finset.sum_add_distrib, ← add_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (· * _) (h1 (w i)))
  have hbound : ∀ g ∈ R, IsStarProjection g → e * g = g → g ≠ 0 → c ≤ τ g :=
      fun g hg hgp heg hg0 => by
    have h1 : star (ι ⟨g, hg⟩) = ι ⟨g, hg⟩ := by
      rw [← map_star]
      exact congrArg ι (Subtype.ext hgp.isSelfAdjoint.star_eq)
    have h2 : ‖(x : HilbertTensor H K →L[ℂ] _) * leftAmp g‖ =
        ‖f (ι ⟨g, hg⟩) * W.starProjection‖ := by
      rw [← norm_star (f _ * _), star_mul, ← map_star, h1,
        (isStarProjection_starProjection (U := W)).isSelfAdjoint.star_eq, ← hx]
      rfl
    have h3 := le_norm_mul_leftAmp_sq hek hgp heg hg0
    rw [h2] at h3
    refine (h3.trans (mul_le_mul_of_nonneg_right (norm_mul_starProjection_sq_le W _)
      (sq_nonneg _))).trans_eq ?_
    simp only [τ, dif_pos hg]
    rw [mul_assoc, Finset.sum_mul]
  obtain ⟨S, hS, -, hSe⟩ := exists_finset_minimal_projections R τ hc hadd he hep hbound
  obtain ⟨p, hp⟩ : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hSe
    exact he0 hSe.symm
  exact ⟨p, hS p hp⟩

/-- **A factor that is one side of an algebra on a tensor product is of type I when the algebra has
a nonzero normal representation with finite-dimensional commutant.** -/
theorem IsFactor.isTypeI_of_finiteDimensional_commutant {M : VonNeumannAlgebra L}
    {N : VonNeumannAlgebra P} (hN : N.IsFactor) (ι : N.toStarSubalgebra → M.toStarSubalgebra)
    (ρ : N.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)) (hρ : IsNormalMap fun x => ρ x)
    (hρi : Function.Injective ρ)
    (σ : M.toStarSubalgebra →⋆ₐ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K))
    (hσ : IsNormalMap fun x => σ x) (hσi : Function.Injective σ)
    (hι : ∀ y, σ (ι y) = leftAmp (ρ y))
    (hM : ∀ x, ∃ Q : VonNeumannAlgebra K, σ x ∈ spatialTensor (IsNormalMap.range ρ hρ) Q)
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (V →L[ℂ] V)) (hf : IsNormalMap fun x => f x)
    [FiniteDimensional ℂ (IsNormalMap.range f hf).commutant.toStarSubalgebra] : N.IsTypeI := by
  obtain ⟨τ, hτ, -⟩ := (IsNormalMap.toRange σ hσ).exists_inverse
    ⟨fun x y h => hσi (congrArg Subtype.val h), IsNormalMap.toRange_surjective σ hσ⟩
  have hτσ : ∀ x, τ (IsNormalMap.toRange σ hσ x) = x := fun x => congrArg (fun g => g x) hτ
  have hf' : IsNormalMap fun x => f.comp τ.toStarAlgHom x := hf.comp τ
  have hrange : IsNormalMap.range f hf = IsNormalMap.range (f.comp τ.toStarAlgHom) hf' :=
    SetLike.ext fun x => IsNormalMap.mem_range.trans <| Iff.trans
      ⟨fun ⟨y, hy⟩ => ⟨IsNormalMap.toRange σ hσ y, (congrArg f (hτσ y)).trans hy⟩,
        fun ⟨y, hy⟩ => ⟨τ y, hy⟩⟩ IsNormalMap.mem_range.symm
  have : FiniteDimensional ℂ
      (IsNormalMap.range (f.comp τ.toStarAlgHom) hf').commutant.toStarSubalgebra := by
    rw [← hrange]
    infer_instance
  obtain ⟨e, he, hep, he0, hmin⟩ := exists_minimalProjection_of_finiteDimensional_commutant
    (R := IsNormalMap.range ρ hρ) (F := IsNormalMap.range σ hσ) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨ι y, hι y⟩) (by
      rintro _ ⟨x, rfl⟩
      exact hM x) (f.comp τ.toStarAlgHom) hf'
  obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 he
  have hyp : IsStarProjection (y : P →L[ℂ] P) := by
    have h1 : y * y = y := hρi (by rw [map_mul, hep.isIdempotentElem.eq])
    have h2 : star y = y := hρi (by rw [map_star, hep.isSelfAdjoint.star_eq])
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hy0 : (y : P →L[ℂ] P) ≠ 0 := fun h => he0 (by
    rw [show y = 0 from Subtype.ext h, map_zero])
  have hymin : ∀ g : N.toStarSubalgebra, IsStarProjection (g : P →L[ℂ] P) →
      (y : P →L[ℂ] P) * (g : P →L[ℂ] P) = g →
        (g : P →L[ℂ] P) = 0 ∨ (g : P →L[ℂ] P) = y := fun g hgp hyg => by
    have h1 : g * g = g := Subtype.ext hgp.isIdempotentElem.eq
    have h2 : star g = g := Subtype.ext hgp.isSelfAdjoint.star_eq
    have h3 : y * g = g := Subtype.ext hyg
    have h1' : ρ g * ρ g = ρ g := by rw [← map_mul, h1]
    have h2' : star (ρ g) = ρ g := by rw [← map_star, h2]
    have h3' : ρ y * ρ g = ρ g := by rw [← map_mul, h3]
    rcases hmin (ρ g) (IsNormalMap.mem_range.2 ⟨g, rfl⟩) ⟨h1', h2'⟩ h3' with h | h
    · have h0 : g = 0 := hρi (h.trans (map_zero ρ).symm)
      exact Or.inl (congrArg Subtype.val h0)
    · have h0 : g = y := hρi h
      exact Or.inr (congrArg Subtype.val h0)
  exact (isFactor_iff_isFactorB.1 hN).isTypeI_of_minimalProjection hyp y.2 hy0
    fun g hg => hymin ⟨g, hg⟩

end FiniteDimensional

end VonNeumannAlgebra
