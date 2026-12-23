/-
The operator space of the torus at a primitive twelfth root of unity is the algebra of two by two
matrices, on which the Dehn twist and the quarter turn act by conjugation.
-/
import Canon.Lemmas.QuantumRep.TorusDimension
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The matrix model of the torus at a primitive twelfth root of unity

Let `A` be a complex number with `A² + A⁻² = 1`, a primitive twelfth root of unity: the parameter
of the theory of level `r = 3`, whose vector space `V` of the torus has the basis `e₀`, `e₁` of
the two colours `0` and `1`.  This file identifies the operator space of the torus without marked
points with the algebra of all endomorphisms of `V`, and the quantum representation with the
conjugation by the projective action of the modular group on `V`.

There is a linear isomorphism `Θ` from the operator space onto the `2 × 2` complex matrices
which sends the class of the empty link to the identity matrix and the class of a stack of two
framed links to the product of their matrices.  The curve of slope `(1, 0)` goes to the diagonal
matrix with the entries `-1` and `1`, the eigenvalues `-A ^ (2 (i + 1)) - A ^ (-2 (i + 1))` of
the curve bounding a disc of the solid torus, and the curve of slope `(0, 1)` to the matrix which
exchanges `e₀` and `e₁`.  The Dehn twist `(z, w) ↦ (z * w, w)` acts by the conjugation by the
diagonal matrix of the twist coefficients `μ₀ = 1` and `μ₁ = -A³`, and the quarter turn
`(z, w) ↦ (w⁻¹, z)` by the conjugation by the matrix with rows `(1, -1)` and `(-1, -1)`, the
`S`-matrix with entries `(-1) ^ (i + j) [(i + 1) (j + 1)]` in quantum integers.

## Main definitions

* `QuantumRep.OperatorSpace.toRadicalQuotient`: the operator space of a surface without boundary
  and without marked points is, as a vector space, the quotient of the skein algebra by its
  radical.
* `QuantumRep.radicalQuotientAlgHom`: the action of a diffeomorphism of a marked surface on the
  quotient of the skein algebra of the punctured surface by its radical.

## Main results

* `QuantumRep.exists_algEquiv_matrix_of_anticommute`: a non-zero complex algebra spanned by `1`,
  `c`, `a` and `c * a`, for two anticommuting involutions `c` and `a`, is the algebra of `2 × 2`
  matrices.
* `QuantumRep.OperatorSpace.toRadicalQuotient_rep`: the quantum representation of a mapping
  class is the action of any of its representatives on the quotient algebra.
* `QuantumRep.rep_mk_stack`: hence it sends the class of a stack of two framed links to the class
  of the stack of their images.
* `QuantumRep.span_radicalQuotientMk_torus`: at a primitive twelfth root of unity the quotient
  algebra of the torus is spanned by `1`, `c`, `a` and `c * a`, for the classes `c` and `a` of
  the curves of slopes `(1, 0)` and `(0, 1)`.
* `QuantumRep.isPrimitiveRoot_twelve_iff_sq_add_sq`: the condition `A² + A⁻² = 1` says that `A` is
  a primitive twelfth root of unity.
* `QuantumRep.OperatorSpace.exists_linearEquiv_matrix_torus`: the matrix model.
-/

open Set Function
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep

/-! ### Two anticommuting involutions -/

section Algebra

variable {K : Type*} [Ring K] [Algebra ℂ K] {c a : K}

/-- **Two anticommuting involutions generate the `2 × 2` matrices.**  Let `K` be a non-zero
complex algebra and `c`, `a` two elements with `c * c = 1`, `a * a = 1` and `a * c = -(c * a)`,
such that `1`, `c`, `a` and `c * a` span `K`.  Then there is an isomorphism of algebras from `K`
onto the `2 × 2` complex matrices which sends `c` to the diagonal matrix with the entries `-1`
and `1`, and `a` to the matrix which exchanges the two basis vectors.  The inverse map is
written down, and it is injective because the algebra of matrices is simple. -/
theorem exists_algEquiv_matrix_of_anticommute [Nontrivial K] (hc : c * c = 1) (ha : a * a = 1)
    (hac : a * c = -(c * a)) (hspan : Submodule.span ℂ {1, c, a, c * a} = ⊤) :
    ∃ Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, Θ c = !![-1, 0; 0, 1] ∧ Θ a = !![0, 1; 1, 0] := by
  -- the multiplication table of `1`, `c`, `a`, `c * a`
  have t1 : c * (c * a) = a := by rw [← mul_assoc, hc, one_mul]
  have t2 : a * (c * a) = -c := by rw [← mul_assoc, hac, neg_mul, mul_assoc, ha, mul_one]
  have t3 : c * a * c = -a := by rw [mul_assoc, hac, mul_neg, t1]
  have t4 : c * a * a = c := by rw [mul_assoc, ha, mul_one]
  have t5 : c * a * (c * a) = -1 := by rw [mul_assoc, t2, mul_neg, hc]
  -- the linear map from the matrices
  let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] K :=
    { toFun := fun M => (2⁻¹ * (M 0 0 + M 1 1)) • (1 : K) + (2⁻¹ * (M 1 1 - M 0 0)) • c +
        (2⁻¹ * (M 0 1 + M 1 0)) • a + (2⁻¹ * (M 1 0 - M 0 1)) • (c * a)
      map_add' := fun M N => by
        simp only [Matrix.add_apply]
        module
      map_smul' := fun r M => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        module }
  have hψ : ∀ M, ψ M = (2⁻¹ * (M 0 0 + M 1 1)) • (1 : K) + (2⁻¹ * (M 1 1 - M 0 0)) • c +
      (2⁻¹ * (M 0 1 + M 1 0)) • a + (2⁻¹ * (M 1 0 - M 0 1)) • (c * a) := fun M => rfl
  have hone : ψ 1 = 1 := by
    rw [hψ]
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, not_false_eq_true, Fin.isValue,
      one_ne_zero, zero_ne_one]
    module
  have hmul : ∀ M N, ψ (M * N) = ψ M * ψ N := by
    intro M N
    simp only [hψ, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, smul_mul_smul_comm,
      mul_one, one_mul, hc, ha, hac, t1, t2, t3, t4, t5]
    module
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] K := AlgHom.ofLinearMap ψ hone hmul
  have hΨ : ∀ M, Ψ M = ψ M := fun M => rfl
  have hinj : Injective Ψ := (Ψ : Matrix (Fin 2) (Fin 2) ℂ →+* K).injective
  have hΨc : Ψ !![-1, 0; 0, 1] = c := by
    rw [hΨ, hψ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    module
  have hΨa : Ψ !![0, 1; 1, 0] = a := by
    rw [hΨ, hψ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    module
  have hsurj : Surjective Ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℂ {1, c, a, c * a} := by
      rw [hspan]
      exact Submodule.mem_top
    have hle : Submodule.span ℂ {1, c, a, c * a} ≤ Subalgebra.toSubmodule Ψ.range := by
      rw [Submodule.span_le]
      rintro y (rfl | rfl | rfl | rfl)
      · exact Ψ.range.one_mem
      · exact ⟨_, hΨc⟩
      · exact ⟨_, hΨa⟩
      · exact Ψ.range.mul_mem ⟨_, hΨc⟩ ⟨_, hΨa⟩
    exact hle hx
  refine ⟨(AlgEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm, ?_, ?_⟩
  · rw [AlgEquiv.symm_apply_eq]
    exact hΨc.symm
  · rw [AlgEquiv.symm_apply_eq]
    exact hΨa.symm

/-- Let the complex algebra `K` be spanned by `1`, `c`, `a` and `c * a`, let `Θ` be a
homomorphism of algebras from `K` to an algebra `B` and `Φ` an endomorphism of the algebra `K`,
and let `G` be an invertible element of `B` with inverse `G'`.  If `Θ (Φ c)` and `Θ (Φ a)` are
the conjugates by `G` of `Θ c` and `Θ a`, then `Θ (Φ y)` is the conjugate by `G` of `Θ y` for
every `y`. -/
theorem apply_apply_eq_conj_of_span (hspan : Submodule.span ℂ {1, c, a, c * a} = ⊤)
    {B : Type*} [Ring B] [Algebra ℂ B] (Θ : K →ₐ[ℂ] B) (Φ : K →ₐ[ℂ] K) {G G' : B}
    (hG : G * G' = 1) (hG' : G' * G = 1) (hc : Θ (Φ c) = G * Θ c * G')
    (ha : Θ (Φ a) = G * Θ a * G') (y : K) : Θ (Φ y) = G * Θ y * G' := by
  have hy : y ∈ Submodule.span ℂ {1, c, a, c * a} := by
    rw [hspan]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · rw [map_one, map_one, mul_one, hG]
    · exact hc
    · exact ha
    · rw [map_mul, map_mul, hc, ha, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc G' G, hG', one_mul]
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add, add_mul]
  | smul r x _ hx => rw [map_smul, map_smul, hx, map_smul, mul_smul_comm, smul_mul_assoc]

/-- Let `π` be a surjective homomorphism of complex algebras from `K'` onto `K` which vanishes
on a submodule `J` of `K'`, and let `u₀`, `u₁`, `u₂`, `u₃` be elements of `K'` which together with
`J` span `K'`.  Then a submodule of `K` which contains the images of the four elements is
everything. -/
theorem eq_top_of_sup_span_eq_top {K' : Type*} [Ring K'] [Algebra ℂ K'] (π : K' →ₐ[ℂ] K)
    (hπ : Surjective π) {J : Submodule ℂ K'} (hJ : ∀ y ∈ J, π y = 0) {u₀ u₁ u₂ u₃ : K'}
    (h : J ⊔ Submodule.span ℂ (range ![u₀, u₁, u₂, u₃]) = ⊤) {T : Submodule ℂ K}
    (h₀ : π u₀ ∈ T) (h₁ : π u₁ ∈ T) (h₂ : π u₂ ∈ T) (h₃ : π u₃ ∈ T) : T = ⊤ := by
  have hle : J ⊔ Submodule.span ℂ (range ![u₀, u₁, u₂, u₃]) ≤ T.comap π.toLinearMap := by
    refine sup_le (fun y hy => ?_) (Submodule.span_le.2 ?_)
    · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, hJ y hy]
      exact T.zero_mem
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
  rw [h] at hle
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, rfl⟩ := hπ y
  exact hle Submodule.mem_top

end Algebra

end QuantumRep

/-! ### Families of involutions indexed by slopes -/

namespace Skein.TorusProductToSum.IsInvolutiveFamily

variable {K : Type*} [Ring K] [Algebra ℂ K] {α β : ℂ} {x : ℤ × ℤ → K}

/-- **The matrix model of a family of involutions indexed by slopes.**  Let `K` be a non-zero
complex algebra and `x` a family of involutions indexed by slopes, for scalars `α`, `β` with
`α β = 1` and `α² + β² = 1`, such that `1`, `c`, `a` and `c * a` span `K`, where `c` and `a` are
the members of the pairs `(1, 0)` and `(0, 1)`.  Then there is an isomorphism of algebras `Θ`
from `K` onto the `2 × 2` complex matrices which sends `c` to the diagonal matrix with the
entries `-1` and `1` and `a` to the matrix exchanging the two basis vectors, such that

* an endomorphism of the algebra `K` which fixes `c` and sends `a` to the member of `(1, 1)`
  becomes the conjugation by the diagonal matrix with the entries `1` and `-α³`;
* an endomorphism of the algebra `K` which exchanges `c` and `a` becomes the conjugation by the
  matrix with rows `(1, -1)` and `(-1, -1)`. -/
theorem exists_algEquiv_matrix [Nontrivial K] (hαβ : α * β = 1)
    (hα : α ^ 2 + β ^ 2 = 1) (hx : IsInvolutiveFamily α β x)
    (hspan : Submodule.span ℂ {1, x (1, 0), x (0, 1), x (1, 0) * x (0, 1)} = ⊤) :
    ∃ Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Θ (x (1, 0)) = !![-1, 0; 0, 1] ∧ Θ (x (0, 1)) = !![0, 1; 1, 0] ∧
      (∀ Φ : K →ₐ[ℂ] K, Φ (x (1, 0)) = x (1, 0) → Φ (x (0, 1)) = x (1, 1) →
        ∀ y, Θ (Φ y) = !![1, 0; 0, -α ^ 3] * Θ y * !![1, 0; 0, -α ^ 3]⁻¹) ∧
      ∀ Φ : K →ₐ[ℂ] K, Φ (x (1, 0)) = x (0, 1) → Φ (x (0, 1)) = x (1, 0) →
        ∀ y, Θ (Φ y) = !![1, -1; -1, -1] * Θ y * !![1, -1; -1, -1]⁻¹ := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hα6 : α ^ 6 = -1 := by
    linear_combination (α ^ 2 + 1) * α ^ 2 * hα - (α ^ 2 + 1) * (α * β + 1) * hαβ
  have hd : det ((1, 0) : ℤ × ℤ) (0, 1) = 1 := by simp [det]
  have hcc : x (1, 0) * x (1, 0) = 1 := hx.2.2 (1, 0) isCoprime_one_left
  have haa : x (0, 1) * x (0, 1) = 1 := hx.2.2 (0, 1) isCoprime_one_right
  have hac : x (0, 1) * x (1, 0) = -(x (1, 0) * x (0, 1)) :=
    (hx.mul_of_det_eq_one hαβ hα h3 hd).1
  have hX : x (1, 1) = (β - α) • (x (1, 0) * x (0, 1)) :=
    hx.apply_add_of_det_eq_one hαβ hα h3 hd
  obtain ⟨Θ, hΘc, hΘa⟩ := QuantumRep.exists_algEquiv_matrix_of_anticommute hcc haa hac hspan
  -- the matrices of the twist and of the quarter turn, and their inverses
  have hD : !![1, 0; 0, -α ^ 3] * !![1, 0; 0, α ^ 3] = 1 := by
    have h : -α ^ 3 * α ^ 3 = 1 := by linear_combination -hα6
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, h]
  have hW : (!![1, -1; -1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![2⁻¹, -2⁻¹; -2⁻¹, -2⁻¹] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  refine ⟨Θ, hΘc, hΘa, fun Φ hΦc hΦa y => ?_, fun Φ hΦc hΦa y => ?_⟩
  · rw [Matrix.inv_eq_right_inv hD]
    refine QuantumRep.apply_apply_eq_conj_of_span hspan (Θ : K →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) Φ
      hD (mul_eq_one_comm.1 hD) ?_ ?_ y
    · have h : -α ^ 3 * α ^ 3 = 1 := by linear_combination -hα6
      rw [AlgEquiv.coe_toAlgHom, hΦc, hΘc, Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add, h, mul_neg, neg_zero]
    · have h : α ^ 3 = α - β := by linear_combination α * hα - β * hαβ
      rw [AlgEquiv.coe_toAlgHom, hΦa, hX, map_smul, map_mul, hΘc, hΘa, Matrix.mul_fin_two,
        Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons,
        Matrix.smul_cons, Matrix.smul_cons, Matrix.smul_cons]
      simp [h]
  · rw [Matrix.inv_eq_right_inv hW]
    refine QuantumRep.apply_apply_eq_conj_of_span hspan (Θ : K →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) Φ
      hW (mul_eq_one_comm.1 hW) ?_ ?_ y
    · rw [AlgEquiv.coe_toAlgHom, hΦc, hΘc, hΘa, Matrix.mul_fin_two, Matrix.mul_fin_two]
      norm_num
    · rw [AlgEquiv.coe_toAlgHom, hΦa, hΘc, hΘa, Matrix.mul_fin_two, Matrix.mul_fin_two]
      norm_num

end Skein.TorusProductToSum.IsInvolutiveFamily

namespace QuantumRep

/-! ### The operator space of a closed surface as a quotient algebra -/

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The class of a skein in the quotient of the skein algebra of a surface by its radical is zero
exactly when the skein lies in the radical. -/
theorem radicalQuotientMk_eq_zero_iff {o : Manifold.Orientation I S} {A : ℂˣ}
    {x : Skein.SkeinAlgebra o ℂ A} :
    radicalQuotientMk o A x = 0 ↔ x ∈ radical (Skein.thickenedOrientation o) A := by
  rw [← map_zero (radicalQuotientMk o A), radicalQuotientMk_eq_iff, sub_zero]

/-- The operator space of a surface without boundary and without marked points is, as a vector
space, the quotient of the skein algebra of the surface by its radical: the relations of the
operator space are the radical alone. -/
def OperatorSpace.toRadicalQuotient [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S)
    (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    OperatorSpace o (∅ : Set S) A c d ≃ₗ[ℂ]
      (radicalIdeal (o.restrictOpens (punctured (∅ : Set S))) A).ringCon.Quotient :=
  LinearEquiv.ofBijective
    ((relations (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d).liftQ
      (radicalQuotientMk (o.restrictOpens (punctured (∅ : Set S))) A).toLinearMap
      (fun y hy => by
        rw [relations_eq_radical] at hy
        exact LinearMap.mem_ker.2 (radicalQuotientMk_eq_zero_iff.2 hy)))
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      refine Submodule.ker_liftQ_eq_bot _ _ _ fun y hy => ?_
      rw [relations_eq_radical]
      exact radicalQuotientMk_eq_zero_iff.1 (LinearMap.mem_ker.1 hy),
    by
      rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
      exact radicalQuotientMk_surjective _ A⟩

/-- The identification of the operator space of a closed surface with the quotient of the skein
algebra by its radical sends the class of a framed link to the class of the framed link. -/
theorem OperatorSpace.toRadicalQuotient_mk [IsEmpty (I.boundary S)]
    (o : Manifold.Orientation I S) (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ)
    (d : S → ℕ) (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)) :
    OperatorSpace.toRadicalQuotient o A c d (OperatorSpace.mk o ∅ A c d L) =
      radicalQuotientMk (o.restrictOpens (punctured (∅ : Set S))) A
        (Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A L) :=
  rfl

variable {o : Manifold.Orientation I S} {P : Set S}

/-- The homomorphism of the quotient of the skein algebra of the punctured surface by its
radical induced by `f × id`, for a diffeomorphism `f` of the marked surface. -/
def radicalQuotientAlgHom {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ) :
    (radicalIdeal (o.restrictOpens (punctured P)) A).ringCon.Quotient →ₐ[ℂ]
      (radicalIdeal (o.restrictOpens (punctured P)) A).ringCon.Quotient :=
  radicalQuotientMap (contMDiff_puncturedHomeo f hf.2 hf.1.1.1)
    (puncturedHomeo f hf.2).injective (preserves_puncturedHomeo o f hf.2 hf.1.1.1 hf.1.1.2.2)

/-- The induced homomorphism of the quotient algebra sends the class of a skein to the class of
its image. -/
theorem radicalQuotientAlgHom_mk {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) (A : ℂˣ)
    (y : Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) :
    radicalQuotientAlgHom hf A (radicalQuotientMk (o.restrictOpens (punctured P)) A y) =
      radicalQuotientMk (o.restrictOpens (punctured P)) A (skeinAlgHom hf A y) :=
  rfl

/-- **The quantum representation on the quotient algebra.**  On a surface without boundary and
without marked points, the quantum representation of the class of a diffeomorphism `f` is,
under the identification of the operator space with the quotient of the skein algebra by its
radical, the homomorphism of algebras induced by `f × id`. -/
theorem OperatorSpace.toRadicalQuotient_rep [IsEmpty (I.boundary S)]
    (o : Manifold.Orientation I S) (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ)
    (d : S → ℕ) (f : Surface.diffeoGroup o (∅ : Set S)) (x : OperatorSpace o (∅ : Set S) A c d) :
    OperatorSpace.toRadicalQuotient o A c d ((rep o ∅ A c d (QuotientGroup.mk f)) x) =
      radicalQuotientAlgHom f.2 A (OperatorSpace.toRadicalQuotient o A c d x) := by
  have h : (OperatorSpace.toRadicalQuotient o A c d).toLinearMap ∘ₗ
      (rep o ∅ A c d (QuotientGroup.mk f)).toLinearMap =
      (radicalQuotientAlgHom f.2 A).toLinearMap ∘ₗ
        (OperatorSpace.toRadicalQuotient o A c d).toLinearMap := by
    refine LinearMap.ext_on_range (span_range_operatorSpace_mk o ∅ A c d) fun L => ?_
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    rw [rep_mk_of_shadow (preservesColours_empty d _) f rfl hL',
      OperatorSpace.toRadicalQuotient_mk, OperatorSpace.toRadicalQuotient_mk,
      radicalQuotientAlgHom_mk, skeinAlgHom_apply, skeinMap_mk f.2 A hL']
  exact congrArg (fun T => T x) h

/-- **The quantum representation respects the composition of operators.**  On a surface without
boundary and without marked points, the quantum representation of the class of a diffeomorphism
`f` sends the class of a stack of two framed links to the class of the stack of their images
under `f × id`. -/
theorem rep_mk_stack [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (f : Surface.diffeoGroup o (∅ : Set S))
    {L₁ L₂ L₁' L₂' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    (h₁ : shadow L₁' = Prod.map (f : S ≃ₜ S) id '' shadow L₁)
    (h₂ : shadow L₂' = Prod.map (f : S ≃ₜ S) id '' shadow L₂) :
    (rep o ∅ A c d (QuotientGroup.mk f)) (OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) =
      OperatorSpace.mk o ∅ A c d (L₁'.stack L₂') := by
  apply (OperatorSpace.toRadicalQuotient o A c d).injective
  rw [OperatorSpace.toRadicalQuotient_rep, OperatorSpace.toRadicalQuotient_mk,
    OperatorSpace.toRadicalQuotient_mk, ← Skein.SkeinAlgebra.mk_mul_mk,
    ← Skein.SkeinAlgebra.mk_mul_mk, map_mul, map_mul, map_mul, radicalQuotientAlgHom_mk,
    radicalQuotientAlgHom_mk, skeinAlgHom_apply, skeinAlgHom_apply, skeinMap_mk f.2 A h₁,
    skeinMap_mk f.2 A h₂]

end Closed

/-! ### The torus at a primitive twelfth root of unity -/

section Torus

variable (A : ℂˣ)

/-- A non-zero complex number `A` is a primitive twelfth root of unity exactly when
`A² + A⁻² = 1`. -/
theorem isPrimitiveRoot_twelve_iff_sq_add_sq :
    IsPrimitiveRoot A 12 ↔ (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hcoe : ∀ n : ℕ, A ^ n = 1 ↔ (A : ℂ) ^ n = 1 := fun n => by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  constructor
  · intro hA
    have h12 : (A : ℂ) ^ 12 = 1 := (hcoe 12).1 hA.pow_eq_one
    have h6 : (A : ℂ) ^ 6 ≠ 1 := fun h =>
      hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) ((hcoe 6).2 h)
    have h4 : (A : ℂ) ^ 4 ≠ 1 := fun h =>
      hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) ((hcoe 4).2 h)
    have h6' : (A : ℂ) ^ 6 = -1 := by
      have h : ((A : ℂ) ^ 6 - 1) * ((A : ℂ) ^ 6 + 1) = 0 := by linear_combination h12
      rcases mul_eq_zero.1 h with h | h
      · exact absurd (sub_eq_zero.1 h) h6
      · exact eq_neg_of_add_eq_zero_left h
    have h2 : (A : ℂ) ^ 2 + 1 ≠ 0 := fun h => h4 (by linear_combination ((A : ℂ) ^ 2 - 1) * h)
    have hΦ : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
      have h : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
        linear_combination h6'
      exact (mul_eq_zero.1 h).resolve_left h2
    linear_combination ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * hΦ -
      ((A : ℂ) ^ 2 - 1) * (1 + (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) * hAA
  · intro hA
    have hΦ : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
      linear_combination (A : ℂ) ^ 2 * hA - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAA
    have h6 : (A : ℂ) ^ 6 = -1 := by linear_combination ((A : ℂ) ^ 2 + 1) * hΦ
    have h12 : (A : ℂ) ^ 12 = 1 := by linear_combination ((A : ℂ) ^ 6 - 1) * h6
    have h6' : (A : ℂ) ^ 6 ≠ 1 := by
      rw [h6]
      norm_num
    have h4 : (A : ℂ) ^ 4 ≠ 1 := fun h => by
      have h2 : (A : ℂ) ^ 2 = 2 := by linear_combination h - hΦ
      have : (4 : ℂ) = 1 := by linear_combination h - ((A : ℂ) ^ 2 + 2) * h2
      norm_num at this
    rw [IsPrimitiveRoot.iff_orderOf]
    have hd : orderOf A ∣ 12 := orderOf_dvd_of_pow_eq_one ((hcoe 12).2 h12)
    have hn4 : ¬orderOf A ∣ 4 := fun h => h4 ((hcoe 4).1 (orderOf_dvd_iff_pow_eq_one.1 h))
    have hn6 : ¬orderOf A ∣ 6 := fun h => h6' ((hcoe 6).1 (orderOf_dvd_iff_pow_eq_one.1 h))
    have hle : orderOf A ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    generalize orderOf A = n at hd hn4 hn6 hle
    interval_cases n <;> omega

/-- When `A² + A⁻² = 1`, the classes of the slope curves of the torus in the quotient of the
skein algebra by its radical are a family of involutions indexed by slopes: opposite slopes have
the same class, the classes obey the product-to-sum formula, and the class of a coprime slope
squares to `1`. -/
theorem isInvolutiveFamily_puncturedSlopeClass (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    Skein.TorusProductToSum.IsInvolutiveFamily (A : ℂ) ((A⁻¹ : ℂˣ) : ℂ) fun v : ℤ × ℤ =>
      radicalQuotientMk
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
        (puncturedSlopeClass A v.1 v.2) := by
  refine ⟨fun v => ?_, fun v w hd => ?_, fun v hv => ?_⟩
  · simp only [Prod.fst_neg, Prod.snd_neg, puncturedSlopeClass_neg]
  · exact congrArg (radicalQuotientMk
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A)
      (puncturedSlopeClass_mul_of_det_eq_one A hd)
  · exact radicalQuotientMk_eq_iff.2 (puncturedSlopeClass_mul_self_sub_one_mem_radical A hA hv)

/-- When `A ^ 6 = -1`, the quotient of the skein algebra of the torus by its radical is not the
zero algebra: the class of the empty link is not zero in the operator space. -/
theorem nontrivial_radicalQuotient_torus (hA : (A : ℂ) ^ 6 = -1) :
    Nontrivial (radicalIdeal
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))
      A).ringCon.Quotient := by
  obtain ⟨K₁, hK₁⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0) (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨K₃, hK₃⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 1) (show (-1 : ℝ) < 1 by norm_num)
  have h0 : OperatorSpace.mk Surface.torusOrientation ∅ A (fun _ => 0) (fun _ => 0) ∅ ≠ 0 :=
    (linearIndependent_operatorSpace_torus (fun _ => 0) (fun _ => 0) hA hK₁ hK₂ hK₃).ne_zero 0
  refine ⟨⟨1, 0, fun h => h0 ?_⟩⟩
  apply (OperatorSpace.toRadicalQuotient Surface.torusOrientation A (fun _ => 0)
    (fun _ => 0)).injective
  exact h.trans (map_zero (OperatorSpace.toRadicalQuotient Surface.torusOrientation A
    (fun _ => 0) (fun _ => 0))).symm

/-- **Four operators span.**  When `A² + A⁻² = 1`, the quotient of the skein algebra of the torus
by its radical is spanned by `1`, `c`, `a` and `c * a`, where `c` and `a` are the classes of the
curves of slopes `(1, 0)` and `(0, 1)`: modulo the radical the skein algebra is spanned by the
unit and the classes of the slopes `(0, 1)`, `(1, 0)` and `(1, 1)`, and the class of the slope
`(1, 1)` is a multiple of `c * a`. -/
theorem span_radicalQuotientMk_torus (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    Submodule.span ℂ
      {1,
        radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (puncturedSlopeClass A 1 0),
        radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (puncturedSlopeClass A 0 1),
        radicalQuotientMk
            (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
            (puncturedSlopeClass A 1 0) *
          radicalQuotientMk
            (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
            (puncturedSlopeClass A 0 1)} = ⊤ := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hX : radicalQuotientMk
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
      (puncturedSlopeClass A 1 1) = (((A⁻¹ : ℂˣ) : ℂ) - (A : ℂ)) •
      (radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (puncturedSlopeClass A 1 0) *
        radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (puncturedSlopeClass A 0 1)) :=
    (isInvolutiveFamily_puncturedSlopeClass A hA).apply_add_of_det_eq_one hAA hA (by norm_num)
      (v := (1, 0)) (w := (0, 1)) (by simp [Skein.TorusProductToSum.det])
  exact eq_top_of_sup_span_eq_top
    (radicalQuotientMk
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A)
    (radicalQuotientMk_surjective _ A) (fun _ hy => radicalQuotientMk_eq_zero_iff.2 hy)
    (radical_sup_span_puncturedSlopeClass A hA) (Submodule.subset_span (mem_insert _ _))
    (Submodule.subset_span (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))))
    (Submodule.subset_span (mem_insert_of_mem _ (mem_insert _ _)))
    ((congrArg (· ∈ Submodule.span ℂ _) hX).mpr (Submodule.smul_mem _ _ (Submodule.subset_span
      (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))))))

/-- The diffeomorphism of the torus attached to a matrix `M` of `SL(2, ℤ)` acts on the quotient
of the skein algebra by its radical by sending the class of a coprime slope `(p, q)` to the
class of the image of `(p, q)` under `M`. -/
theorem radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) {p q p' q' : ℤ} (hpq : IsCoprime p q)
    (hp : M.1 0 0 * p + M.1 0 1 * q = p') (hq : M.1 1 0 * p + M.1 1 1 * q = q') :
    radicalQuotientAlgHom (Torus.slDiffeo Surface.torusOrientation M).2 A
        (radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (puncturedSlopeClass A p q)) =
      radicalQuotientMk
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
        (puncturedSlopeClass A p' q') := by
  subst hp hq
  exact congrArg (radicalQuotientMk
    (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A)
    (skeinAlgHom_slDiffeo_puncturedSlopeClass A M hpq)

/-- **The matrix model of the torus at a primitive twelfth root of unity.**  Let
`A² + A⁻² = 1`.  There is a linear isomorphism `Θ` from the operator space of the torus without
marked points onto the algebra of `2 × 2` complex matrices, the endomorphisms of a vector space
with one basis vector for each of the colours `0` and `1`, such that

* the class of the empty link goes to the identity matrix, and the class of a stack of two
  framed links to the product of their matrices;
* the band over the curve of slope `(1, 0)` goes to the diagonal matrix with the entries `-1`
  and `1`, and the band over the curve of slope `(0, 1)` to the matrix exchanging the two basis
  vectors;
* the quantum representation of the Dehn twist `(z, w) ↦ (z * w, w)` is the conjugation by the
  diagonal matrix with the entries `1` and `-A³`, the twist coefficients of the two colours;
* the quantum representation of the quarter turn `(z, w) ↦ (w⁻¹, z)` is the conjugation by the
  matrix with rows `(1, -1)` and `(-1, -1)`. -/
theorem OperatorSpace.exists_linearEquiv_matrix_torus
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    ∃ Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ,
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅) = 1 ∧
      (∀ L₁ L₂ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (punctured (∅ : Set (Circle × Circle)) × ℝ),
        Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d (L₁.stack L₂)) =
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₁) *
            Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₂)) ∧
      (∀ K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (punctured (∅ : Set (Circle × Circle)) × ℝ),
        shadow K = Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1 →
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d K) = !![-1, 0; 0, 1]) ∧
      (∀ K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (punctured (∅ : Set (Circle × Circle)) × ℝ),
        shadow K = Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1 →
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d K) = !![0, 1; 1, 0]) ∧
      (∀ x, Θ ((rep Surface.torusOrientation ∅ A c d
            (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix))) x) =
          !![1, 0; 0, -(A : ℂ) ^ 3] * Θ x * !![1, 0; 0, -(A : ℂ) ^ 3]⁻¹) ∧
      ∀ x, Θ ((rep Surface.torusOrientation ∅ A c d
            (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix)))
            x) =
          !![1, -1; -1, -1] * Θ x * !![1, -1; -1, -1]⁻¹ := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hfam := isInvolutiveFamily_puncturedSlopeClass A hA
  have := nontrivial_radicalQuotient_torus A (pow_six_eq_neg_one_of_sq_add_sq A hA)
  obtain ⟨Θ, hΘc, hΘa, hT, hS⟩ :=
    hfam.exists_algEquiv_matrix hAA hA (span_radicalQuotientMk_torus A hA)
  have hneg : puncturedSlopeClass A (-1) 0 = puncturedSlopeClass A 1 0 := by
    have h := puncturedSlopeClass_neg A 1 0
    rwa [neg_zero] at h
  refine ⟨(OperatorSpace.toRadicalQuotient Surface.torusOrientation A c d).trans
    Θ.toLinearEquiv, ?_, fun L₁ L₂ => ?_, fun K hK => ?_, fun K hK => ?_, fun x => ?_,
    fun x => ?_⟩
  · exact map_one Θ
  · exact (congrArg (fun y => Θ (radicalQuotientMk
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A y))
      (Skein.SkeinAlgebra.mk_mul_mk _ ℂ A L₁ L₂).symm).trans
      (map_mul Θ
        (radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (Skein.SkeinModule.mk _ ℂ A L₁))
        (radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A
          (Skein.SkeinModule.mk _ ℂ A L₂)))
  · exact (congrArg (fun y => Θ (radicalQuotientMk
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A y))
      (mk_eq_puncturedSlopeClass A hK)).trans hΘc
  · exact (congrArg (fun y => Θ (radicalQuotientMk
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A y))
      (mk_eq_puncturedSlopeClass A hK)).trans hΘa
  · refine (congrArg Θ (OperatorSpace.toRadicalQuotient_rep Surface.torusOrientation A c d
      _ x)).trans (hT (radicalQuotientAlgHom _ A) ?_ ?_ _)
    · exact radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
        isCoprime_one_left (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix])
    · exact radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
        isCoprime_one_right (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix])
  · refine (congrArg Θ (OperatorSpace.toRadicalQuotient_rep Surface.torusOrientation A c d
      _ x)).trans (hS (radicalQuotientAlgHom _ A) ?_ ?_ _)
    · exact radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.quarterTurnMatrix
        isCoprime_one_left (by simp [Torus.quarterTurnMatrix])
        (by simp [Torus.quarterTurnMatrix])
    · exact (radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.quarterTurnMatrix
        isCoprime_one_right (by simp [Torus.quarterTurnMatrix])
        (by simp [Torus.quarterTurnMatrix])).trans
        (congrArg (radicalQuotientMk
          (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) A)
          hneg)

end Torus

end QuantumRep
