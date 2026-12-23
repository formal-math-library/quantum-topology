/-
Homotopies of homomorphisms of graded factorizations under tensor products and direct sums.
-/
import Canon.MatrixFactorization.Complex

/-!
# Homotopies, tensor products and direct sums of graded factorizations

The homotopy relation on the homomorphisms of graded factorizations is compatible with integer
multiples, with the tensor product with an identity on either side, and with the homomorphisms
out of a direct sum.  Hence the differential of the tensor product of two complexes of graded
factorizations changes by a homotopy when the differentials of the two complexes do.

## Main results

* `MatrixFactorization.GradedFactorization.Homotopic.zsmul`: integer multiples.
* `MatrixFactorization.GradedFactorization.Homotopic.tensorMap_left`, `Homotopic.tensorMap_right`:
  `f ⊗ 1` and `1 ⊗ f` for homotopic `f`, with the homotopies `h ⊗ 1` and `sign ⊗ h`.
* `MatrixFactorization.GradedFactorization.Homotopic.directSumDesc`: homomorphisms out of a
  direct sum with homotopic components.
* `MatrixFactorization.homotopic_tensorComplexD`: the differential of the tensor product of two
  complexes whose differentials are replaced by homotopic ones.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

variable {ι : Type}

/-- An integer multiple of a graded map is graded of the same parity shift and degree. -/
theorem IsGradedMap.zsmul {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ} (hf : IsGradedMap b pb db c pc dc f ε k)
    (z : ℤ) : IsGradedMap b pb db c pc dc (z • f) ε k := by
  induction z using Int.induction_on with
  | zero =>
    rw [zero_smul]
    exact IsGradedMap.zero ε k
  | succ m ih =>
    rw [add_smul, one_smul]
    exact ih.add hf
  | pred m ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact ih.add hf.neg

namespace GradedFactorization

variable {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- Integer multiples of homotopic homomorphisms are homotopic. -/
theorem Homotopic.zsmul {M N : GradedFactorization ι n w} {f g : M ⟶ N} (h : Homotopic f g)
    (z : ℤ) : Homotopic (z • f) (z • g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨z • h, hh.zsmul z, ?_⟩
  show (z • f).1 - (z • g).1 = _
  have e1 : (z • f).1 = z • f.1 := AddSubgroupClass.coe_zsmul _ _
  have e2 : (z • g).1 = z • g.1 := AddSubgroupClass.coe_zsmul _ _
  rw [e1, e2, ← smul_sub, e, smul_add, LinearMap.smul_comp, LinearMap.comp_smul]

/-- The tensor products with an identity on the right of homotopic homomorphisms are homotopic:
if `f - g = h d + d h` then `f ⊗ 1 - g ⊗ 1 = (h ⊗ 1) d + d (h ⊗ 1)`. -/
theorem Homotopic.tensorMap_left {M M' : GradedFactorization ι n w₁} {f g : M ⟶ M'}
    (h : Homotopic f g) (N : GradedFactorization ι n w₂) :
    Homotopic (tensorMap f (𝟙 N)) (tensorMap g (𝟙 N)) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨TensorProduct.map h LinearMap.id, ?_, ?_⟩
  · have := IsGradedMap.tensorMap hh (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    simp only [add_zero] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    have hx : f.1 x - g.1 x = h (M.d x) + M'.d (h x) := LinearMap.congr_fun e x
    show TensorProduct.map f.1 LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y)
        - TensorProduct.map g.1 LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map h LinearMap.id ((TensorProduct.map M.d LinearMap.id
          + TensorProduct.map M.sign N.d :
            M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
              (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map M'.d LinearMap.id + TensorProduct.map M'.sign N.d :
            M'.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map h LinearMap.id (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_comp_of_odd hh, TensorProduct.neg_tmul, ← TensorProduct.sub_tmul, hx,
      TensorProduct.add_tmul]
    abel

/-- The tensor products with an identity on the left of homotopic homomorphisms are homotopic:
if `f - g = h d + d h` then `1 ⊗ f - 1 ⊗ g = (sign ⊗ h) d + d (sign ⊗ h)`. -/
theorem Homotopic.tensorMap_right (M : GradedFactorization ι n w₁)
    {N N' : GradedFactorization ι n w₂} {f g : N ⟶ N'} (h : Homotopic f g) :
    Homotopic (tensorMap (𝟙 M) f) (tensorMap (𝟙 M) g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨TensorProduct.map M.sign h, ?_, ?_⟩
  · have := IsGradedMap.tensorMap M.sign_graded hh
    simp only [zero_add] at this
    exact this
  · apply TensorProduct.ext'
    intro x y
    have hy : f.1 y - g.1 y = h (N.d y) + N'.d (h y) := LinearMap.congr_fun e y
    show TensorProduct.map LinearMap.id f.1 (x ⊗ₜ[MvPolynomial ι ℚ] y)
        - TensorProduct.map LinearMap.id g.1 (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = TensorProduct.map M.sign h ((TensorProduct.map M.d LinearMap.id
          + TensorProduct.map M.sign N.d :
            M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
              (x ⊗ₜ[MvPolynomial ι ℚ] y))
        + (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N'.d :
            M.carrier ⊗[MvPolynomial ι ℚ] N'.carrier →ₗ[MvPolynomial ι ℚ] _)
          (TensorProduct.map M.sign h (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [sign_sign, sign_comp_of_odd M.d_graded, TensorProduct.neg_tmul,
      ← TensorProduct.tmul_sub, hy, TensorProduct.tmul_add]
    abel

variable {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w)

/-- Two homomorphisms out of a direct sum with homotopic components are homotopic. -/
theorem Homotopic.directSumDesc {N : GradedFactorization ι n w} {φ ψ : ∀ j, F j ⟶ N}
    (h : ∀ j, Homotopic (φ j) (ψ j)) :
    Homotopic (GradedFactorization.directSumDesc F φ) (GradedFactorization.directSumDesc F ψ) := by
  choose h hh e using h
  refine ⟨DFinsupp.lsum ℕ h, isGradedMap_lsum F h hh, ?_⟩
  refine DFinsupp.lhom_ext fun j x => ?_
  have hx : (φ j).1 x - (ψ j).1 x = h j ((F j).d x) + N.d (h j x) := LinearMap.congr_fun (e j) x
  show (GradedFactorization.directSumDesc F φ).1 (DFinsupp.single j x)
      - (GradedFactorization.directSumDesc F ψ).1 (DFinsupp.single j x)
    = DFinsupp.lsum ℕ h (DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.single j x))
      + N.d (DFinsupp.lsum ℕ h (DFinsupp.single j x))
  rw [directSumDesc_single, directSumDesc_single, DFinsupp.mapRange.linearMap_apply,
    DFinsupp.mapRange_single, DFinsupp.lsum_single, DFinsupp.lsum_single, hx]

end GradedFactorization

section tensorComplex

open GradedFactorization

variable {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)

/-- The differential of the tensor product of two complexes of graded factorizations changes by
a homotopy when the differentials of the two complexes are replaced by homotopic ones, on the
same terms. -/
theorem homotopic_tensorComplexD (d' : ∀ i j, X.X i ⟶ X.X j)
    (sd : ∀ i j, ¬(ComplexShape.up ℤ).Rel i j → d' i j = 0)
    (cd : ∀ i j k, (ComplexShape.up ℤ).Rel i j → (ComplexShape.up ℤ).Rel j k →
      d' i j ≫ d' j k = 0)
    (e' : ∀ i j, Y.X i ⟶ Y.X j) (se : ∀ i j, ¬(ComplexShape.up ℤ).Rel i j → e' i j = 0)
    (ce : ∀ i j k, (ComplexShape.up ℤ).Rel i j → (ComplexShape.up ℤ).Rel j k →
      e' i j ≫ e' j k = 0)
    (hd : ∀ i j, Homotopic (X.d i j) (d' i j)) (he : ∀ i j, Homotopic (Y.d i j) (e' i j))
    (k : ℤ) :
    Homotopic (tensorComplexD X Y k)
      (tensorComplexD (⟨X.X, d', sd, cd⟩ : CochainComplex (GradedFactorization ι n w₁) ℤ)
        (⟨Y.X, e', se, ce⟩ : CochainComplex (GradedFactorization ι n w₂) ℤ) k) := by
  refine Homotopic.directSumDesc (tensorComplexSummand X Y k) fun p => ?_
  exact (((hd _ _).tensorMap_left _).comp_right _).add
    ((((he _ _).tensorMap_right _).comp_right _).zsmul _)

end tensorComplex

end MatrixFactorization
