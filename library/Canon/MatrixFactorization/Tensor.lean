import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor product of graded matrix factorizations

For factorizations `M` of `w₁` and `N` of `w₂` over the same polynomial ring, `M ⊗ N` is a
factorization of `w₁ + w₂`, with `d (m ⊗ n) = d m ⊗ n + (-1)^|m| m ⊗ d n`.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

variable {ι : Type}

/-- The sign `(-1)^p` of a parity `p` in `ℤ/2`. -/
def paritySign (p : ZMod 2) : ℤ := if p = 0 then 1 else -1

/-- The sign of a parity changes when the parity is raised by one. -/
theorem paritySign_add_one (p : ZMod 2) : paritySign (p + 1) = -paritySign p := by
  fin_cases p <;> decide

/-- The sign of a parity squares to one. -/
theorem paritySign_mul_self (p : ZMod 2) : paritySign p * paritySign p = 1 := by
  fin_cases p <;> decide

/-- The tensor product of two graded maps is graded for the tensor product bases, with parity
shifts and degrees added. -/
theorem IsGradedMap.tensorMap {M N M' N' : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] [AddCommGroup M']
    [Module (MvPolynomial ι ℚ) M'] [AddCommGroup N'] [Module (MvPolynomial ι ℚ) N']
    {G H G' H' : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {b' : Module.Basis G' (MvPolynomial ι ℚ) M'} {pb' : G' → ZMod 2} {db' : G' → ℤ}
    {c' : Module.Basis H' (MvPolynomial ι ℚ) N'} {pc' : H' → ZMod 2} {dc' : H' → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] M'} {g : N →ₗ[MvPolynomial ι ℚ] N'} {ε ε' : ZMod 2} {k k' : ℤ}
    (hf : IsGradedMap b pb db b' pb' db' f ε k) (hg : IsGradedMap c pc dc c' pc' dc' g ε' k') :
    IsGradedMap (b.tensorProduct c) (fun x => pb x.1 + pc x.2) (fun x => db x.1 + dc x.2)
      (b'.tensorProduct c') (fun x => pb' x.1 + pc' x.2) (fun x => db' x.1 + dc' x.2)
      (TensorProduct.map f g) (ε + ε') (k + k') := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  have key : (b'.tensorProduct c').repr (TensorProduct.map f g ((b.tensorProduct c) (x, y)))
      (x', y') = c'.repr (g (c y)) y' * b'.repr (f (b x)) x' := by
    rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  rw [key]
  refine ⟨fun hne => ?_, ?_⟩
  · by_cases h1 : pb' x' = pb x + ε
    · have h2 : pc' y' ≠ pc y + ε' := by
        intro h2
        apply hne
        show pb' x' + pc' y' = pb x + pc y + (ε + ε')
        rw [h1, h2]
        ring
      rw [(hg y y').1 h2, zero_mul]
    · rw [(hf x x').1 h1, mul_zero]
  · have := ((hg y y').2).mul ((hf x x').2)
    convert this using 1
    ring

namespace GradedFactorization

variable {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- The parity operator of a factorization: it multiplies the basis elements of `M⁰` by `1` and
those of `M¹` by `-1`. -/
noncomputable def sign (M : GradedFactorization ι n w) :
    M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier :=
  M.basis.constr ℤ fun g => paritySign (M.parity g) • M.basis g

/-- The coordinates of `sign x` are those of `x`, multiplied by the signs of the parities. -/
theorem repr_sign (M : GradedFactorization ι n w) (x : M.carrier) (h : M.Gen) :
    M.basis.repr (M.sign x) h = (paritySign (M.parity h) : MvPolynomial ι ℚ) * M.basis.repr x h := by
  classical
  rw [sign, Module.Basis.constr_apply, map_finsuppSum, Finsupp.sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.sum, Finset.sum_eq_single h]
  · simp [mul_comm]
  · intro g _ hgh
    simp [hgh]
  · intro hh
    simp [Finsupp.notMem_support_iff.mp hh]

/-- The parity operator preserves parity and degree. -/
theorem sign_graded (M : GradedFactorization ι n w) :
    IsGradedMap M.basis M.parity M.deg M.basis M.parity M.deg M.sign 0 0 := by
  classical
  intro g h
  rw [repr_sign, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨fun hne => ?_, ?_⟩
  · have : g ≠ h := by
      rintro rfl
      simp at hne
    simp [this]
  · split_ifs with hgh
    · subst hgh
      have : HasDegree ((paritySign (M.parity g) : MvPolynomial ι ℚ) * 1) (0 + 0) := by
        refine HasDegree.mul ?_ HasDegree.one
        have : ((paritySign (M.parity g) : ℤ) : MvPolynomial ι ℚ)
            = MvPolynomial.C ((paritySign (M.parity g) : ℤ) : ℚ) := by simp
        rw [this]
        exact MvPolynomial.isWeightedHomogeneous_C _ _
      simpa using this
    · simpa using HasDegree.zero _

/-- The parity operator is an involution. -/
theorem sign_sign (M : GradedFactorization ι n w) (x : M.carrier) : M.sign (M.sign x) = x := by
  apply M.basis.repr.injective
  ext h : 1
  rw [repr_sign, repr_sign, ← mul_assoc, ← Int.cast_mul, paritySign_mul_self]
  simp

/-- A parity-reversing graded map anticommutes with the parity operators. -/
theorem sign_comp_of_odd {M : GradedFactorization ι n w₁} {N : GradedFactorization ι n w₂}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 1 k) (x : M.carrier) :
    N.sign (f x) = -f (M.sign x) := by
  have : N.sign ∘ₗ f = -(f ∘ₗ M.sign) := by
    apply M.basis.ext
    intro g
    apply N.basis.repr.injective
    ext h : 1
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
    rw [repr_sign, sign, Module.Basis.constr_basis, map_zsmul, map_zsmul, Finsupp.smul_apply,
      zsmul_eq_mul]
    by_cases hp : N.parity h = M.parity g + 1
    · rw [hp, paritySign_add_one]
      simp
    · rw [(hf g h).1 hp]
      simp
  exact LinearMap.congr_fun this x

/-- A parity-preserving graded map commutes with the parity operators. -/
theorem sign_comp_of_even {M : GradedFactorization ι n w₁} {N : GradedFactorization ι n w₂}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k) (x : M.carrier) :
    N.sign (f x) = f (M.sign x) := by
  have : N.sign ∘ₗ f = f ∘ₗ M.sign := by
    apply M.basis.ext
    intro g
    apply N.basis.repr.injective
    ext h : 1
    simp only [LinearMap.comp_apply]
    rw [repr_sign, sign, Module.Basis.constr_basis, map_zsmul, map_zsmul, Finsupp.smul_apply,
      zsmul_eq_mul]
    by_cases hp : N.parity h = M.parity g + 0
    · rw [hp, add_zero]
    · rw [(hf g h).1 hp]
      simp
  exact LinearMap.congr_fun this x

/-- The tensor product `M ⊗ N` over the polynomial ring of a factorization `M` of `w₁` and a
factorization `N` of `w₂`: a factorization of `w₁ + w₂` on the tensor product of the modules,
with `(M ⊗ N)ʲ` the sum of the `Mⁱ ⊗ Nʲ⁻ⁱ` and `d (m ⊗ n) = d m ⊗ n + (-1)ⁱ m ⊗ d n` for `m` in
`Mⁱ`. Degrees add.

See more: khovanov-rozansky-matrix-factorizations-i p.29
See more: khovanov-rozansky-matrix-factorizations-i p.6 -/
noncomputable def tensor (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    GradedFactorization ι n (w₁ + w₂) where
  carrier := M.carrier ⊗[MvPolynomial ι ℚ] N.carrier
  Gen := M.Gen × N.Gen
  basis := M.basis.tensorProduct N.basis
  parity x := M.parity x.1 + N.parity x.2
  deg x := M.deg x.1 + N.deg x.2
  d := TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d
  d_graded := by
    have h1 := IsGradedMap.tensorMap M.d_graded (IsGradedMap.id (b := N.basis) (pb := N.parity)
      (db := N.deg))
    have h2 := IsGradedMap.tensorMap M.sign_graded N.d_graded
    simp only [add_zero, zero_add] at h1 h2
    exact h1.add h2
  d_sq m := by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
      rw [M.d_sq, N.d_sq, sign_sign, sign_comp_of_odd M.d_graded, TensorProduct.neg_tmul,
        add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      abel
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

/-- The tensor product `f ⊗ g` of two homomorphisms of graded factorizations. -/
noncomputable def tensorMap {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g : N ⟶ N') :
    M.tensor N ⟶ M'.tensor N' :=
  ⟨TensorProduct.map f.1 g.1, by
    have := IsGradedMap.tensorMap f.2.1 g.2.1
    simp only [add_zero] at this
    exact this, by
    apply TensorProduct.ext'
    intro x y
    have hf : ∀ x, f.1 (M.d x) = M'.d (f.1 x) := fun x => LinearMap.congr_fun f.2.2 x
    have hg : ∀ y, g.1 (N.d y) = N'.d (g.1 y) := fun y => LinearMap.congr_fun g.2.2 y
    show TensorProduct.map f.1 g.1 ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign N.d :
          M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
            (x ⊗ₜ[MvPolynomial ι ℚ] y))
      = (TensorProduct.map M'.d LinearMap.id + TensorProduct.map M'.sign N'.d :
          M'.carrier ⊗[MvPolynomial ι ℚ] N'.carrier →ₗ[MvPolynomial ι ℚ] _)
        (TensorProduct.map f.1 g.1 (x ⊗ₜ[MvPolynomial ι ℚ] y))
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
    rw [hf, hg, sign_comp_of_even f.2.1]⟩

/-- The underlying map of a tensor product of homomorphisms is the tensor product of the maps. -/
theorem tensorMap_val {M M' : GradedFactorization ι n w₁} {N N' : GradedFactorization ι n w₂}
    (f : M ⟶ M') (g : N ⟶ N') : (tensorMap f g).1 = TensorProduct.map f.1 g.1 :=
  rfl

/-- The tensor product of two identity homomorphisms is the identity. -/
theorem tensorMap_id (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    tensorMap (𝟙 M) (𝟙 N) = 𝟙 (M.tensor N) := by
  apply Subtype.ext
  rw [tensorMap_val, id_val, id_val, id_val]
  exact TensorProduct.map_id

/-- The tensor product of homomorphisms is compatible with composition in both factors. -/
theorem tensorMap_comp {M M' M'' : GradedFactorization ι n w₁}
    {N N' N'' : GradedFactorization ι n w₂} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') : tensorMap (f ≫ f') (g ≫ g') = tensorMap f g ≫ tensorMap f' g' := by
  refine Subtype.ext ?_
  show TensorProduct.map (f'.1 ∘ₗ f.1) (g'.1 ∘ₗ g.1)
    = (TensorProduct.map f'.1 g'.1 : M'.carrier ⊗[MvPolynomial ι ℚ] N'.carrier
        →ₗ[MvPolynomial ι ℚ] M''.carrier ⊗[MvPolynomial ι ℚ] N''.carrier)
      ∘ₗ TensorProduct.map f.1 g.1
  exact TensorProduct.ext' fun x y => rfl

/-- The tensor product of homomorphisms vanishes when the first factor does. -/
theorem tensorMap_zero_left {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (g : N ⟶ N') : tensorMap (0 : M ⟶ M') g = 0 := by
  apply Subtype.ext
  rw [tensorMap_val, zero_val, zero_val]
  exact TensorProduct.map_zero_left g.1

/-- The tensor product of homomorphisms vanishes when the second factor does. -/
theorem tensorMap_zero_right {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') : tensorMap f (0 : N ⟶ N') = 0 := by
  apply Subtype.ext
  rw [tensorMap_val, zero_val, zero_val]
  exact TensorProduct.map_zero_right f.1

/-- The tensor product of homomorphisms is additive in the first factor. -/
theorem tensorMap_add_left {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f f' : M ⟶ M') (g : N ⟶ N') :
    tensorMap (f + f') g = tensorMap f g + tensorMap f' g := by
  apply Subtype.ext
  rw [add_val, tensorMap_val, tensorMap_val, tensorMap_val, add_val]
  exact TensorProduct.map_add_left f.1 f'.1 g.1

/-- The tensor product of homomorphisms is additive in the second factor. -/
theorem tensorMap_add_right {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g g' : N ⟶ N') :
    tensorMap f (g + g') = tensorMap f g + tensorMap f g' := by
  apply Subtype.ext
  rw [add_val, tensorMap_val, tensorMap_val, tensorMap_val, add_val]
  exact TensorProduct.map_add_right f.1 g.1 g'.1

end GradedFactorization

end MatrixFactorization
