/-
Associativity and commutativity of the tensor product of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# The associator and the braiding of the tensor product of graded factorizations

The tensor product of graded factorizations is associative and commutative up to natural
isomorphisms: the associator is the associator of the underlying modules, the braiding takes
`m ⊗ n` to `(-1)^(|m| |n|) n ⊗ m`.  The potentials `w₁ + w₂ + w₃` and `w₁ + (w₂ + w₃)`, and
`w₁ + w₂` and `w₂ + w₁`, are equal but not identical, so both sides are seen as factorizations
of one potential `w` by `GradedFactorization.ofEq`.

## Main definitions

* `MatrixFactorization.GradedFactorization.isoOfLinearEquiv`: an isomorphism of graded
  factorizations from a linear equivalence that is graded in both directions and commutes with the
  differentials.
* `MatrixFactorization.GradedFactorization.tensorAssoc`, with `tensorAssoc_hom_naturality`.
* `MatrixFactorization.GradedFactorization.tensorBraiding`, with
  `tensorBraiding_hom_naturality` and `tensorBraiding_hom_comp_hom`.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

variable {ι : Type}

/-- A linear map that takes every basis vector to a basis vector of the same parity and degree
preserves parity and has degree `0`. -/
theorem isGradedMap_of_apply_basis {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} (σ : G → H) (hf : ∀ g, f (b g) = c (σ g))
    (hp : ∀ g, pc (σ g) = pb g) (hd : ∀ g, dc (σ g) = db g) :
    IsGradedMap b pb db c pc dc f 0 0 := by
  classical
  intro g h
  rw [hf, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨fun hne => ?_, ?_⟩
  · have : σ g ≠ h := by
      rintro rfl
      exact hne (by rw [hp, add_zero])
    simp [this]
  · split_ifs with hgh
    · subst hgh
      rw [hd]
      simpa using HasDegree.one
    · exact HasDegree.zero _

/-- A rational multiple of a graded map is graded of the same parity shift and degree. -/
theorem IsGradedMap.C_smul {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ} (hf : IsGradedMap b pb db c pc dc f ε k)
    (q : ℚ) : IsGradedMap b pb db c pc dc ((MvPolynomial.C q : MvPolynomial ι ℚ) • f) ε k := by
  intro g h
  have e : c.repr (((MvPolynomial.C q : MvPolynomial ι ℚ) • f) (b g)) h
      = MvPolynomial.C q * c.repr (f (b g)) h := by
    rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [e]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hf g h).1 hne, mul_zero]
  · have := HasDegree.mul (MvPolynomial.isWeightedHomogeneous_C (fun _ : ι => (2 : ℤ)) q)
      (hf g h).2
    rwa [zero_add] at this

/-- The sign of a sum of parities is the product of the signs. -/
theorem paritySign_add (p q : ZMod 2) : paritySign (p + q) = paritySign p * paritySign q := by
  fin_cases p <;> fin_cases q <;> decide

namespace GradedFactorization

variable {n : ℕ} {w w₁ w₂ w₃ : MvPolynomial ι ℚ}

/-- An isomorphism of graded factorizations from a linear equivalence of the underlying modules
that preserves parity and degree in both directions and commutes with the differentials. -/
noncomputable def isoOfLinearEquiv {M N : GradedFactorization ι n w}
    (e : M.carrier ≃ₗ[MvPolynomial ι ℚ] N.carrier)
    (he : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg e.toLinearMap 0 0)
    (he' : IsGradedMap N.basis N.parity N.deg M.basis M.parity M.deg e.symm.toLinearMap 0 0)
    (hd : ∀ x, e (M.d x) = N.d (e x)) : M ≅ N where
  hom := ⟨e.toLinearMap, he, LinearMap.ext hd⟩
  inv := ⟨e.symm.toLinearMap, he', LinearMap.ext fun y => e.injective (by
    show e (e.symm (N.d y)) = e (M.d (e.symm y))
    rw [hd, e.apply_symm_apply, e.apply_symm_apply])⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := Subtype.ext (LinearMap.ext fun x => e.apply_symm_apply x)

/-- The parity operator of a tensor product is the tensor product of the parity operators. -/
theorem sign_tensor (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    (M.tensor N).sign = TensorProduct.map M.sign N.sign := by
  refine (M.tensor N).basis.ext fun x => ?_
  rw [sign_basis]
  obtain ⟨g, h⟩ := x
  show paritySign (M.parity g + N.parity h) • (M.basis.tensorProduct N.basis) (g, h)
    = TensorProduct.map M.sign N.sign ((M.basis.tensorProduct N.basis) (g, h))
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, sign_basis, sign_basis,
    paritySign_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- The tensor product of homomorphisms is compatible with integer multiples in the first
factor. -/
theorem tensorMap_zsmul_left {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (z : ℤ) (f : M ⟶ M') (g : N ⟶ N') :
    tensorMap (z • f) g = z • tensorMap f g :=
  map_zsmul (AddMonoidHom.mk' (fun f : M ⟶ M' => tensorMap f g)
    fun f f' => tensorMap_add_left f f' g) z f

/-- The tensor product of homomorphisms is compatible with integer multiples in the second
factor. -/
theorem tensorMap_zsmul_right {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (z : ℤ) (f : M ⟶ M') (g : N ⟶ N') :
    tensorMap f (z • g) = z • tensorMap f g :=
  map_zsmul (AddMonoidHom.mk' (fun g : N ⟶ N' => tensorMap f g)
    fun g g' => tensorMap_add_right f g g') z g

/-- `(f ≫ f') ⊗ 1 = (f ⊗ 1) ≫ (f' ⊗ 1)`. -/
theorem tensorMap_comp_id {M M' M'' : GradedFactorization ι n w₁} (f : M ⟶ M') (f' : M' ⟶ M'')
    (N : GradedFactorization ι n w₂) :
    tensorMap (f ≫ f') (𝟙 N) = tensorMap f (𝟙 N) ≫ tensorMap f' (𝟙 N) := by
  rw [← tensorMap_comp, Category.comp_id]

/-- `1 ⊗ (g ≫ g') = (1 ⊗ g) ≫ (1 ⊗ g')`. -/
theorem tensorMap_id_comp (M : GradedFactorization ι n w₁) {N N' N'' : GradedFactorization ι n w₂}
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorMap (𝟙 M) (g ≫ g') = tensorMap (𝟙 M) g ≫ tensorMap (𝟙 M) g' := by
  rw [← tensorMap_comp, Category.comp_id]

/-- `(f ⊗ 1) ≫ (1 ⊗ g) = (1 ⊗ g) ≫ (f ⊗ 1)`. -/
theorem tensorMap_id_right_comp_id_left {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g : N ⟶ N') :
    tensorMap f (𝟙 N) ≫ tensorMap (𝟙 M') g = tensorMap (𝟙 M) g ≫ tensorMap f (𝟙 N') := by
  rw [← tensorMap_comp, ← tensorMap_comp, Category.comp_id, Category.id_comp, Category.comp_id,
    Category.id_comp]

/-- The differential of a tensor product on a pure tensor. -/
theorem tensor_d_tmul (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (x : M.carrier) (y : N.carrier) :
    (M.tensor N).d (x ⊗ₜ[MvPolynomial ι ℚ] y) = M.d x ⊗ₜ y + M.sign x ⊗ₜ N.d y :=
  rfl

/-- The parity operator of a tensor product on a pure tensor. -/
theorem sign_tensor_tmul (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (x : M.carrier) (y : N.carrier) :
    (M.tensor N).sign (x ⊗ₜ[MvPolynomial ι ℚ] y) = M.sign x ⊗ₜ N.sign y := by
  rw [sign_tensor]
  rfl

/-- The associator `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` of the tensor product of graded factorizations:
the associator of the underlying modules.  Both sides are seen as factorizations of a potential
`w` equal to `w₁ + w₂ + w₃` and to `w₁ + (w₂ + w₃)`. -/
noncomputable def tensorAssoc (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (P : GradedFactorization ι n w₃) (h : w₁ + w₂ + w₃ = w) (h' : w₁ + (w₂ + w₃) = w) :
    (ofEqFunctor h).obj ((M.tensor N).tensor P) ≅ (ofEqFunctor h').obj (M.tensor (N.tensor P)) :=
  isoOfLinearEquiv (M := ((M.tensor N).tensor P).ofEq h) (N := (M.tensor (N.tensor P)).ofEq h')
    (TensorProduct.assoc (MvPolynomial ι ℚ) M.carrier N.carrier P.carrier)
    (isGradedMap_of_apply_basis (c := M.basis.tensorProduct (N.basis.tensorProduct P.basis))
      (fun x => (x.1.1, (x.1.2, x.2)))
      (fun x => by
        obtain ⟨⟨g, h⟩, k⟩ := x
        show TensorProduct.assoc _ _ _ _
            (((M.basis.tensorProduct N.basis).tensorProduct P.basis) ((g, h), k))
          = (M.basis.tensorProduct (N.basis.tensorProduct P.basis)) (g, (h, k))
        simp only [Module.Basis.tensorProduct_apply, TensorProduct.assoc_tmul])
      (fun x => (add_assoc _ _ _).symm) (fun x => (add_assoc _ _ _).symm))
    (isGradedMap_of_apply_basis (c := (M.basis.tensorProduct N.basis).tensorProduct P.basis)
      (fun x => ((x.1, x.2.1), x.2.2))
      (fun x => by
        obtain ⟨g, h, k⟩ := x
        show (TensorProduct.assoc _ _ _ _).symm
            ((M.basis.tensorProduct (N.basis.tensorProduct P.basis)) (g, (h, k)))
          = ((M.basis.tensorProduct N.basis).tensorProduct P.basis) ((g, h), k)
        simp only [Module.Basis.tensorProduct_apply, TensorProduct.assoc_symm_tmul])
      (fun x => add_assoc _ _ _) (fun x => add_assoc _ _ _))
    (fun x => by
      have key : (TensorProduct.assoc (MvPolynomial ι ℚ) M.carrier N.carrier
            P.carrier).toLinearMap ∘ₗ ((M.tensor N).tensor P).d
          = (M.tensor (N.tensor P)).d ∘ₗ (TensorProduct.assoc (MvPolynomial ι ℚ) M.carrier
            N.carrier P.carrier).toLinearMap := by
        refine TensorProduct.ext_threefold fun x y z => ?_
        have h1 : ((M.tensor N).tensor P).d ((x ⊗ₜ[MvPolynomial ι ℚ] y) ⊗ₜ[MvPolynomial ι ℚ] z)
            = (M.d x ⊗ₜ[MvPolynomial ι ℚ] y + M.sign x ⊗ₜ[MvPolynomial ι ℚ] N.d y)
                ⊗ₜ[MvPolynomial ι ℚ] z
              + (M.sign x ⊗ₜ[MvPolynomial ι ℚ] N.sign y) ⊗ₜ[MvPolynomial ι ℚ] P.d z :=
          (tensor_d_tmul (M.tensor N) P (x ⊗ₜ y) z).trans
            (by rw [tensor_d_tmul, sign_tensor_tmul]; rfl)
        have h2 : (M.tensor (N.tensor P)).d
            (x ⊗ₜ[MvPolynomial ι ℚ] (y ⊗ₜ[MvPolynomial ι ℚ] z))
            = M.d x ⊗ₜ[MvPolynomial ι ℚ] (y ⊗ₜ[MvPolynomial ι ℚ] z)
              + M.sign x ⊗ₜ[MvPolynomial ι ℚ] (N.d y ⊗ₜ[MvPolynomial ι ℚ] z
                + N.sign y ⊗ₜ[MvPolynomial ι ℚ] P.d z) :=
          (tensor_d_tmul M (N.tensor P) x (y ⊗ₜ z)).trans (by rw [tensor_d_tmul]; rfl)
        show TensorProduct.assoc (MvPolynomial ι ℚ) M.carrier N.carrier P.carrier
            (((M.tensor N).tensor P).d ((x ⊗ₜ[MvPolynomial ι ℚ] y) ⊗ₜ[MvPolynomial ι ℚ] z))
          = (M.tensor (N.tensor P)).d (x ⊗ₜ[MvPolynomial ι ℚ] (y ⊗ₜ[MvPolynomial ι ℚ] z))
        rw [h1, h2, TensorProduct.add_tmul, map_add, map_add, TensorProduct.assoc_tmul,
          TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_add, add_assoc]
      exact LinearMap.congr_fun key x)

/-- The associator is natural. -/
@[reassoc]
theorem tensorAssoc_hom_naturality {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} {P P' : GradedFactorization ι n w₃} (f : M ⟶ M')
    (g : N ⟶ N') (k : P ⟶ P') (h : w₁ + w₂ + w₃ = w) (h' : w₁ + (w₂ + w₃) = w) :
    (ofEqFunctor h).map (tensorMap (tensorMap f g) k) ≫ (tensorAssoc M' N' P' h h').hom
      = (tensorAssoc M N P h h').hom ≫ (ofEqFunctor h').map (tensorMap f (tensorMap g k)) :=
  Subtype.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The operator `x ⊗ y ↦ (-1)^(|x| |y|) x ⊗ y` on the tensor product of the modules of two
graded factorizations, written with the parity operators as
`(1 ⊗ 1 + s ⊗ 1 + 1 ⊗ s - s ⊗ s) / 2`. -/
noncomputable def koszulSign (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ]
      M.carrier ⊗[MvPolynomial ι ℚ] N.carrier :=
  (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) •
    (LinearMap.id + TensorProduct.map M.sign LinearMap.id + TensorProduct.map LinearMap.id N.sign
      - TensorProduct.map M.sign N.sign)

/-- The Koszul sign operator on a pure tensor. -/
theorem koszulSign_tmul (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (x : M.carrier) (y : N.carrier) :
    koszulSign M N (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) •
        (x ⊗ₜ y + M.sign x ⊗ₜ y + x ⊗ₜ N.sign y - M.sign x ⊗ₜ N.sign y) :=
  rfl

/-- The Koszul sign operator preserves parity and degree. -/
theorem koszulSign_graded (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    IsGradedMap (M.tensor N).basis (M.tensor N).parity (M.tensor N).deg (M.tensor N).basis
      (M.tensor N).parity (M.tensor N).deg (koszulSign M N) 0 0 := by
  have hM := IsGradedMap.id (b := M.basis) (pb := M.parity) (db := M.deg)
    (wt := fun _ => (2 : ℤ))
  have hN := IsGradedMap.id (b := N.basis) (pb := N.parity) (db := N.deg)
    (wt := fun _ => (2 : ℤ))
  have h1 := IsGradedMap.tensorMap M.sign_graded hN
  have h2 := IsGradedMap.tensorMap hM N.sign_graded
  have h3 := IsGradedMap.tensorMap M.sign_graded N.sign_graded
  simp only [add_zero] at h1 h2 h3
  have h0 := IsGradedMap.id (b := (M.tensor N).basis) (pb := (M.tensor N).parity)
    (db := (M.tensor N).deg) (wt := fun _ => (2 : ℤ))
  have h4 := ((h0.add h1).add h2).add h3.neg
  unfold koszulSign
  rw [sub_eq_add_neg]
  exact h4.C_smul (1 / 2)

/-- The swap of the factors of a tensor product of the modules of two graded factorizations
preserves parity and degree. -/
theorem comm_graded (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    IsGradedMap (M.tensor N).basis (M.tensor N).parity (M.tensor N).deg (N.tensor M).basis
      (N.tensor M).parity (N.tensor M).deg
      (TensorProduct.comm (MvPolynomial ι ℚ) M.carrier N.carrier).toLinearMap 0 0 :=
  isGradedMap_of_apply_basis (b := (M.tensor N).basis) (c := (N.tensor M).basis)
    (fun x => (x.2, x.1))
    (fun x => by
      obtain ⟨g, h⟩ := x
      show TensorProduct.comm _ _ _ ((M.basis.tensorProduct N.basis) (g, h))
        = (N.basis.tensorProduct M.basis) (h, g)
      simp only [Module.Basis.tensorProduct_apply, TensorProduct.comm_tmul])
    (fun x => add_comm _ _) (fun x => add_comm _ _)

/-- Swapping the factors, applying the Koszul sign operator, swapping back and applying it again
is the identity. -/
theorem comm_koszulSign_comm_koszulSign (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (t : M.carrier ⊗[MvPolynomial ι ℚ] N.carrier) :
    TensorProduct.comm (MvPolynomial ι ℚ) N.carrier M.carrier (koszulSign N M
      (TensorProduct.comm (MvPolynomial ι ℚ) M.carrier N.carrier (koszulSign M N t))) = t := by
  have hc : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) * MvPolynomial.C (1 / 2 : ℚ) * 4
      = 1 := by
    rw [← map_mul]
    rw [← map_ofNat (MvPolynomial.C (σ := ι) (R := ℚ)) 4, ← map_mul]
    norm_num
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul x y =>
    simp only [koszulSign_tmul, map_smul, map_add, map_sub, TensorProduct.comm_tmul, sign_sign]
    calc _ = ((MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) * MvPolynomial.C (1 / 2 : ℚ) * 4)
          • (x ⊗ₜ[MvPolynomial ι ℚ] y) := by module
      _ = x ⊗ₜ[MvPolynomial ι ℚ] y := by rw [hc, one_smul]

/-- The braiding of the tensor product of the modules of two graded factorizations,
`x ⊗ y ↦ (-1)^(|x| |y|) y ⊗ x`, as a linear equivalence. -/
noncomputable def braidEquiv (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    M.carrier ⊗[MvPolynomial ι ℚ] N.carrier ≃ₗ[MvPolynomial ι ℚ]
      N.carrier ⊗[MvPolynomial ι ℚ] M.carrier :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.comm (MvPolynomial ι ℚ) M.carrier N.carrier).toLinearMap ∘ₗ koszulSign M N)
    ((TensorProduct.comm (MvPolynomial ι ℚ) N.carrier M.carrier).toLinearMap ∘ₗ koszulSign N M)
    (LinearMap.ext fun t => comm_koszulSign_comm_koszulSign N M t)
    (LinearMap.ext fun t => comm_koszulSign_comm_koszulSign M N t)

/-- The braiding on a pure tensor. -/
theorem braidEquiv_tmul (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂)
    (x : M.carrier) (y : N.carrier) :
    braidEquiv M N (x ⊗ₜ[MvPolynomial ι ℚ] y)
      = (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) •
        (y ⊗ₜ[MvPolynomial ι ℚ] x + y ⊗ₜ[MvPolynomial ι ℚ] M.sign x
          + N.sign y ⊗ₜ[MvPolynomial ι ℚ] x - N.sign y ⊗ₜ[MvPolynomial ι ℚ] M.sign x) := by
  show TensorProduct.comm (MvPolynomial ι ℚ) M.carrier N.carrier (koszulSign M N (x ⊗ₜ y)) = _
  simp only [koszulSign_tmul, map_smul, map_add, map_sub, TensorProduct.comm_tmul]

/-- The braiding commutes with the differentials of `M ⊗ N` and `N ⊗ M`. -/
theorem braidEquiv_comp_d (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) :
    (braidEquiv M N).toLinearMap ∘ₗ
        (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d)
      = (TensorProduct.map N.d LinearMap.id + TensorProduct.map N.sign M.d) ∘ₗ
        (braidEquiv M N).toLinearMap := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq, LinearEquiv.coe_coe, map_add, braidEquiv_tmul, map_smul, map_sub, sign_sign,
    sign_comp_of_odd M.d_graded, sign_comp_of_odd N.d_graded, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul]
  module

/-- The braiding `M ⊗ N ≅ N ⊗ M` of the tensor product of graded factorizations,
`x ⊗ y ↦ (-1)^(|x| |y|) y ⊗ x`.  Both sides are seen as factorizations of a potential `w` equal
to `w₁ + w₂` and to `w₂ + w₁`. -/
noncomputable def tensorBraiding (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (h : w₁ + w₂ = w) (h' : w₂ + w₁ = w) :
    (ofEqFunctor h).obj (M.tensor N) ≅ (ofEqFunctor h').obj (N.tensor M) :=
  isoOfLinearEquiv (M := (M.tensor N).ofEq h) (N := (N.tensor M).ofEq h') (braidEquiv M N)
    (by
      have := (koszulSign_graded M N).comp (comm_graded M N)
      rwa [add_zero, add_zero] at this)
    (by
      have := (koszulSign_graded N M).comp (comm_graded N M)
      rwa [add_zero, add_zero] at this)
    (fun t => LinearMap.congr_fun (braidEquiv_comp_d M N) t)

/-- The braiding is natural. -/
@[reassoc]
theorem tensorBraiding_hom_naturality {M M' : GradedFactorization ι n w₁}
    {N N' : GradedFactorization ι n w₂} (f : M ⟶ M') (g : N ⟶ N') (h : w₁ + w₂ = w)
    (h' : w₂ + w₁ = w) :
    (ofEqFunctor h).map (tensorMap f g) ≫ (tensorBraiding M' N' h h').hom
      = (tensorBraiding M N h h').hom ≫ (ofEqFunctor h').map (tensorMap g f) := by
  refine Subtype.ext (TensorProduct.ext' fun x y => ?_)
  show braidEquiv M' N' (f.1 x ⊗ₜ[MvPolynomial ι ℚ] g.1 y)
    = TensorProduct.map g.1 f.1 (braidEquiv M N (x ⊗ₜ[MvPolynomial ι ℚ] y))
  rw [braidEquiv_tmul, braidEquiv_tmul]
  simp only [map_smul, map_add, map_sub, TensorProduct.map_tmul, sign_comp_of_even f.2.1,
    sign_comp_of_even g.2.1]

/-- The braiding is symmetric: the braiding of `M ⊗ N` followed by that of `N ⊗ M` is the
identity. -/
@[reassoc]
theorem tensorBraiding_hom_comp_hom (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) (h : w₁ + w₂ = w) (h' : w₂ + w₁ = w) :
    (tensorBraiding M N h h').hom ≫ (tensorBraiding N M h' h).hom = 𝟙 _ :=
  Subtype.ext (LinearMap.ext fun t => comm_koszulSign_comm_koszulSign M N t)

end GradedFactorization

end MatrixFactorization
