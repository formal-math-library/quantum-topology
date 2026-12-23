import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Gluing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.Data.Finsupp.Basic

/-!
# Associativity of gluing

Three factorizations glued in either order give the same factorization when the two ways of
substituting agree, the internal variables of both gluings on one side being renamed to those of
the other: both sides are the tensor product of the three over the polynomials in all internal
variables, and the signs of the differentials agree. The isomorphism is natural in the three
factorizations.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

namespace Gluing

section Flatten

variable {S : Type} [CommRing S] {A T ι κ ν : Type}

/-- Exponents in two sets of variables as exponents in their union, renamed by an equivalence. -/
def exponentsEquiv (e : ι ⊕ κ ≃ ν) : (ι →₀ ℕ) × (κ →₀ ℕ) ≃ (ν →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft e)

lemma exponentsEquiv_apply (e : ι ⊕ κ ≃ ν) (a : ι →₀ ℕ) (c : κ →₀ ℕ) :
    exponentsEquiv e (a, c) =
      a.mapDomain (fun i => e (Sum.inl i)) + c.mapDomain (fun i => e (Sum.inr i)) := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hl : Function.Injective fun i => e (Sum.inl i) := e.injective.comp Sum.inl_injective
  have hr : Function.Injective fun i => e (Sum.inr i) := e.injective.comp Sum.inr_injective
  rcases y with i | i
  · simp [exponentsEquiv, Finsupp.mapDomain_apply hl, Finsupp.mapDomain_of_notMem_range]
  · simp [exponentsEquiv, Finsupp.mapDomain_apply hr, Finsupp.mapDomain_of_notMem_range]

/-- The rearrangement of an index carrying exponents of `ι` next to exponents of `κ`. -/
def flattenIndex (E : A ≃ T × (ι →₀ ℕ)) (e : ι ⊕ κ ≃ ν) :
    (Σ _ : A, κ →₀ ℕ) ≃ (Σ _ : T, ν →₀ ℕ) :=
  (Equiv.sigmaEquivProd _ _).trans <| (E.prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl T).prodCongr (exponentsEquiv e)).trans
      (Equiv.sigmaEquivProd _ _).symm

lemma flattenIndex_apply (E : A ≃ T × (ι →₀ ℕ)) (e : ι ⊕ κ ≃ ν) (x : A) (c : κ →₀ ℕ) :
    flattenIndex E e ⟨x, c⟩ = ⟨(E x).1, exponentsEquiv e ((E x).2, c)⟩ := rfl

variable (S) in
/-- Coordinate vectors indexed by monomials in `ι` over polynomials in `κ`, as coordinate vectors
over polynomials in both. -/
def flatten (E : A ≃ T × (ι →₀ ℕ)) (e : ι ⊕ κ ≃ ν) :
    (A →₀ MvPolynomial κ S) ≃ₗ[S] (T →₀ MvPolynomial ν S) :=
  (Finsupp.basis fun _ : A => basisMonomials κ S).equiv
    (Finsupp.basis fun _ : T => basisMonomials ν S) (flattenIndex E e)

lemma flatten_single (E : A ≃ T × (ι →₀ ℕ)) (e : ι ⊕ κ ≃ ν) (x : A) (q : MvPolynomial κ S) :
    flatten S E e (Finsupp.single x q) = Finsupp.single (E x).1
      (rename (fun i => e (Sum.inl i)) (monomial (E x).2 1) *
        rename (fun i => e (Sum.inr i)) q) := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [Finsupp.single_add, map_add, hp, hq, map_add, mul_add, Finsupp.single_add]
  | monomial c r =>
    have h : (Finsupp.single x (monomial c r) : A →₀ MvPolynomial κ S) =
        r • (Finsupp.basis fun _ : A => basisMonomials κ S) ⟨x, c⟩ := by
      simp [smul_monomial]
    rw [h, map_smul, flatten, Module.Basis.equiv_apply, flattenIndex_apply,
      exponentsEquiv_apply]
    simp [rename_monomial, smul_monomial, monomial_mul]

lemma flatten_smul (E : A ≃ T × (ι →₀ ℕ)) (e : ι ⊕ κ ≃ ν) (q : MvPolynomial κ S)
    (v : A →₀ MvPolynomial κ S) :
    flatten S E e (q • v) = rename (fun i => e (Sum.inr i)) q • flatten S E e v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | single x p =>
    rw [Finsupp.smul_single', flatten_single, flatten_single, Finsupp.smul_single', map_mul,
      mul_left_comm]

end Flatten

section Nested

variable {ι κ ν σ τ : Type}

/-- The substitution `f` in the coefficients and the renaming of both sets of internal
variables, on polynomials in the internal and external variables of an inner gluing. -/
def nested (f : τ → MvPolynomial κ (MvPolynomial σ ℚ)) (e : ι ⊕ κ ≃ ν) :
    MvPolynomial ι (MvPolynomial τ ℚ) →+* MvPolynomial ν (MvPolynomial σ ℚ) :=
  eval₂Hom ((rename fun i => e (Sum.inr i)).toRingHom.comp (subst f)) fun i => X (e (Sum.inl i))

lemma nested_monomial (f : τ → MvPolynomial κ (MvPolynomial σ ℚ)) (e : ι ⊕ κ ≃ ν) (a : ι →₀ ℕ)
    (r : MvPolynomial τ ℚ) :
    nested f e (monomial a r) = rename (fun i => e (Sum.inr i)) (subst f r) *
      rename (fun i => e (Sum.inl i)) (monomial a 1) := by
  rw [nested, eval₂Hom_monomial, monomial_eq (s := a), map_one, one_mul, map_finsuppProd]
  simp

end Nested

section Glue

variable {n : ℕ} {ι σ₁ σ₂ σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w)
  {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂}

lemma glue_differential (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    (glue Φ M M').differential = glueLinear Φ M.differential M'.parityTwist +
      glueLinear Φ (LinearMap.id : M.Carrier →ₗ[_] M.Carrier) M'.differential := rfl

lemma glueLinear_add_left (F F' : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    glueLinear Φ (F + F') G = glueLinear Φ F G + glueLinear Φ F' G :=
  LinearMap.ext fun v => LinearMap.congr_fun (tensorMap_add_left Φ.left Φ.right F F' G) v

lemma glueLinear_add_right (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] N.Carrier)
    (G G' : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier) :
    glueLinear Φ F (G + G') = glueLinear Φ F G + glueLinear Φ F G' :=
  LinearMap.ext fun v => LinearMap.congr_fun (tensorMap_add_right Φ.left Φ.right F G G') v

lemma glueLinear_id (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    glueLinear Φ (LinearMap.id : M.Carrier →ₗ[_] M.Carrier)
      (LinearMap.id : M'.Carrier →ₗ[_] M'.Carrier) = LinearMap.id :=
  congrArg Subtype.val (glueHom_id Φ M M')

/-- The sign of the parity of glued factorizations is the product of the two signs. -/
lemma parityTwist_glue (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂) :
    (glue Φ M M').parityTwist = glueLinear Φ M.parityTwist M'.parityTwist := by
  refine (glue Φ M M').basis.ext fun z => ?_
  obtain ⟨⟨i, j⟩, a⟩ := z
  refine ((glue Φ M M').parityTwist_basis ⟨(i, j), a⟩).trans ?_
  show (-1 : MvPolynomial σ ℚ) ^ (M.parity i + M'.parity j).val •
      ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨(i, j), a⟩ :
        M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial σ ℚ)) =
    tensorMap Φ.left Φ.right M.parityTwist M'.parityTwist
      ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨(i, j), a⟩)
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
  simp [tensorMap, parityTwist_basis, tensorVec_single, smul_monomial,
    coordinates, map_neg, map_pow, Finsupp.smul_single]
  congr 1
  rw [show (-1 : MvPolynomial ι (MvPolynomial σ ℚ)) = C (-1) by simp, ← map_pow, ← map_pow,
    ← map_mul, mul_comm (monomial a 1), C_mul_monomial, mul_one]

end Glue

section Triple

variable {σ₁ σ₂ σ₃ : Type} {R : Type} [CommRing R]

/-- The tensor product of three maps after three ring maps. -/
def tripleMap {M₁ N₁ : GradedFreeModule σ₁} {M₂ N₂ : GradedFreeModule σ₂}
    {M₃ N₃ : GradedFreeModule σ₃} (L₁ : MvPolynomial σ₁ ℚ →+* R) (L₂ : MvPolynomial σ₂ ℚ →+* R)
    (L₃ : MvPolynomial σ₃ ℚ →+* R) (F : M₁.Carrier →ₗ[MvPolynomial σ₁ ℚ] N₁.Carrier)
    (G : M₂.Carrier →ₗ[MvPolynomial σ₂ ℚ] N₂.Carrier)
    (H : M₃.Carrier →ₗ[MvPolynomial σ₃ ℚ] N₃.Carrier) :
    (M₁.Index × M₂.Index × M₃.Index →₀ R) →ₗ[R] (N₁.Index × N₂.Index × N₃.Index →₀ R) :=
  Finsupp.linearCombination R fun x =>
    tensorVec R _ _ ((N₁.basis.repr (F (M₁.basis x.1))).mapRange L₁ (map_zero _))
      (tensorVec R _ _ ((N₂.basis.repr (G (M₂.basis x.2.1))).mapRange L₂ (map_zero _))
        ((N₃.basis.repr (H (M₃.basis x.2.2))).mapRange L₃ (map_zero _)))

/-- Ring maps on rational polynomials are determined by the variables. -/
lemma ringHom_ext_X {τ : Type} {f g : MvPolynomial τ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext
    (fun r => RingHom.congr_fun (Subsingleton.elim (f.comp C) (g.comp C)) r) h

end Triple

section BasisEquiv

variable {σ : Type}

/-- A bijection of bases that keeps parity and degree is homogeneous. -/
lemma isHomogeneousMap_basisEquiv {M N : GradedFreeModule σ} (E : M.Index ≃ N.Index)
    (hp : ∀ i, N.parity (E i) = M.parity i) (hd : ∀ i, N.degree (E i) = M.degree i) :
    IsHomogeneousMap (M.basis.equiv N.basis E).toLinearMap 0 0 := by
  classical
  intro i j m hm
  rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.repr_self,
    Finsupp.single_apply] at hm
  split at hm
  · next hij =>
    subst hij
    have hm0 : m = 0 := by
      by_contra hne
      exact hm (by rw [coeff_one, if_neg (Ne.symm hne)])
    exact ⟨by rw [add_zero, hp], by rw [hm0, hd]; simp⟩
  · exact absurd (coeff_zero m) hm

/-- So is its inverse. -/
lemma isHomogeneousMap_basisEquiv_symm {M N : GradedFreeModule σ} (E : M.Index ≃ N.Index)
    (hp : ∀ i, N.parity (E i) = M.parity i) (hd : ∀ i, N.degree (E i) = M.degree i) :
    IsHomogeneousMap (M.basis.equiv N.basis E).symm.toLinearMap 0 0 := by
  rw [Module.Basis.equiv_symm]
  exact isHomogeneousMap_basisEquiv E.symm (fun i => by rw [← hp, Equiv.apply_symm_apply])
    fun i => by rw [← hd, Equiv.apply_symm_apply]

end BasisEquiv

variable {n : ℕ} {σ₁ σ₂ σ₃ σ₁₂ σ₂₃ σ ι κ ι' κ' ν : Type} {w₁ : MvPolynomial σ₁ ℚ}
  {w₂ : MvPolynomial σ₂ ℚ} {w₃ : MvPolynomial σ₃ ℚ} {w₁₂ : MvPolynomial σ₁₂ ℚ}
  {w₂₃ : MvPolynomial σ₂₃ ℚ} {w : MvPolynomial σ ℚ}

/-- The substitutions of two successive gluings agree in the other order, the internal variables
renamed by `e`. -/
structure AssocCompatible (Φ : Data n ι w₁ w₂ w₁₂) (Ψ : Data n κ w₁₂ w₃ w)
    (Φ' : Data n ι' w₂ w₃ w₂₃) (Ψ' : Data n κ' w₁ w₂₃ w) (e : ι ⊕ κ ≃ ι' ⊕ κ') : Prop where
  first : ∀ i, nested Ψ.left e (Φ.left i) = rename Sum.inr (Ψ'.left i)
  second : ∀ i, nested Ψ.left e (Φ.right i) = nested Ψ'.right (Equiv.refl _) (Φ'.left i)
  third : ∀ i, rename (fun x => e (Sum.inr x)) (Ψ.right i) =
    nested Ψ'.right (Equiv.refl _) (Φ'.right i)

section Left

variable (Φ : Data n ι w₁ w₂ w₁₂) (Ψ : Data n κ w₁₂ w₃ w) (e : ι ⊕ κ ≃ ν)

/-- The indices of a factorization glued twice, the first two factors first. -/
def leftIndex (I J K : Type) : (Σ _ : I × J, ι →₀ ℕ) × K ≃ (I × J × K) × (ι →₀ ℕ) where
  toFun x := ((x.1.1.1, x.1.1.2, x.2), x.1.2)
  invFun y := (⟨(y.1.1, y.1.2.1), y.2⟩, y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A factorization glued twice as coordinate vectors over all internal variables. -/
def flattenLeft (M : MatrixFactorization n w₁) (N : MatrixFactorization n w₂)
    (P : MatrixFactorization n w₃) :
    (glue Ψ (glue Φ M N) P).Carrier ≃ₗ[MvPolynomial σ ℚ]
      (M.Index × N.Index × P.Index →₀ MvPolynomial ν (MvPolynomial σ ℚ)) :=
  flatten (MvPolynomial σ ℚ) (leftIndex M.Index N.Index P.Index) e

lemma flatten_tensorVec_left {I : Type} {M : MatrixFactorization n w₁}
    {N : MatrixFactorization n w₂} (u : M.Index × N.Index →₀ MvPolynomial ι (MvPolynomial σ₁₂ ℚ))
    (v : I →₀ MvPolynomial κ (MvPolynomial σ ℚ)) (i : M.Index) (j : N.Index) (k : I) :
    flatten (MvPolynomial σ ℚ) (leftIndex M.Index N.Index I) e
        (tensorVec _ _ _ (coordinates Ψ.left (glue Φ M N).toGradedFreeModule u) v) (i, j, k) =
      nested Ψ.left e (u (i, j)) * rename (fun x => e (Sum.inr x)) (v k) := by
  classical
  let T : (M.Index × N.Index →₀ MvPolynomial ι (MvPolynomial σ₁₂ ℚ)) →+
      ((Σ _ : M.Index × N.Index, ι →₀ ℕ) →₀ MvPolynomial κ (MvPolynomial σ ℚ)) :=
    { toFun := fun x => coordinates Ψ.left (glue Φ M N).toGradedFreeModule x
      map_zero' := (coordinates Ψ.left (glue Φ M N).toGradedFreeModule).map_zero
      map_add' := fun x y => (coordinates Ψ.left (glue Φ M N).toGradedFreeModule).map_add x y }
  show flatten (MvPolynomial σ ℚ) (leftIndex M.Index N.Index I) e
    (tensorVec (MvPolynomial κ (MvPolynomial σ ℚ)) (Σ _ : M.Index × N.Index, ι →₀ ℕ) I (T u) v)
      (i, j, k) = _
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu', add_mul]
  | single x q =>
    induction q using MvPolynomial.induction_on' with
    | add p q hp hq => simp [Finsupp.single_add, hp, hq, add_mul]
    | monomial a r =>
      have h : T (Finsupp.single x (monomial a r)) = Finsupp.single ⟨x, a⟩ (subst Ψ.left r) := by
        have hb : (Finsupp.single x (monomial a r) :
            M.Index × N.Index →₀ MvPolynomial ι (MvPolynomial σ₁₂ ℚ)) =
              r • (Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ₁₂ ℚ)) ⟨x, a⟩ := by
          simp [smul_monomial]
        rw [hb]
        refine ((coordinates Ψ.left (glue Φ M N).toGradedFreeModule).map_smulₛₗ r _).trans ?_
        refine (congrArg (subst Ψ.left r • ·) (coordinates_basis Ψ.left
          (glue Φ M N).toGradedFreeModule ⟨x, a⟩)).trans ?_
        exact (Finsupp.smul_single' _ _ _).trans (congrArg _ (mul_one _))
      rw [h]
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv', mul_add]
      | single y c =>
        obtain ⟨i', j'⟩ := x
        rw [tensorVec_single, flatten_single]
        simp only [leftIndex, Equiv.coe_fn_mk, Finsupp.single_apply, map_mul, Prod.mk.injEq]
        by_cases hx : i' = i ∧ j' = j <;> by_cases hy : y = k
        · rw [if_pos ⟨hx.1, hx.2, hy⟩, if_pos hx, if_pos hy, nested_monomial]
          ring
        · simp [hy]
        · rw [if_neg (fun h => hx ⟨h.1, h.2.1⟩), if_neg hx, map_zero, zero_mul]
        · simp [hy]

/-- Glued maps of a factorization glued twice are triple products. -/
lemma flattenLeft_glueLinear {M M' : MatrixFactorization n w₁} {N N' : MatrixFactorization n w₂}
    {P P' : MatrixFactorization n w₃} (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M'.Carrier)
    (G : N.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier)
    (H : P.Carrier →ₗ[MvPolynomial σ₃ ℚ] P'.Carrier) (v : (glue Ψ (glue Φ M N) P).Carrier) :
    flattenLeft Φ Ψ e M' N' P' (glueLinear Ψ (glueLinear Φ F G) H v) =
      tripleMap ((nested Ψ.left e).comp (subst Φ.left)) ((nested Ψ.left e).comp (subst Φ.right))
        ((rename fun x => e (Sum.inr x)).toRingHom.comp (subst Ψ.right)) F G H
        (flattenLeft Φ Ψ e M N P v) := by
  let A : ((Σ _ : M.Index × N.Index, ι →₀ ℕ) × P.Index →₀ MvPolynomial κ (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial κ (MvPolynomial σ ℚ)]
      ((Σ _ : M'.Index × N'.Index, ι →₀ ℕ) × P'.Index →₀ MvPolynomial κ (MvPolynomial σ ℚ)) :=
    tensorMap Ψ.left Ψ.right (M := (glue Φ M N).toGradedFreeModule)
      (N := (glue Φ M' N').toGradedFreeModule) (glueLinear Φ F G) H
  have hA : ∀ i j a k, A (Finsupp.single (⟨(i, j), a⟩, k) 1) = tensorVec _ _ _
      (coordinates Ψ.left (glue Φ M' N').toGradedFreeModule
        (glueLinear Φ F G ((glue Φ M N).basis ⟨(i, j), a⟩)))
      (coordinates Ψ.right P'.toGradedFreeModule (H (P.basis k))) := fun i j a k =>
    tensorMap_single Ψ.left Ψ.right (M := (glue Φ M N).toGradedFreeModule)
      (N := (glue Φ M' N').toGradedFreeModule) (glueLinear Φ F G) H ⟨(i, j), a⟩ k
  suffices key : ∀ u : (Σ _ : M.Index × N.Index, ι →₀ ℕ) × P.Index →₀
        MvPolynomial κ (MvPolynomial σ ℚ),
      flatten (MvPolynomial σ ℚ) (leftIndex M'.Index N'.Index P'.Index) e (A u) =
        tripleMap ((nested Ψ.left e).comp (subst Φ.left)) ((nested Ψ.left e).comp (subst Φ.right))
          ((rename fun x => e (Sum.inr x)).toRingHom.comp (subst Ψ.right)) F G H
          (flatten (MvPolynomial σ ℚ) (leftIndex M.Index N.Index P.Index) e u) from key v
  clear_value A
  intro u
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single z c =>
    obtain ⟨⟨⟨i, j⟩, a⟩, k⟩ := z
    rw [← mul_one c, ← Finsupp.smul_single', map_smul, flatten_smul, flatten_smul, map_smul,
      flatten_single, map_one (rename fun i => e (Sum.inr i)), mul_one]
    rw [hA]
    refine congrArg _ (Finsupp.ext fun ⟨i', j', k'⟩ => ?_)
    refine (flatten_tensorVec_left Φ Ψ e _ _ i' j' k').trans ?_
    simp only [tripleMap, leftIndex, Equiv.coe_fn_mk, Finsupp.linearCombination_single,
      Finsupp.smul_apply, smul_eq_mul, tensorVec_apply, Finsupp.mapRange_apply]
    have hu : glueLinear Φ F G ((glue Φ M N).basis ⟨(i, j), a⟩) =
        (monomial a (1 : MvPolynomial σ₁₂ ℚ)) • tensorMap Φ.left Φ.right F G
          (Finsupp.single (i, j) 1) := by
      show tensorMap Φ.left Φ.right F G
          ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial σ₁₂ ℚ)) ⟨(i, j), a⟩) = _
      rw [← map_smul, Finsupp.smul_single', mul_one]
      simp
    rw [hu, tensorMap_single]
    simp only [Finsupp.smul_apply, smul_eq_mul, tensorVec_apply, coordinates_apply, map_mul,
      nested_monomial, map_one, one_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring

end Left

section Right

variable (Φ' : Data n ι' w₂ w₃ w₂₃) (Ψ' : Data n κ' w₁ w₂₃ w) (e : ι' ⊕ κ' ≃ ν)

/-- The indices of a factorization glued twice, the last two factors first. -/
def rightIndex (I J K : Type) : I × (Σ _ : J × K, ι' →₀ ℕ) ≃ (I × J × K) × (ι' →₀ ℕ) where
  toFun x := ((x.1, x.2.1.1, x.2.1.2), x.2.2)
  invFun y := (y.1.1, ⟨(y.1.2.1, y.1.2.2), y.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A factorization glued twice in the other order as coordinate vectors over all internal
variables. -/
def flattenRight (M : MatrixFactorization n w₁) (N : MatrixFactorization n w₂)
    (P : MatrixFactorization n w₃) :
    (glue Ψ' M (glue Φ' N P)).Carrier ≃ₗ[MvPolynomial σ ℚ]
      (M.Index × N.Index × P.Index →₀ MvPolynomial ν (MvPolynomial σ ℚ)) :=
  flatten (MvPolynomial σ ℚ) (rightIndex M.Index N.Index P.Index) e

lemma flatten_tensorVec_right {I : Type} {N : MatrixFactorization n w₂}
    {P : MatrixFactorization n w₃} (v : I →₀ MvPolynomial κ' (MvPolynomial σ ℚ))
    (u : N.Index × P.Index →₀ MvPolynomial ι' (MvPolynomial σ₂₃ ℚ))
    (i : I) (j : N.Index) (k : P.Index) :
    flatten (MvPolynomial σ ℚ) (rightIndex I N.Index P.Index) e
        (tensorVec _ _ _ v (coordinates Ψ'.right (glue Φ' N P).toGradedFreeModule u)) (i, j, k) =
      rename (fun x => e (Sum.inr x)) (v i) * nested Ψ'.right e (u (j, k)) := by
  classical
  let T : (N.Index × P.Index →₀ MvPolynomial ι' (MvPolynomial σ₂₃ ℚ)) →+
      ((Σ _ : N.Index × P.Index, ι' →₀ ℕ) →₀ MvPolynomial κ' (MvPolynomial σ ℚ)) :=
    { toFun := fun x => coordinates Ψ'.right (glue Φ' N P).toGradedFreeModule x
      map_zero' := (coordinates Ψ'.right (glue Φ' N P).toGradedFreeModule).map_zero
      map_add' := fun x y => (coordinates Ψ'.right (glue Φ' N P).toGradedFreeModule).map_add x y }
  show flatten (MvPolynomial σ ℚ) (rightIndex I N.Index P.Index) e
    (tensorVec (MvPolynomial κ' (MvPolynomial σ ℚ)) I (Σ _ : N.Index × P.Index, ι' →₀ ℕ) v (T u))
      (i, j, k) = _
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu', mul_add]
  | single x q =>
    induction q using MvPolynomial.induction_on' with
    | add p q hp hq => simp [Finsupp.single_add, hp, hq, mul_add]
    | monomial a r =>
      have h : T (Finsupp.single x (monomial a r)) =
          Finsupp.single ⟨x, a⟩ (subst Ψ'.right r) := by
        have hb : (Finsupp.single x (monomial a r) :
            N.Index × P.Index →₀ MvPolynomial ι' (MvPolynomial σ₂₃ ℚ)) =
              r • (Finsupp.basis fun _ => basisMonomials ι' (MvPolynomial σ₂₃ ℚ)) ⟨x, a⟩ := by
          simp [smul_monomial]
        rw [hb]
        refine ((coordinates Ψ'.right (glue Φ' N P).toGradedFreeModule).map_smulₛₗ r _).trans ?_
        refine (congrArg (subst Ψ'.right r • ·) (coordinates_basis Ψ'.right
          (glue Φ' N P).toGradedFreeModule ⟨x, a⟩)).trans ?_
        exact (Finsupp.smul_single' _ _ _).trans (congrArg _ (mul_one _))
      rw [h]
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv', add_mul]
      | single y c =>
        obtain ⟨j', k'⟩ := x
        rw [tensorVec_single, flatten_single]
        simp only [rightIndex, Equiv.coe_fn_mk, Finsupp.single_apply, map_mul, Prod.mk.injEq]
        by_cases hx : j' = j ∧ k' = k <;> by_cases hy : y = i
        · rw [if_pos ⟨hy, hx⟩, if_pos hx, if_pos hy, nested_monomial]
          ring
        · simp [hy]
        · rw [if_neg (fun h => hx h.2), if_neg hx, map_zero, mul_zero]
        · simp [hy]

/-- Glued maps of a factorization glued twice in the other order are triple products. -/
lemma flattenRight_glueLinear {M M' : MatrixFactorization n w₁} {N N' : MatrixFactorization n w₂}
    {P P' : MatrixFactorization n w₃} (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M'.Carrier)
    (G : N.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier)
    (H : P.Carrier →ₗ[MvPolynomial σ₃ ℚ] P'.Carrier) (v : (glue Ψ' M (glue Φ' N P)).Carrier) :
    flattenRight Φ' Ψ' e M' N' P' (glueLinear Ψ' F (glueLinear Φ' G H) v) =
      tripleMap ((rename fun x => e (Sum.inr x)).toRingHom.comp (subst Ψ'.left))
        ((nested Ψ'.right e).comp (subst Φ'.left)) ((nested Ψ'.right e).comp (subst Φ'.right))
        F G H (flattenRight Φ' Ψ' e M N P v) := by
  let A : (M.Index × (Σ _ : N.Index × P.Index, ι' →₀ ℕ) →₀ MvPolynomial κ' (MvPolynomial σ ℚ))
      →ₗ[MvPolynomial κ' (MvPolynomial σ ℚ)]
      (M'.Index × (Σ _ : N'.Index × P'.Index, ι' →₀ ℕ) →₀ MvPolynomial κ' (MvPolynomial σ ℚ)) :=
    tensorMap Ψ'.left Ψ'.right (M' := (glue Φ' N P).toGradedFreeModule)
      (N' := (glue Φ' N' P').toGradedFreeModule) F (glueLinear Φ' G H)
  have hA : ∀ i j k a, A (Finsupp.single (i, ⟨(j, k), a⟩) 1) = tensorVec _ _ _
      (coordinates Ψ'.left M'.toGradedFreeModule (F (M.basis i)))
      (coordinates Ψ'.right (glue Φ' N' P').toGradedFreeModule
        (glueLinear Φ' G H ((glue Φ' N P).basis ⟨(j, k), a⟩))) := fun i j k a =>
    tensorMap_single Ψ'.left Ψ'.right (M' := (glue Φ' N P).toGradedFreeModule)
      (N' := (glue Φ' N' P').toGradedFreeModule) F (glueLinear Φ' G H) i ⟨(j, k), a⟩
  suffices key : ∀ u : M.Index × (Σ _ : N.Index × P.Index, ι' →₀ ℕ) →₀
        MvPolynomial κ' (MvPolynomial σ ℚ),
      flatten (MvPolynomial σ ℚ) (rightIndex M'.Index N'.Index P'.Index) e (A u) =
        tripleMap ((rename fun x => e (Sum.inr x)).toRingHom.comp (subst Ψ'.left))
          ((nested Ψ'.right e).comp (subst Φ'.left)) ((nested Ψ'.right e).comp (subst Φ'.right))
          F G H (flatten (MvPolynomial σ ℚ) (rightIndex M.Index N.Index P.Index) e u) from key v
  clear_value A
  intro u
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp [hu, hu']
  | single z c =>
    obtain ⟨i, ⟨⟨j, k⟩, a⟩⟩ := z
    rw [← mul_one c, ← Finsupp.smul_single', map_smul, flatten_smul, flatten_smul, map_smul,
      flatten_single, map_one (rename fun i => e (Sum.inr i)), mul_one]
    rw [hA]
    refine congrArg _ (Finsupp.ext fun ⟨i', j', k'⟩ => ?_)
    refine (flatten_tensorVec_right Φ' Ψ' e _ _ i' j' k').trans ?_
    simp only [tripleMap, rightIndex, Equiv.coe_fn_mk, Finsupp.linearCombination_single,
      Finsupp.smul_apply, smul_eq_mul, tensorVec_apply, Finsupp.mapRange_apply]
    have hu : glueLinear Φ' G H ((glue Φ' N P).basis ⟨(j, k), a⟩) =
        (monomial a (1 : MvPolynomial σ₂₃ ℚ)) • tensorMap Φ'.left Φ'.right G H
          (Finsupp.single (j, k) 1) := by
      show tensorMap Φ'.left Φ'.right G H
          ((Finsupp.basis fun _ => basisMonomials ι' (MvPolynomial σ₂₃ ℚ)) ⟨(j, k), a⟩) = _
      rw [← map_smul, Finsupp.smul_single', mul_one]
      simp
    rw [hu, tensorMap_single]
    simp only [Finsupp.smul_apply, smul_eq_mul, tensorVec_apply, coordinates_apply, map_mul,
      nested_monomial, map_one, one_mul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring

end Right

section Associator

variable (Φ : Data n ι w₁ w₂ w₁₂) (Ψ : Data n κ w₁₂ w₃ w) (Φ' : Data n ι' w₂ w₃ w₂₃)
  (Ψ' : Data n κ' w₁ w₂₃ w) {e : ι ⊕ κ ≃ ι' ⊕ κ'}

/-- The rearrangement of the bases of the two orders of gluing. -/
def assocIndex (e : ι ⊕ κ ≃ ι' ⊕ κ') (I J K : Type) :
    (Σ _ : (Σ _ : I × J, ι →₀ ℕ) × K, κ →₀ ℕ) ≃
      (Σ _ : I × (Σ _ : J × K, ι' →₀ ℕ), κ' →₀ ℕ) :=
  (flattenIndex (leftIndex I J K) e).trans (flattenIndex (rightIndex I J K) (Equiv.refl _)).symm

lemma flattenIndex_assocIndex (e : ι ⊕ κ ≃ ι' ⊕ κ') {I J K : Type}
    (z : Σ _ : (Σ _ : I × J, ι →₀ ℕ) × K, κ →₀ ℕ) :
    flattenIndex (rightIndex I J K) (Equiv.refl _) (assocIndex e I J K z) =
      flattenIndex (leftIndex I J K) e z :=
  Equiv.apply_symm_apply _ _

lemma assocIndex_source (e : ι ⊕ κ ≃ ι' ⊕ κ') (M : MatrixFactorization n w₁)
    (N : MatrixFactorization n w₂) (P : MatrixFactorization n w₃)
    (z : (glue Ψ (glue Φ M N) P).Index) :
    (glue Ψ' M (glue Φ' N P)).parity (assocIndex e M.Index N.Index P.Index z) =
        (glue Ψ (glue Φ M N) P).parity z ∧
      (glue Ψ' M (glue Φ' N P)).degree (assocIndex e M.Index N.Index P.Index z) =
        (glue Ψ (glue Φ M N) P).degree z := by
  obtain ⟨⟨⟨⟨i, j⟩, a⟩, k⟩, c⟩ := z
  generalize hz : assocIndex e M.Index N.Index P.Index ⟨(⟨(i, j), a⟩, k), c⟩ = y
  obtain ⟨⟨i', ⟨⟨j', k'⟩, a'⟩⟩, c'⟩ := y
  have h := flattenIndex_assocIndex e
    (⟨(⟨(i, j), a⟩, k), c⟩ : Σ _ : (Σ _ : M.Index × N.Index, ι →₀ ℕ) × P.Index, κ →₀ ℕ)
  rw [hz, flattenIndex_apply, flattenIndex_apply, exponentsEquiv_apply, exponentsEquiv_apply,
    Sigma.mk.inj_iff, heq_eq_eq] at h
  simp only [rightIndex, leftIndex, Equiv.coe_fn_mk, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, hd⟩ := h
  refine ⟨(congrArg (glue Ψ' M (glue Φ' N P)).parity hz).trans
    (add_assoc (M.parity i') (N.parity j') (P.parity k')).symm,
    (congrArg (glue Ψ' M (glue Φ' N P)).degree hz).trans ?_⟩
  have hd' := congrArg Finsupp.degree hd
  simp only [map_add, Finsupp.degree_mapDomain] at hd'
  show M.degree i' + (N.degree j' + P.degree k' + 2 * (a'.degree : ℤ)) + 2 * (c'.degree : ℤ) =
    M.degree i' + N.degree j' + 2 * (a.degree : ℤ) + P.degree k' + 2 * (c.degree : ℤ)
  omega

/-- The rearrangement of the two orders of gluing as a linear equivalence. -/
def assocLinear (e : ι ⊕ κ ≃ ι' ⊕ κ') (M : MatrixFactorization n w₁) (N : MatrixFactorization n w₂)
    (P : MatrixFactorization n w₃) :
    (glue Ψ (glue Φ M N) P).Carrier ≃ₗ[MvPolynomial σ ℚ] (glue Ψ' M (glue Φ' N P)).Carrier :=
  (glue Ψ (glue Φ M N) P).basis.equiv (glue Ψ' M (glue Φ' N P)).basis
    (assocIndex e M.Index N.Index P.Index)

lemma flattenRight_assocLinear (e : ι ⊕ κ ≃ ι' ⊕ κ') (M : MatrixFactorization n w₁)
    (N : MatrixFactorization n w₂) (P : MatrixFactorization n w₃)
    (v : (glue Ψ (glue Φ M N) P).Carrier) :
    flattenRight Φ' Ψ' (Equiv.refl _) M N P (assocLinear Φ Ψ Φ' Ψ' e M N P v) =
      flattenLeft Φ Ψ e M N P v := by
  refine LinearMap.congr_fun ((glue Ψ (glue Φ M N) P).basis.ext
    (f₁ := (flattenRight Φ' Ψ' (Equiv.refl _) M N P).toLinearMap ∘ₗ
      (assocLinear Φ Ψ Φ' Ψ' e M N P).toLinearMap)
    (f₂ := (flattenLeft Φ Ψ e M N P).toLinearMap) fun z => ?_) v
  refine (congrArg (flattenRight Φ' Ψ' (Equiv.refl _) M N P)
    (Module.Basis.equiv_apply _ z _ _)).trans ?_
  refine (Module.Basis.equiv_apply (glue Ψ' M (glue Φ' N P)).basis
    (assocIndex e M.Index N.Index P.Index z) _ _).trans ?_
  refine Eq.trans ?_ (Module.Basis.equiv_apply _ z _ _).symm
  exact congrArg _ (flattenIndex_assocIndex e z)

variable (h : AssocCompatible Φ Ψ Φ' Ψ' e)
include h

/-- The rearrangement commutes with glued maps. -/
lemma assocLinear_glueLinear {M M' : MatrixFactorization n w₁} {N N' : MatrixFactorization n w₂}
    {P P' : MatrixFactorization n w₃} (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] M'.Carrier)
    (G : N.Carrier →ₗ[MvPolynomial σ₂ ℚ] N'.Carrier)
    (H : P.Carrier →ₗ[MvPolynomial σ₃ ℚ] P'.Carrier) (v : (glue Ψ (glue Φ M N) P).Carrier) :
    assocLinear Φ Ψ Φ' Ψ' e M' N' P' (glueLinear Ψ (glueLinear Φ F G) H v) =
      glueLinear Ψ' F (glueLinear Φ' G H) (assocLinear Φ Ψ Φ' Ψ' e M N P v) := by
  refine (flattenRight Φ' Ψ' (Equiv.refl _) M' N' P').injective ?_
  rw [flattenRight_assocLinear, flattenLeft_glueLinear, flattenRight_glueLinear,
    flattenRight_assocLinear]
  have h₁ : (nested Ψ.left e).comp (subst Φ.left) =
      (rename fun x => Equiv.refl (ι' ⊕ κ') (Sum.inr x)).toRingHom.comp (subst Ψ'.left) :=
    ringHom_ext_X
      fun i => by simpa [subst] using h.first i
  have h₂ : (nested Ψ.left e).comp (subst Φ.right) =
      (nested Ψ'.right (Equiv.refl _)).comp (subst Φ'.left) :=
    ringHom_ext_X
      fun i => by simpa [subst] using h.second i
  have h₃ : (rename fun x => e (Sum.inr x)).toRingHom.comp (subst Ψ.right) =
      (nested Ψ'.right (Equiv.refl _)).comp (subst Φ'.right) :=
    ringHom_ext_X
      fun i => by simpa [subst] using h.third i
  rw [h₁, h₂, h₃]

/-- The rearrangement commutes with the differentials. -/
lemma assocLinear_differential (M : MatrixFactorization n w₁) (N : MatrixFactorization n w₂)
    (P : MatrixFactorization n w₃) (v : (glue Ψ (glue Φ M N) P).Carrier) :
    assocLinear Φ Ψ Φ' Ψ' e M N P ((glue Ψ (glue Φ M N) P).differential v) =
      (glue Ψ' M (glue Φ' N P)).differential (assocLinear Φ Ψ Φ' Ψ' e M N P v) := by
  rw [glue_differential Ψ, glue_differential Φ, glue_differential Ψ', glue_differential Φ',
    parityTwist_glue, glueLinear_add_left, glueLinear_add_right, ← glueLinear_id Φ M N]
  simp only [LinearMap.add_apply, map_add, assocLinear_glueLinear Φ Ψ Φ' Ψ' h, add_assoc]

/-- Associativity of gluing. -/
def glueAssoc (M : MatrixFactorization n w₁) (N : MatrixFactorization n w₂)
    (P : MatrixFactorization n w₃) : glue Ψ (glue Φ M N) P ≅ glue Ψ' M (glue Φ' N P) where
  hom := ⟨(assocLinear Φ Ψ Φ' Ψ' e M N P).toLinearMap,
    isHomogeneousMap_basisEquiv _ (fun z => (assocIndex_source Φ Ψ Φ' Ψ' e M N P z).1)
      fun z => (assocIndex_source Φ Ψ Φ' Ψ' e M N P z).2,
    LinearMap.ext fun v => (assocLinear_differential Φ Ψ Φ' Ψ' h M N P v).symm⟩
  inv := ⟨(assocLinear Φ Ψ Φ' Ψ' e M N P).symm.toLinearMap,
    isHomogeneousMap_basisEquiv_symm _ (fun z => (assocIndex_source Φ Ψ Φ' Ψ' e M N P z).1)
      fun z => (assocIndex_source Φ Ψ Φ' Ψ' e M N P z).2,
    LinearMap.ext fun v => (assocLinear Φ Ψ Φ' Ψ' e M N P).injective <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [assocLinear_differential Φ Ψ Φ' Ψ' h, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]⟩
  hom_inv_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => (assocLinear Φ Ψ Φ' Ψ' e M N P).symm_apply_apply v)
  inv_hom_id := MatrixFactorization.hom_ext
    (LinearMap.ext fun v => (assocLinear Φ Ψ Φ' Ψ' e M N P).apply_symm_apply v)

/-- Associativity is natural in all three factors. -/
lemma glueAssoc_naturality {M M' : MatrixFactorization n w₁} {N N' : MatrixFactorization n w₂}
    {P P' : MatrixFactorization n w₃} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P') :
    glueHom Ψ (glueHom Φ f g) k ≫ (glueAssoc Φ Ψ Φ' Ψ' h M' N' P').hom =
      (glueAssoc Φ Ψ Φ' Ψ' h M N P).hom ≫ glueHom Ψ' f (glueHom Φ' g k) :=
  MatrixFactorization.hom_ext
    (LinearMap.ext fun v => assocLinear_glueLinear Φ Ψ Φ' Ψ' h f.1 g.1 k.1 v)

/-- Associativity as an isomorphism of functors of three factorizations up to homotopy. -/
def glueFunctorAssoc :
    bifunctorComp₁₂ (glueFunctor Φ) (glueFunctor Ψ) ≅
      bifunctorComp₂₃ (glueFunctor Ψ') (glueFunctor Φ') :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun N => NatIso.ofComponents
        (fun P => (CategoryTheory.Quotient.functor _).mapIso
          (glueAssoc Φ Ψ Φ' Ψ' h M.as N.as P.as))
        fun {X Y} k => by
          obtain ⟨k, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective k
          refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
            ((congrArg (CategoryTheory.Quotient.functor _).map ?_).trans
              ((CategoryTheory.Quotient.functor _).map_comp _ _))
          exact (congrArg (fun u => glueHom Ψ u k ≫ _) (glueHom_id Φ M.as N.as).symm).trans
            (glueAssoc_naturality Φ Ψ Φ' Ψ' h (𝟙 M.as) (𝟙 N.as) k))
      fun {X Y} g => by
        obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
        ext P
        exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
          ((congrArg (CategoryTheory.Quotient.functor _).map
            (glueAssoc_naturality Φ Ψ Φ' Ψ' h (𝟙 M.as) g (𝟙 P.as))).trans
              ((CategoryTheory.Quotient.functor _).map_comp _ _)))
    fun {X Y} f => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
      ext N P
      refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
        ((congrArg (CategoryTheory.Quotient.functor _).map
          (glueAssoc_naturality Φ Ψ Φ' Ψ' h f (𝟙 N.as) (𝟙 P.as))).trans ?_)
      rw [glueHom_id]
      exact (CategoryTheory.Quotient.functor _).map_comp _ _

end Associator

end Gluing

end Canon.LinkHomology.KhovanovRozansky
