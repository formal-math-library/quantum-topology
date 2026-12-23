import Canon.Lemmas.MatrixFactorization.QuotientExclusionRow
import Canon.Lemmas.MatrixFactorization.BaseChangeTensor
import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.RestrictComp

/-!
# Exclusion of two variables through a linear row and a row with a free quotient

Let `M` be a graded factorization over the polynomial ring in the variables `ι`, tensored with a
shifted Koszul row `{α, g}{j}` and with a linear row `{a, x_{i₀} - c}`.  The variable `x_{i₀}`
is excluded through the linear row (Khovanov–Rozansky, Proposition 9): the result is the tensor
product of the base changes of `M` and of the first row along the substitution `x_{i₀} ↦ c`,
because base change commutes with the tensor product, and the base change of a Koszul row is
the Koszul row of the images.  If the quotient by the image of `g` is free over the polynomial
ring in fewer variables, a second variable is excluded through the first row.  All maps are
homomorphisms of graded factorizations that become isomorphisms in the homotopy category; they
are natural in `M` and in the row `{α, g}{j}`.

## Main definitions and results

* `MatrixFactorization.exclusionTensorHom`, `exclusionTensorIso`: the exclusion of a variable
  from `(M ⊗ Q) ⊗ {a, x_{i₀} - c}`, with values in the tensor product of the base changes.
* `MatrixFactorization.koszulBaseChangeIso`: the base change of a shifted Koszul row.
* `MatrixFactorization.exclusionRowHom`, `exclusionRowIso`: the case of a shifted Koszul row
  `Q`; `exclusionRowHom_naturality`, `exclusionRowHom_koszulHom`.
* `MatrixFactorization.twoRowExclusionHom`, `twoRowExclusionIso`: the exclusion of two
  variables; `twoRowExclusionHom_naturality`, `twoRowExclusionHom_koszulHom`.
-/

open CategoryTheory Matrix

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

/-- The tensor product with a fixed graded factorization on the left takes an isomorphism of the
second factors to an isomorphism. -/
noncomputable def GradedFactorization.tensorLeftIso {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w₁) {N N' : GradedFactorization ι n w₂} (e : N ≅ N') :
    M.tensor N ≅ M.tensor N' where
  hom := GradedFactorization.tensorMap (𝟙 M) e.hom
  inv := GradedFactorization.tensorMap (𝟙 M) e.inv
  hom_inv_id := by
    rw [← GradedFactorization.tensorMap_comp, e.hom_inv_id, Category.comp_id,
      GradedFactorization.tensorMap_id]
  inv_hom_id := by
    rw [← GradedFactorization.tensorMap_comp, e.inv_hom_id, Category.comp_id,
      GradedFactorization.tensorMap_id]

section Tensor

variable {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}
  {f : κ → ι} (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
  (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
    (2 * (n + 1) - k))
  (h : w₁ + w₂ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)

include hf hi₀ h in
/-- If `w₁ + w₂ + a (x_{i₀} - c)` is a polynomial `w` in the variables `κ`, then the substitution
`x_{i₀} ↦ c` takes `w₁` and `w₂` to polynomials with the sum `w`. -/
theorem substOutside_add_eq_of_add_mul_eq :
    substOutside f c w₁ + substOutside f c w₂ = w := by
  rw [← map_add]
  exact substOutside_eq_of_add_mul_eq hf hi₀ h

/-- The exclusion of a variable from `(M ⊗ Q) ⊗ {a, x_{i₀} - c}`, as a homomorphism of graded
factorizations to the tensor product of the base changes of `M` and of `Q` along the
substitution `x_{i₀} ↦ c`. -/
noncomputable def exclusionTensorHom (M : GradedFactorization ι n w₁)
    (Q : GradedFactorization ι n w₂) :
    (((M.tensor Q).tensor
        (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq h).restrict f hf ⟶
      ((M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).tensor
        (Q.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc))).ofEq
          (substOutside_add_eq_of_add_mul_eq hf hi₀ h) :=
  exclusionHom hf hi₀ hc ha hb h (M.tensor Q) ≫
    (ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf hi₀ h)).map
      (GradedFactorization.baseChangeTensorIso (substOutside f c)
        (hasDegree_substOutside_X hf hc) M Q).hom

/-- The exclusion of a variable from `(M ⊗ Q) ⊗ {a, x_{i₀} - c}` is an isomorphism in the
homotopy category. -/
noncomputable def exclusionTensorIso (M : GradedFactorization ι n w₁)
    (Q : GradedFactorization ι n w₂) :
    (toHmfAll κ n w).obj ((((M.tensor Q).tensor
        (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq h).restrict
          f hf) ≅
      (toHmfAll κ n w).obj
        (((M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).tensor
          (Q.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc))).ofEq
            (substOutside_add_eq_of_add_mul_eq hf hi₀ h)) :=
  exclusionIso hf hi₀ hc ha hb h (M.tensor Q) ≪≫
    (toHmfAll κ n w).mapIso
      ((ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf hi₀ h)).mapIso
        (GradedFactorization.baseChangeTensorIso (substOutside f c)
          (hasDegree_substOutside_X hf hc) M Q))

/-- The isomorphism in the homotopy category is the class of the exclusion homomorphism. -/
theorem exclusionTensorIso_hom (M : GradedFactorization ι n w₁)
    (Q : GradedFactorization ι n w₂) :
    (exclusionTensorIso hf hi₀ hc ha hb h M Q).hom
      = (toHmfAll κ n w).map (exclusionTensorHom hf hi₀ hc ha hb h M Q) :=
  ((toHmfAll κ n w).map_comp _ _).symm

/-- The exclusion of a variable from `(M ⊗ Q) ⊗ {a, x_{i₀} - c}` is natural in `M` and in
`Q`. -/
theorem exclusionTensorHom_naturality {M M' : GradedFactorization ι n w₁}
    {Q Q' : GradedFactorization ι n w₂} (φ : M ⟶ M') (ψ : Q ⟶ Q') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap (GradedFactorization.tensorMap φ ψ)
          (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb))))
        ≫ exclusionTensorHom hf hi₀ hc ha hb h M' Q'
      = exclusionTensorHom hf hi₀ hc ha hb h M Q
        ≫ (ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf hi₀ h)).map
          (GradedFactorization.tensorMap
            (GradedFactorization.baseChangeMap (substOutside f c)
              (hasDegree_substOutside_X hf hc) φ)
            (GradedFactorization.baseChangeMap (substOutside f c)
              (hasDegree_substOutside_X hf hc) ψ)) := by
  have e1 := exclusionHom_naturality hf hi₀ hc ha hb h (GradedFactorization.tensorMap φ ψ)
  have e2 := GradedFactorization.baseChangeTensorIso_naturality (substOutside f c)
    (hasDegree_substOutside_X hf hc) φ ψ
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2' := LinearMap.congr_fun (congrArg Subtype.val e2)
    ((exclusionHom hf hi₀ hc ha hb h (M.tensor Q)).1 t)
  exact (congrArg (GradedFactorization.baseChangeTensorIso (substOutside f c)
    (hasDegree_substOutside_X hf hc) M' Q').hom.1 e1').trans e2'

end Tensor

section KoszulBaseChange

variable {n : ℕ} (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) {a b u : MvPolynomial ι ℚ} {k : ℤ}
  (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (hab : a * b = u) (j : ℤ)

include hab in
/-- The images of two polynomials with a given product have the image of the product as their
product. -/
theorem map_mul_eq_of_mul_eq : ψ a * ψ b = ψ u := by
  rw [← map_mul, hab]

/-- The base change of a shifted Koszul row `{a, b}{j}` along `ψ` is the shifted Koszul row
`{ψ a, ψ b}{j}`. -/
noncomputable def koszulBaseChangeIso :
    ((koszul n (ψ a) (ψ b) k (ha.map_algHom ψ hψ) (hb.map_algHom ψ hψ)).ofEq
        (map_mul_eq_of_mul_eq ψ hab)).gradingShift j ≅
      (((koszul n a b k ha hb).ofEq hab).gradingShift j).baseChange ψ hψ :=
  GradedFactorization.isoBaseChange ψ hψ rfl (((koszul n a b k ha hb).ofEq hab).gradingShift j)
    (((koszul n (ψ a) (ψ b) k (ha.map_algHom ψ hψ) (hb.map_algHom ψ hψ)).ofEq
      (map_mul_eq_of_mul_eq ψ hab)).gradingShift j) (Equiv.refl (Fin 2)) (fun _ => rfl)
    (fun _ => rfl) (fun (g g' : Fin 2) => by
      show (Pi.basisFun (MvPolynomial κ ℚ) (Fin 2)).repr
          (Matrix.toLin' !![0, ψ b; ψ a, 0] (Pi.basisFun (MvPolynomial κ ℚ) (Fin 2) g)) g'
        = ψ ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).repr
          (Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g)) g')
      rw [basisFun_repr_toLin'_basisFun, basisFun_repr_toLin'_basisFun]
      fin_cases g <;> fin_cases g' <;> simp)

/-- The base change of a diagonal map of shifted Koszul rows is the diagonal map of the images
of its entries. -/
theorem koszulBaseChangeIso_hom_naturality {a' b' : MvPolynomial ι ℚ} {k' : ℤ}
    (ha' : HasDegree a' k') (hb' : HasDegree b' (2 * (n + 1) - k')) (hab' : a' * b' = u)
    (j' : ℤ) (p q : MvPolynomial ι ℚ) (hp : HasDegree p (j - j'))
    (hq : HasDegree q (j - j' + (k' - k))) (h₁ : a * q = p * a') (h₂ : b * p = q * b') :
    koszulHom n (ha.map_algHom ψ hψ) (hb.map_algHom ψ hψ) (ha'.map_algHom ψ hψ)
          (hb'.map_algHom ψ hψ) (map_mul_eq_of_mul_eq ψ hab) (map_mul_eq_of_mul_eq ψ hab') j j'
          (ψ p) (ψ q) (hp.map_algHom ψ hψ) (hq.map_algHom ψ hψ)
          (by rw [← map_mul, h₁, map_mul]) (by rw [← map_mul, h₂, map_mul])
        ≫ (koszulBaseChangeIso ψ hψ ha' hb' hab' j').hom
      = (koszulBaseChangeIso ψ hψ ha hb hab j).hom
        ≫ GradedFactorization.baseChangeMap ψ hψ
          (koszulHom n ha hb ha' hb' hab hab' j j' p q hp hq h₁ h₂) :=
  GradedFactorization.isoBaseChange_hom_naturality ψ hψ rfl (Equiv.refl (Fin 2))
    (Equiv.refl (Fin 2)) _ _ _ _ _ _
    (koszulHom n ha hb ha' hb' hab hab' j j' p q hp hq h₁ h₂)
    (koszulHom n (ha.map_algHom ψ hψ) (hb.map_algHom ψ hψ) (ha'.map_algHom ψ hψ)
      (hb'.map_algHom ψ hψ) (map_mul_eq_of_mul_eq ψ hab) (map_mul_eq_of_mul_eq ψ hab') j j'
      (ψ p) (ψ q) (hp.map_algHom ψ hψ) (hq.map_algHom ψ hψ)
      (by rw [← map_mul, h₁, map_mul]) (by rw [← map_mul, h₂, map_mul]))
    (fun (g g' : Fin 2) => by
      show (Pi.basisFun (MvPolynomial κ ℚ) (Fin 2)).repr
          (Matrix.toLin' !![ψ p, 0; 0, ψ q] (Pi.basisFun (MvPolynomial κ ℚ) (Fin 2) g)) g'
        = ψ ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).repr
          (Matrix.toLin' !![p, 0; 0, q] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g)) g')
      rw [basisFun_repr_toLin'_basisFun, basisFun_repr_toLin'_basisFun]
      fin_cases g <;> fin_cases g' <;> simp)

end KoszulBaseChange

section TwoRows

variable {κ' : Type} {n : ℕ} {w₁ u : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}
  {f₂ : κ' → ι} (hf₂ : Function.Injective f₂) {i₀ : ι}
  (hi₀ : ∀ i, i ∉ Set.range f₂ ↔ i = i₀) {c : MvPolynomial κ' ℚ} (hc : HasDegree c 2)
  {a : MvPolynomial ι ℚ} {k₂ : ℤ} (ha : HasDegree a k₂)
  (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c : MvPolynomial ι ℚ)
    (2 * (n + 1) - k₂))
  {f₁ : κ → κ'} (hf₁ : Function.Injective f₁)
  (h : w₁ + u + a * (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c)
    = MvPolynomial.rename f₂ (MvPolynomial.rename f₁ w))

section Row

variable {α g : MvPolynomial ι ℚ} {k₁ : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hαg : α * g = u) (j : ℤ)

/-- The exclusion of a variable from `(M ⊗ {α, g}{j}) ⊗ {a, x_{i₀} - c}`, as a homomorphism of
graded factorizations to the tensor product of the base change of `M` along the substitution
`x_{i₀} ↦ c` and the shifted Koszul row of the images of `α` and `g`. -/
noncomputable def exclusionRowHom (M : GradedFactorization ι n w₁) :
    (((M.tensor (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).tensor
        (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)).ofEq h).restrict
          f₂ hf₂ ⟶
      ((M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)).tensor
        (((koszul n (substOutside f₂ c α) (substOutside f₂ c g) k₁
          (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))).ofEq
            (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)).gradingShift j)).ofEq
          (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) :=
  exclusionTensorHom hf₂ hi₀ hc ha hb h M (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j) ≫
    (ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)).map
      (GradedFactorization.tensorMap
        (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
        (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
          j).inv)

/-- The exclusion of a variable from `(M ⊗ {α, g}{j}) ⊗ {a, x_{i₀} - c}` is an isomorphism in
the homotopy category. -/
noncomputable def exclusionRowIso (M : GradedFactorization ι n w₁) :
    (toHmfAll κ' n (MvPolynomial.rename f₁ w)).obj
        ((((M.tensor (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).tensor
          (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)).ofEq h).restrict
            f₂ hf₂) ≅
      (toHmfAll κ' n (MvPolynomial.rename f₁ w)).obj
        (((M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)).tensor
          (((koszul n (substOutside f₂ c α) (substOutside f₂ c g) k₁
            (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
            (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))).ofEq
              (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)).gradingShift j)).ofEq
            (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)) :=
  exclusionTensorIso hf₂ hi₀ hc ha hb h M (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j) ≪≫
    (toHmfAll κ' n (MvPolynomial.rename f₁ w)).mapIso
      ((ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)).mapIso
        ((M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)).tensorLeftIso
          (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
            j).symm))

/-- The isomorphism in the homotopy category is the class of the exclusion homomorphism. -/
theorem exclusionRowIso_hom (M : GradedFactorization ι n w₁) :
    (exclusionRowIso hf₂ hi₀ hc ha hb h hα hg hαg j M).hom
      = (toHmfAll κ' n (MvPolynomial.rename f₁ w)).map
        (exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M) := by
  exact (congrArg (· ≫ (toHmfAll κ' n (MvPolynomial.rename f₁ w)).map
      ((ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)).map
        (GradedFactorization.tensorMap
          (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
          (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
            j).inv)))
    (exclusionTensorIso_hom hf₂ hi₀ hc ha hb h M
      (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j))).trans
    ((toHmfAll κ' n (MvPolynomial.rename f₁ w)).map_comp _ _).symm

/-- The exclusion of a variable from `(M ⊗ {α, g}{j}) ⊗ {a, x_{i₀} - c}` is natural in `M`. -/
theorem exclusionRowHom_naturality {M M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap
          (GradedFactorization.tensorMap φ
            (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)))
          (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb))))
        ≫ exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M'
      = exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M
        ≫ (ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)).map
          (GradedFactorization.tensorMap
            (GradedFactorization.baseChangeMap (substOutside f₂ c)
              (hasDegree_substOutside_X hf₂ hc) φ)
            (𝟙 (((koszul n (substOutside f₂ c α) (substOutside f₂ c g) k₁
              (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))).ofEq
                (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)).gradingShift j))) := by
  have e1 := exclusionTensorHom_naturality hf₂ hi₀ hc ha hb h φ
    (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j))
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2 : ∀ y, (GradedFactorization.tensorMap
        (𝟙 (M'.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
        (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
          j).inv).1
      ((GradedFactorization.tensorMap
        (GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc) φ)
        (GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc)
          (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)))).1 y)
      = (GradedFactorization.tensorMap
        (GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc) φ)
        (𝟙 (((koszul n (substOutside f₂ c α) (substOutside f₂ c g) k₁
          (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))).ofEq
            (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)).gradingShift j))).1
        ((GradedFactorization.tensorMap
          (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
          (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
            j).inv).1 y) := by
    intro y
    have e3 : GradedFactorization.tensorMap
          (GradedFactorization.baseChangeMap (substOutside f₂ c)
            (hasDegree_substOutside_X hf₂ hc) φ)
          (GradedFactorization.baseChangeMap (substOutside f₂ c)
            (hasDegree_substOutside_X hf₂ hc)
            (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)))
        ≫ GradedFactorization.tensorMap
          (𝟙 (M'.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
          (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
            j).inv
        = GradedFactorization.tensorMap
          (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
          (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
            j).inv
        ≫ GradedFactorization.tensorMap
          (GradedFactorization.baseChangeMap (substOutside f₂ c)
            (hasDegree_substOutside_X hf₂ hc) φ) (𝟙 _) := by
      have hid : GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc)
          (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)) = 𝟙 _ :=
        (baseChangeFunctor (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) n u).map_id _
      rw [hid, ← GradedFactorization.tensorMap_comp, ← GradedFactorization.tensorMap_comp,
        Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    exact LinearMap.congr_fun (congrArg Subtype.val e3) y
  exact (congrArg (GradedFactorization.tensorMap
      (𝟙 (M'.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
      (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
        j).inv).1 e1').trans
    (e2 ((exclusionTensorHom hf₂ hi₀ hc ha hb h M
      (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).1 t))

end Row

section RowMap

variable {α g α' g' : MvPolynomial ι ℚ} {k₁ k₁' : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hα' : HasDegree α' k₁')
  (hg' : HasDegree g' (2 * (n + 1) - k₁')) (hαg : α * g = u) (hαg' : α' * g' = u) (j j' : ℤ)
  (p q : MvPolynomial ι ℚ) (hp : HasDegree p (j - j')) (hq : HasDegree q (j - j' + (k₁' - k₁)))
  (h₁ : α * q = p * α') (h₂ : g * p = q * g')

/-- The exclusion of a variable from `(M ⊗ {α, g}{j}) ⊗ {a, x_{i₀} - c}` is natural in the row:
a diagonal map `(p, q)` of rows goes to the diagonal map of the images of `p` and `q`. -/
theorem exclusionRowHom_koszulHom (M : GradedFactorization ι n w₁) :
    (restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap
          (GradedFactorization.tensorMap (𝟙 M)
            (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂))
          (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb))))
        ≫ exclusionRowHom hf₂ hi₀ hc ha hb h hα' hg' hαg' j' M
      = exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M
        ≫ (ofEqFunctor (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h)).map
          (GradedFactorization.tensorMap
            (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
            (koszulHom n (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (hα'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (hg'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
              (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg') j j' (substOutside f₂ c p)
              (substOutside f₂ c q) (hp.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (hq.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
              (by rw [← map_mul, h₁, map_mul]) (by rw [← map_mul, h₂, map_mul]))) := by
  have e1 := exclusionTensorHom_naturality hf₂ hi₀ hc ha hb h (𝟙 M)
    (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂)
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e3 : GradedFactorization.tensorMap
        (GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc) (𝟙 M))
        (GradedFactorization.baseChangeMap (substOutside f₂ c)
          (hasDegree_substOutside_X hf₂ hc)
          (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂))
      ≫ GradedFactorization.tensorMap
        (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
        (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα' hg' hαg'
          j').inv
      = GradedFactorization.tensorMap
        (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
        (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα hg hαg
          j).inv
      ≫ GradedFactorization.tensorMap
        (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
        (koszulHom n (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hα'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hg'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
          (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg') j j' (substOutside f₂ c p)
          (substOutside f₂ c q) (hp.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (hq.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
          (by rw [← map_mul, h₁, map_mul]) (by rw [← map_mul, h₂, map_mul])) := by
    have hid : GradedFactorization.baseChangeMap (substOutside f₂ c)
        (hasDegree_substOutside_X hf₂ hc) (𝟙 M) = 𝟙 _ :=
      (baseChangeFunctor (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) n w₁).map_id _
    rw [hid, ← GradedFactorization.tensorMap_comp, ← GradedFactorization.tensorMap_comp,
      Category.comp_id]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (koszulBaseChangeIso_hom_naturality (substOutside f₂ c)
      (hasDegree_substOutside_X hf₂ hc) hα hg hαg j hα' hg' hαg' j' p q hp hq h₁ h₂).symm
  have e3' := LinearMap.congr_fun (congrArg Subtype.val e3)
    ((exclusionTensorHom hf₂ hi₀ hc ha hb h M
      (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).1 t)
  exact (congrArg (GradedFactorization.tensorMap
      (𝟙 (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)))
      (koszulBaseChangeIso (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) hα' hg' hαg'
        j').inv).1 e1').trans e3'

end RowMap

section Quotient

variable {α g : MvPolynomial ι ℚ} {k₁ : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hαg : α * g = u) (j : ℤ)
  {ρ : MatRep κ' κ (substOutside f₂ c w₁) w} (D : ρ.Division f₁ (substOutside f₂ c g))

/-- **Exclusion of two variables.**  The exclusion of the variable `x_{i₀}` from
`(M ⊗ {α, g}{j}) ⊗ {a, x_{i₀} - c}` through the linear row, followed by the exclusion of a
second variable through the row `{α, g}{j}` after the substitution `x_{i₀} ↦ c`, the quotient
by the image of `g` being free over the polynomial ring in the remaining variables `κ`: a
homomorphism of graded factorizations to the base change of `M` along the substitution and then
along the representation on the quotient, with its degrees raised by `j`. -/
noncomputable def twoRowExclusionHom (M : GradedFactorization ι n w₁) :
    ((((M.tensor (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).tensor
        (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)).ofEq h).restrict
          f₂ hf₂).restrict f₁ hf₁ ⟶
      (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)).matBaseChange
        (ρ.degShift j) :=
  (restrictFunctor f₁ hf₁ n w).map (exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M) ≫
    D.exclusionHomShift hf₁ (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
      (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j
      (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))

/-- The exclusion of two variables is an isomorphism in the homotopy category. -/
noncomputable def twoRowExclusionIso (M : GradedFactorization ι n w₁) :
    (toHmfAll κ n w).obj
        (((((M.tensor (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)).tensor
          (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)).ofEq h).restrict
            f₂ hf₂).restrict f₁ hf₁) ≅
      (toHmfAll κ n w).obj
        ((M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)).matBaseChange
          (ρ.degShift j)) :=
  (restrictHmfAll f₁ hf₁ n w).mapIso (exclusionRowIso hf₂ hi₀ hc ha hb h hα hg hαg j M) ≪≫
    D.exclusionIsoShift hf₁ (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
      (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j
      (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))

/-- The isomorphism in the homotopy category is the class of the exclusion homomorphism. -/
theorem twoRowExclusionIso_hom (M : GradedFactorization ι n w₁) :
    (twoRowExclusionIso hf₂ hi₀ hc ha hb hf₁ h hα hg hαg j D M).hom
      = (toHmfAll κ n w).map (twoRowExclusionHom hf₂ hi₀ hc ha hb hf₁ h hα hg hαg j D M) :=
  (congrArg (fun x => (restrictHmfAll f₁ hf₁ n w).map x ≫ (toHmfAll κ n w).map
      (D.exclusionHomShift hf₁ (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
        (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
        (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
        (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j
        (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))))
    (exclusionRowIso_hom hf₂ hi₀ hc ha hb h hα hg hαg j M)).trans
    ((toHmfAll κ n w).map_comp _ _).symm

/-- The exclusion of two variables is natural in the factorization `M`. -/
theorem twoRowExclusionHom_naturality {M M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f₁ hf₁ n w).map
        ((restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
          (GradedFactorization.tensorMap
            (GradedFactorization.tensorMap φ
              (𝟙 (((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j)))
            (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)))))
        ≫ twoRowExclusionHom hf₂ hi₀ hc ha hb hf₁ h hα hg hαg j D M'
      = twoRowExclusionHom hf₂ hi₀ hc ha hb hf₁ h hα hg hαg j D M
        ≫ GradedFactorization.matBaseChangeMap (ρ.degShift j)
          (GradedFactorization.baseChangeMap (substOutside f₂ c)
            (hasDegree_substOutside_X hf₂ hc) φ) := by
  have e1 := exclusionRowHom_naturality hf₂ hi₀ hc ha hb h hα hg hαg j φ
  have e2 := D.exclusionHomShift_naturality hf₁
    (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
    (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j
    (GradedFactorization.baseChangeMap (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) φ)
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2' := LinearMap.congr_fun (congrArg Subtype.val e2)
    ((exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M).1 t)
  exact (congrArg (D.exclusionHomShift hf₁ (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
      (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j
      (M'.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))).1 e1').trans e2'

end Quotient

section QuotientRowMap

variable {α g α' g' : MvPolynomial ι ℚ} {k₁ k₁' : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hα' : HasDegree α' k₁')
  (hg' : HasDegree g' (2 * (n + 1) - k₁')) (hαg : α * g = u) (hαg' : α' * g' = u) (j j' : ℤ)
  (p q : MvPolynomial ι ℚ) (hp : HasDegree p (j - j')) (hq : HasDegree q (j - j' + (k₁' - k₁)))
  (h₁ : α * q = p * α') (h₂ : g * p = q * g')
  {ρ ρ' : MatRep κ' κ (substOutside f₂ c w₁) w} (D : ρ.Division f₁ (substOutside f₂ c g))
  (D' : ρ'.Division f₁ (substOutside f₂ c g'))

/-- **The exclusion of two variables is natural in the row.**  A diagonal map
`(p, q) : {α, g}{j} → {α', g'}{j'}` of rows induces, on the base changes along the
representations on the quotients by the images of `g` and of `g'`, the homomorphism given by a
matrix `Φ` that intertwines the two representations and takes the class of `1` to the class of
the image of `p`. -/
theorem twoRowExclusionHom_koszulHom (Φ : ρ.degShift j ⟶ ρ'.degShift j')
    (hΦ : Φ.1 *ᵥ D.one = ρ'.toAlgHom (substOutside f₂ c p) *ᵥ D'.one)
    (M : GradedFactorization ι n w₁) :
    (restrictFunctor f₁ hf₁ n w).map
        ((restrictFunctor f₂ hf₂ n (MvPolynomial.rename f₁ w)).map ((ofEqFunctor h).map
          (GradedFactorization.tensorMap
            (GradedFactorization.tensorMap (𝟙 M)
              (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂))
            (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f₂ c) k₂ ha hb)))))
        ≫ twoRowExclusionHom hf₂ hi₀ hc ha hb hf₁ h hα' hg' hαg' j' D' M
      = twoRowExclusionHom hf₂ hi₀ hc ha hb hf₁ h hα hg hαg j D M
        ≫ matBaseChangeHom Φ
          (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)) := by
  have e1 := exclusionRowHom_koszulHom hf₂ hi₀ hc ha hb (f₁ := f₁) h hα hg hα' hg' hαg hαg' j j'
    p q hp hq h₁ h₂ M
  have e2 := D.exclusionHomShift_koszulHom D' hf₁
    (hα.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (hg.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (hα'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (hg'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg)
    (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg')
    (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j j' (substOutside f₂ c p)
    (substOutside f₂ c q) (hp.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (hq.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
    (by rw [← map_mul, h₁, map_mul]) (by rw [← map_mul, h₂, map_mul]) Φ hΦ
    (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2' := LinearMap.congr_fun (congrArg Subtype.val e2)
    ((exclusionRowHom hf₂ hi₀ hc ha hb h hα hg hαg j M).1 t)
  exact (congrArg (D'.exclusionHomShift hf₁
      (hα'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (hg'.map_algHom _ (hasDegree_substOutside_X hf₂ hc))
      (map_mul_eq_of_mul_eq (substOutside f₂ c) hαg')
      (substOutside_add_eq_of_add_mul_eq hf₂ hi₀ h) j'
      (M.baseChange (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc))).1 e1').trans e2'

end QuotientRowMap

end TwoRows

end MatrixFactorization
