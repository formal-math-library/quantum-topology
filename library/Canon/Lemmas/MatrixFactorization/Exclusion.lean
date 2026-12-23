import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor
import Canon.Lemmas.MatrixFactorization.Closed
import Canon.Lemmas.MatrixFactorization.Component
import Canon.Lemmas.MatrixFactorization.NullHomotopy
import Canon.Lemmas.MatrixFactorization.Substitution

/-!
# Exclusion of a variable from a Koszul factorization

Khovanov and Rozansky, *Matrix factorizations and link homology*, Proposition 9: let `x_{i₀}` be
the only variable outside the image of `f : κ → ι`, let `c` be a polynomial of degree `2` in the
variables `κ`, and let `M` be a graded factorization over the polynomial ring in the variables
`ι` such that the potential of `M ⊗ {a, x_{i₀} - c}` is a polynomial `w` in the variables `κ`.
Then `M ⊗ {a, x_{i₀} - c}`, regarded as a factorization of `w` over the polynomial ring in the
variables `κ` (of infinite rank), is homotopy equivalent to the base change of `M` along the
substitution `x_{i₀} ↦ c`.

The source proves that the map `m ⊗ e₀ ↦ m mod (x_{i₀} - c)`, `m ⊗ e₁ ↦ 0` induces an
isomorphism on cohomology.  Here the homotopy inverse and the homotopy are written out, so that
the statement holds in the homotopy category of all graded factorizations, with no finiteness
condition: with `q` the quotient of the division by `b = x_{i₀} - c`, `σ` the lift of the
coordinates, `ε` the sign operator and `d` the differential of `M`,

* the section is `ḡ ↦ σ ḡ ⊗ e₀ - ε q d σ ḡ ⊗ e₁`;
* the homotopy is `m ⊗ e₀ ↦ ε q m ⊗ e₁`, `m ⊗ e₁ ↦ 0`.

## Main definitions and results

* `MatrixFactorization.exclusionHom`, `exclusionInv`: the homomorphism of graded factorizations
  and its homotopy inverse.
* `MatrixFactorization.exclusionInv_comp_exclusionHom`,
  `homotopic_id_exclusionHom_comp_exclusionInv`: they are inverse to each other up to homotopy.
* `MatrixFactorization.exclusionHom_naturality`: naturality in `M`.
* `MatrixFactorization.exclusionIso`: the isomorphism in the homotopy category `hmfAll`.
* `MatrixFactorization.exclusionNatIso`: the natural isomorphism of functors to `hmfAll`, which
  applies term by term to complexes of graded factorizations.
-/

open CategoryTheory

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

section Koszul

variable (N : Type) [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]

/-- The component of an element of `N ⊗ R²` at a basis element of `R²`. -/
noncomputable def koszulComponent (j : Fin 2) :
    N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] N :=
  (TensorProduct.rid (MvPolynomial ι ℚ) N).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.proj j)

/-- The inclusion of `N` in `N ⊗ R²` at a basis element of `R²`. -/
noncomputable def koszulInclusion (j : Fin 2) :
    N →ₗ[MvPolynomial ι ℚ] N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  (TensorProduct.mk (MvPolynomial ι ℚ) N (Fin 2 → MvPolynomial ι ℚ)).flip (Pi.single j 1)

variable {N}

/-- The component of a pure tensor. -/
theorem koszulComponent_tmul (j : Fin 2) (m : N) (v : Fin 2 → MvPolynomial ι ℚ) :
    koszulComponent N j (m ⊗ₜ[MvPolynomial ι ℚ] v) = v j • m := by
  simp [koszulComponent]

/-- The inclusion at a basis element is the tensor product with it. -/
theorem koszulInclusion_apply (j : Fin 2) (m : N) :
    koszulInclusion N j m
      = m ⊗ₜ[MvPolynomial ι ℚ] (Pi.single j 1 : Fin 2 → MvPolynomial ι ℚ) :=
  rfl

/-- The components of an included element. -/
theorem koszulComponent_koszulInclusion (j j' : Fin 2) (m : N) :
    koszulComponent N j (koszulInclusion (ι := ι) N j' m) = if j = j' then m else 0 := by
  rw [koszulInclusion_apply, koszulComponent_tmul, Pi.single_apply]
  split_ifs <;> simp

/-- An element of `N ⊗ R²` is the sum of its two components. -/
theorem koszulInclusion_koszulComponent
    (t : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    koszulInclusion N 0 (koszulComponent N 0 t) + koszulInclusion N 1 (koszulComponent N 1 t)
      = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [koszulComponent_tmul, koszulComponent_tmul, koszulInclusion_apply, koszulInclusion_apply,
      TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
    congr 1
    funext i
    fin_cases i <;> simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]

/-- Two elements of `N ⊗ R²` with the same components are equal. -/
theorem koszul_ext {t t' : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)}
    (h0 : koszulComponent N 0 t = koszulComponent N 0 t')
    (h1 : koszulComponent N 1 t = koszulComponent N 1 t') : t = t' := by
  rw [← koszulInclusion_koszulComponent t, ← koszulInclusion_koszulComponent t', h0, h1]

/-- The components of the image of an element of `N ⊗ R²` under `φ ⊗ 1` are the images of its
components. -/
theorem koszulComponent_map {N' : Type} [AddCommGroup N'] [Module (MvPolynomial ι ℚ) N']
    (φ : N →ₗ[MvPolynomial ι ℚ] N') (j : Fin 2)
    (t : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    koszulComponent N' j (TensorProduct.map φ LinearMap.id t) = φ (koszulComponent N j t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [TensorProduct.map_tmul, koszulComponent_tmul, koszulComponent_tmul, map_smul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (δ s : N →ₗ[MvPolynomial ι ℚ] N) (a b : MvPolynomial ι ℚ)

/-- The first component of the differential `δ ⊗ 1 + s ⊗ d` of `N ⊗ {a, b}`. -/
theorem koszulComponent_zero_d (t : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    koszulComponent N 0 ((TensorProduct.map δ LinearMap.id
        + TensorProduct.map s (Matrix.toLin' !![0, b; a, 0]) :
          N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
      = δ (koszulComponent N 0 t) + b • s (koszulComponent N 1 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
      koszulComponent_tmul, koszulComponent_tmul, koszulComponent_tmul,
      koszulComponent_tmul, map_smul, map_smul, smul_smul]
    congr 2
    simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel

/-- The second component of the differential `δ ⊗ 1 + s ⊗ d` of `N ⊗ {a, b}`. -/
theorem koszulComponent_one_d (t : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    koszulComponent N 1 ((TensorProduct.map δ LinearMap.id
        + TensorProduct.map s (Matrix.toLin' !![0, b; a, 0]) :
          N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
      = δ (koszulComponent N 1 t) + a • s (koszulComponent N 0 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
      koszulComponent_tmul, koszulComponent_tmul, koszulComponent_tmul,
      koszulComponent_tmul, map_smul, map_smul, smul_smul]
    congr 2
    simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel

end Koszul

/-- The tensor product with a fixed graded factorization on the right, as a functor. -/
noncomputable def tensorRightFunctor {n : ℕ} (w₁ : MvPolynomial ι ℚ) {w₂ : MvPolynomial ι ℚ}
    (K : GradedFactorization ι n w₂) :
    GradedFactorization ι n w₁ ⥤ GradedFactorization ι n (w₁ + w₂) where
  obj M := M.tensor K
  map φ := GradedFactorization.tensorMap φ (𝟙 K)
  map_id M := GradedFactorization.tensorMap_id M K
  map_comp φ χ := by
    rw [← GradedFactorization.tensorMap_comp, Category.comp_id]

namespace GradedFactorization

variable {n : ℕ}

/-- The differential anticommutes with the sign operator. -/
theorem d_sign {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (x : M.carrier) :
    M.d (M.sign x) = -M.sign (M.d x) := by
  rw [sign_d, neg_neg]

/-- A homogeneous element of parity `ε` and degree `j` is homogeneous of any parity and degree
equal to these. -/
theorem IsHomogeneous.congr {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w}
    {ε ε' : ZMod 2} {j j' : ℤ} {x : M.carrier} (hx : M.IsHomogeneous ε j x) (hε : ε = ε')
    (hj : j = j') : M.IsHomogeneous ε' j' x :=
  hε ▸ hj ▸ hx

/-- A difference of homogeneous elements of the same parity and degree is homogeneous. -/
theorem IsHomogeneous.sub {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w} {ε : ZMod 2}
    {j : ℤ} {x y : M.carrier} (hx : M.IsHomogeneous ε j x) (hy : M.IsHomogeneous ε j y) :
    M.IsHomogeneous ε j (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- A homogeneous element of a graded factorization is homogeneous, of the same parity and
degree, in the restriction of the factorization to fewer variables. -/
theorem IsHomogeneous.restrict {f : κ → ι} (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
    {M : GradedFactorization ι n (MvPolynomial.rename f w)} {ε : ZMod 2} {j : ℤ} {x : M.carrier}
    (hx : M.IsHomogeneous ε j x) : (M.restrict f hf).IsHomogeneous ε j x := by
  rintro ⟨g, m⟩
  show (M.parity g ≠ ε → (restrictBasis hf M.basis).repr x (g, m) = 0) ∧
    HasDegree ((restrictBasis hf M.basis).repr x (g, m))
      (j - (M.deg g + 2 * ((Finsupp.degree m : ℕ) : ℤ)))
  rw [restrictBasis_repr]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hx g).1 hne, map_zero, MvPolynomial.coeff_zero]
  · exact ((hx g).2.coeff_splitVariables f hf m).congr (by ring)

/-- The quotient of the division of a homogeneous element by `x_{i₀} - c`, with `c` homogeneous
of degree `2`, is homogeneous, of the same parity and of the degree lowered by `2`. -/
theorem IsHomogeneous.divOutsideModule {f : κ → ι} (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) {c : MvPolynomial κ ℚ} (hc : HasDegree c 2)
    {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w} {ε : ZMod 2} {j : ℤ} {x : M.carrier}
    (hx : M.IsHomogeneous ε j x) :
    M.IsHomogeneous ε (j - 2) (divOutsideModule f c hf hi₀ M.basis x) := by
  intro g
  rw [repr_divOutsideModule]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hx g).1 hne, divOutside_zero]
  · exact (HasDegree.divOutside hf hi₀ hc (hx g).2).congr (by ring)

end GradedFactorization

section Retract

variable {n : ℕ} {w₁ : MvPolynomial ι ℚ} (M : GradedFactorization ι n w₁)
  (f : κ → ι) (c : MvPolynomial κ ℚ) (hf : Function.Injective f) {i₀ : ι}
  (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) (a : MvPolynomial ι ℚ)

/-- The map `m ⊗ e₀ ↦ m mod (x_{i₀} - c)`, `m ⊗ e₁ ↦ 0` from `M ⊗ {a, x_{i₀} - c}` to the
coordinates of the base change of `M` along the substitution `x_{i₀} ↦ c`. -/
noncomputable def exclusionFun (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.Gen →₀ MvPolynomial κ ℚ :=
  baseChangeCoordinates (substOutside f c) M.basis (koszulComponent M.carrier 0 t)

/-- The section of `exclusionFun`: the element `ḡ` of the basis goes to
`g ⊗ e₀ - ε (q (d g)) ⊗ e₁`, where `q` is the quotient of the division by `x_{i₀} - c` and `ε` the
sign operator of `M`. -/
noncomputable def exclusionSection (y : M.Gen →₀ MvPolynomial κ ℚ) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 0 (liftCoordinates f M.basis y)
    - koszulInclusion M.carrier 1
      (M.sign (divOutsideModule f c hf hi₀ M.basis (M.d (liftCoordinates f M.basis y))))

/-- The homotopy of the exclusion of a variable: `m ⊗ e₀ ↦ ε (q m) ⊗ e₁`, `m ⊗ e₁ ↦ 0`. -/
noncomputable def exclusionHomotopy
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 1
    (M.sign (divOutsideModule f c hf hi₀ M.basis (koszulComponent M.carrier 0 t)))

include hf in
/-- The map `exclusionFun` commutes with the differentials. -/
theorem exclusionFun_d (h₀ : i₀ ∉ Set.range f)
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    exclusionFun M f c ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, MvPolynomial.X i₀
          - MvPolynomial.rename f c; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
      = baseChangeLinearMap (substOutside f c) M.basis M.basis M.d (exclusionFun M f c t) := by
  rw [exclusionFun, koszulComponent_zero_d, map_add, baseChangeCoordinates_X_sub_smul f c hf _ h₀,
    add_zero, exclusionFun, baseChangeLinearMap_coordinates]

include hf in
/-- The map `exclusionSection` is a section of `exclusionFun`. -/
theorem exclusionFun_exclusionSection (y : M.Gen →₀ MvPolynomial κ ℚ) :
    exclusionFun M f c (exclusionSection M f c hf hi₀ y) = y := by
  rw [exclusionFun, exclusionSection, map_sub, koszulComponent_koszulInclusion,
    koszulComponent_koszulInclusion, if_pos rfl, if_neg (by decide), sub_zero,
    baseChangeCoordinates_liftCoordinates f c hf]

/-- The key identity behind the section of the exclusion of a variable: with `q` the quotient of
the division by `b = x_{i₀} - c`, `σ` the lift of the coordinates and `d̄` the differential after
the substitution, `d q d σ + a σ = -q d σ d̄`, because `d² + a b` is multiplication by a
polynomial `w` in the variables `κ`. -/
theorem d_divOutsideModule_d_liftCoordinates
    (hψ : ∀ i, HasDegree (substOutside f c (MvPolynomial.X i)) 2) {w : MvPolynomial κ ℚ}
    (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)
    (y : M.Gen →₀ MvPolynomial κ ℚ) :
    M.d (divOutsideModule f c hf hi₀ M.basis (M.d (liftCoordinates f M.basis y)))
        + a • liftCoordinates f M.basis y
      = -divOutsideModule f c hf hi₀ M.basis (M.d (liftCoordinates f M.basis
          (baseChangeLinearMap (substOutside f c) M.basis M.basis M.d y))) := by
  have h₀ : i₀ ∉ Set.range f := (hi₀ i₀).2 rfl
  set b : MvPolynomial ι ℚ := MvPolynomial.X i₀ - MvPolynomial.rename f c with hb
  set σ := liftCoordinates f M.basis with hσ
  set q := divOutsideModule f c hf hi₀ M.basis with hq
  set D := baseChangeLinearMap (substOutside f c) M.basis M.basis M.d with hD
  -- the substitution takes `w₁` to `w`
  have hw : substOutside f c w₁ = w := by
    have h1 := congrArg (substOutside f c) h
    rw [map_add, map_mul, substOutside_X_sub_rename c hf h₀, mul_zero, add_zero,
      substOutside_rename c hf] at h1
    exact h1
  -- division of `d σ y` and of `d σ d̄ y`
  have e1 : b • q (M.d (σ y)) = M.d (σ y) - σ (D y) := by
    have h1 := smul_divOutsideModule_add f c hf hi₀ M.basis (M.d (σ y))
    rw [← baseChangeLinearMap_coordinates, baseChangeCoordinates_liftCoordinates f c hf] at h1
    exact eq_sub_of_add_eq h1
  have e2 : b • q (M.d (σ (D y))) = M.d (σ (D y)) - MvPolynomial.rename f w • σ y := by
    have h1 := smul_divOutsideModule_add f c hf hi₀ M.basis (M.d (σ (D y)))
    rw [← baseChangeLinearMap_coordinates, baseChangeCoordinates_liftCoordinates f c hf] at h1
    have h2 : D (D y) = w • y := by
      rw [← hw]
      exact (M.baseChange (substOutside f c) hψ).d_sq y
    rw [h2, liftCoordinates_smul] at h1
    exact eq_sub_of_add_eq h1
  -- both sides agree after multiplication by `b`
  have key : b • (M.d (q (M.d (σ y))) + a • σ y) = b • (-q (M.d (σ (D y)))) := by
    rw [smul_add, ← map_smul, e1, map_sub, M.d_sq, smul_neg, e2, smul_smul, ← h]
    rw [add_smul, mul_comm b a]
    abel
  have h3 := congrArg q key
  rw [divOutsideModule_smul, divOutsideModule_smul] at h3
  exact h3

/-- The map `exclusionSection` commutes with the differentials. -/
theorem d_exclusionSection
    (hψ : ∀ i, HasDegree (substOutside f c (MvPolynomial.X i)) 2) {w : MvPolynomial κ ℚ}
    (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)
    (y : M.Gen →₀ MvPolynomial κ ℚ) :
    (TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, MvPolynomial.X i₀
          - MvPolynomial.rename f c; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        (exclusionSection M f c hf hi₀ y)
      = exclusionSection M f c hf hi₀
          (baseChangeLinearMap (substOutside f c) M.basis M.basis M.d y) := by
  have key := d_divOutsideModule_d_liftCoordinates M f c hf hi₀ a hψ h y
  have e1 := smul_divOutsideModule_add f c hf hi₀ M.basis (M.d (liftCoordinates f M.basis y))
  rw [← baseChangeLinearMap_coordinates, baseChangeCoordinates_liftCoordinates f c hf] at e1
  refine koszul_ext ?_ ?_
  · rw [koszulComponent_zero_d]
    simp only [exclusionSection, map_sub, koszulComponent_koszulInclusion, if_pos,
      sub_zero, zero_sub, GradedFactorization.sign_sign, map_neg, smul_neg,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
    exact e1.symm
  · rw [koszulComponent_one_d]
    simp only [exclusionSection, map_sub, koszulComponent_koszulInclusion, if_pos,
      sub_zero, zero_sub, map_neg,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [GradedFactorization.d_sign, neg_neg, ← map_smul, ← map_add, key, map_neg]

/-- The homotopy of the exclusion of a variable: the identity minus the composite of
`exclusionFun` and its section is `h d + d h` for `h = exclusionHomotopy`. -/
theorem exclusionHomotopy_d_add
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    t - exclusionSection M f c hf hi₀ (exclusionFun M f c t)
      = exclusionHomotopy M f c hf hi₀
          ((TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, MvPolynomial.X i₀
              - MvPolynomial.rename f c; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
        + (TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, MvPolynomial.X i₀
              - MvPolynomial.rename f c; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
          (exclusionHomotopy M f c hf hi₀ t) := by
  set m₀ := koszulComponent M.carrier 0 t with hm₀
  set m₁ := koszulComponent M.carrier 1 t with hm₁
  have e1 := smul_divOutsideModule_add f c hf hi₀ M.basis m₀
  -- the quotient of `d m₀`
  have e2 : divOutsideModule f c hf hi₀ M.basis (M.d m₀)
      = M.d (divOutsideModule f c hf hi₀ M.basis m₀)
        + divOutsideModule f c hf hi₀ M.basis (M.d (liftCoordinates f M.basis
            (baseChangeCoordinates (substOutside f c) M.basis m₀))) := by
    conv_lhs => rw [← e1]
    rw [map_add, map_smul, map_add, divOutsideModule_smul]
  refine koszul_ext ?_ ?_
  · rw [map_add, koszulComponent_zero_d]
    simp only [exclusionSection, exclusionHomotopy, exclusionFun, map_sub,
      koszulComponent_koszulInclusion, if_pos, sub_zero, zero_add, map_zero,
      GradedFactorization.sign_sign, show ¬((0 : Fin 2) = 1) by decide, if_false]
    rw [← hm₀, sub_eq_iff_eq_add]
    exact e1.symm
  · rw [map_add, koszulComponent_one_d]
    simp only [exclusionSection, exclusionHomotopy, exclusionFun, map_sub,
      koszulComponent_koszulInclusion, if_pos, zero_sub, map_zero, smul_zero, add_zero,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false,
      sub_neg_eq_add]
    rw [← hm₀, ← hm₁, koszulComponent_zero_d, ← hm₀, ← hm₁, map_add, divOutsideModule_smul,
      map_add, GradedFactorization.sign_sign, e2, map_add,
      GradedFactorization.sign_d]
    abel

end Retract

section LinearMaps

variable {n : ℕ} {w₁ : MvPolynomial ι ℚ} (M : GradedFactorization ι n w₁)
  (f : κ → ι) (c : MvPolynomial κ ℚ) (hf : Function.Injective f) {i₀ : ι}
  (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)

/-- The map `exclusionFun` as a linear map over the polynomial ring in the variables `κ`. -/
noncomputable def exclusionLinearMap :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ] (M.Gen →₀ MvPolynomial κ ℚ) where
  toFun t := exclusionFun M f c t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        exclusionFun M f c (t + t') = exclusionFun M f c t + exclusionFun M f c t' :=
      fun t t' => by simp only [exclusionFun, map_add]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        exclusionFun M f c (MvPolynomial.rename f s • t) = s • exclusionFun M f c t :=
      fun t => by rw [exclusionFun, map_smul, baseChangeCoordinates_rename_smul f c hf]; rfl
    exact h t

/-- The map `exclusionSection` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionSectionLinearMap :
    (M.Gen →₀ MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ]
      RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun y := exclusionSection M f c hf hi₀ y
  map_add' y y' := by
    have h : exclusionSection M f c hf hi₀ (y + y')
        = exclusionSection M f c hf hi₀ y + exclusionSection M f c hf hi₀ y' := by
      simp only [exclusionSection, map_add]
      abel
    exact h
  map_smul' s y := by
    have h : exclusionSection M f c hf hi₀ (s • y)
        = MvPolynomial.rename f s • exclusionSection M f c hf hi₀ y := by
      simp only [exclusionSection, liftCoordinates_smul, map_smul, divOutsideModule_rename_smul,
        smul_sub]
    exact h

/-- The map `exclusionHomotopy` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionHomotopyLinearMap :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ]
        RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun t := exclusionHomotopy M f c hf hi₀ t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        exclusionHomotopy M f c hf hi₀ (t + t')
          = exclusionHomotopy M f c hf hi₀ t + exclusionHomotopy M f c hf hi₀ t' :=
      fun t t' => by simp only [exclusionHomotopy, map_add]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        exclusionHomotopy M f c hf hi₀ (MvPolynomial.rename f s • t)
          = MvPolynomial.rename f s • exclusionHomotopy M f c hf hi₀ t :=
      fun t => by
        simp only [exclusionHomotopy, map_smul, divOutsideModule_rename_smul]
    exact h t

end LinearMaps

section Exclusion

variable {n : ℕ} {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}
  {f : κ → ι} (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
  (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
    (2 * (n + 1) - k))
  (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)
  (M : GradedFactorization ι n w₁)

include hf hi₀ h in
/-- If `w₁ + a (x_{i₀} - c)` is a polynomial `w` in the variables `κ`, then the substitution
`x_{i₀} ↦ c` takes `w₁` to `w`. -/
theorem substOutside_eq_of_add_mul_eq : substOutside f c w₁ = w := by
  have h1 := congrArg (substOutside f c) h
  rw [map_add, map_mul, substOutside_X_sub_rename c hf ((hi₀ i₀).2 rfl), mul_zero, add_zero,
    substOutside_rename c hf] at h1
  exact h1

include hf hi₀ hc hb in
/-- In a graded Koszul factorization `{a, x_{i₀} - c}` the polynomial `a` has degree `2 n`. -/
theorem eq_two_mul_of_hasDegree_X_sub : k = 2 * n := by
  have h2 : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ) 2 :=
    (HasDegree.X i₀).sub (hc.rename f)
  have := MvPolynomial.IsWeightedHomogeneous.inj_right
    (X_sub_rename_ne_zero c hf ((hi₀ i₀).2 rfl)) hb h2
  linarith

/-- The map `exclusionFun` takes the elements of the basis of `M ⊗ {a, x_{i₀} - c}` over the
polynomial ring in the variables `κ` to homogeneous elements of the same parity and degree. -/
theorem isHomogeneous_exclusionFun (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 0)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ) + 0)
      (exclusionFun M f c ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  have e : exclusionFun M f c ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))
      = substOutside f c ((splitVariables f hf).symm (MvPolynomial.monomial m 1))
        • substOutside f c ((Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ) 0)
          • Finsupp.single g 1 := by
    rw [exclusionFun, map_smul, koszulComponent_tmul,
      baseChangeCoordinates_smul, baseChangeCoordinates_smul, baseChangeCoordinates_basis]
  rw [e]
  have hm : HasDegree (substOutside f c ((splitVariables f hf).symm (MvPolynomial.monomial m 1)))
      (2 * ((Finsupp.degree m : ℕ) : ℤ)) :=
    (hasDegree_splitVariables_symm_monomial f hf m).map_algHom _
      (hasDegree_substOutside_X hf hc)
  have hg := GradedFactorization.isHomogeneous_basis
    (M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)) g
  fin_cases i
  · have h1 : substOutside f c ((Pi.single (0 : Fin 2) 1 : Fin 2 → MvPolynomial ι ℚ) 0) = 1 := by
      simp
    simp only [Fin.zero_eta, h1, one_smul]
    exact (hg.smul hm).congr (by show M.parity g = _; simp) (by show M.deg g + _ = _; simp)
  · have h1 : substOutside f c ((Pi.single (1 : Fin 2) 1 : Fin 2 → MvPolynomial ι ℚ) 0) = 0 := by
      simp
    simp only [Fin.mk_one, h1, zero_smul, smul_zero]
    exact GradedFactorization.IsHomogeneous.zero _ _ _

/-- The inclusion of `M` in `M ⊗ {a, b}` at a basis element of `{a, b}` takes homogeneous
elements to homogeneous elements, the parity and the degree being raised by those of the basis
element. -/
theorem isHomogeneous_koszulInclusion {b : MvPolynomial ι ℚ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (i : Fin 2) {ε : ZMod 2} {j : ℤ} {x : M.carrier}
    (hx : M.IsHomogeneous ε j x) :
    (M.tensor (koszul n a b k ha hb)).IsHomogeneous (ε + (if i = 0 then 0 else 1))
      (j + (if i = 0 then 0 else n + 1 - k)) (koszulInclusion M.carrier i x) := by
  have hi : IsGradedMap M.basis M.parity M.deg (M.tensor (koszul n a b k ha hb)).basis
      (M.tensor (koszul n a b k ha hb)).parity (M.tensor (koszul n a b k ha hb)).deg
      (koszulInclusion M.carrier i) (if i = 0 then 0 else 1) (if i = 0 then 0 else n + 1 - k) := by
    intro g
    have h1 := GradedFactorization.isHomogeneous_basis (M.tensor (koszul n a b k ha hb)) (g, i)
    have h2 : (M.tensor (koszul n a b k ha hb)).basis (g, i) = koszulInclusion M.carrier i
        (M.basis g) := by
      show (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) (g, i) = _
      rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, koszulInclusion_apply]
    rw [h2] at h1
    exact h1
  exact hx.map hi

include hc in
/-- The section of the exclusion of a variable takes the elements of the basis of the base
change of `M` to homogeneous elements of the same parity and degree. -/
theorem isHomogeneous_exclusionSection (g : M.Gen) :
    (M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).IsHomogeneous
      (M.parity g + 0) (M.deg g + 0)
      (exclusionSection M f c hf hi₀ (Finsupp.single g 1)) := by
  have hk := eq_two_mul_of_hasDegree_X_sub hf hi₀ hc hb
  have hg := GradedFactorization.isHomogeneous_basis M g
  rw [exclusionSection, liftCoordinates_single]
  have t1 := isHomogeneous_koszulInclusion M ha hb 0 hg
  have t2 := isHomogeneous_koszulInclusion M ha hb 1
    (((hg.map M.d_graded).divOutsideModule hf hi₀ hc).map M.sign_graded)
  refine (t1.congr (by simp) (by simp)).sub (t2.congr ?_ ?_)
  · simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    rw [add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, add_zero]
  · simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    rw [hk]
    ring

include hc in
/-- The homotopy of the exclusion of a variable takes the elements of the basis of
`M ⊗ {a, x_{i₀} - c}` over the polynomial ring in the variables `κ` to homogeneous elements of
the other parity, the degree being lowered by `n + 1`. -/
theorem isHomogeneous_exclusionHomotopy (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 1)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ)
        + -(n + 1))
      (exclusionHomotopy M f c hf hi₀ ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  have hk := eq_two_mul_of_hasDegree_X_sub hf hi₀ hc hb
  rw [exclusionHomotopy, map_smul, koszulComponent_tmul]
  fin_cases i
  · have hx := (GradedFactorization.isHomogeneous_basis M g).smul
      (hasDegree_splitVariables_symm_monomial f hf m)
    have t := isHomogeneous_koszulInclusion M ha hb 1
      ((hx.divOutsideModule hf hi₀ hc).map M.sign_graded)
    simp only [Fin.zero_eta, Pi.single_eq_same, one_smul]
    refine t.congr ?_ ?_
    · simp
    · simp only [Fin.isValue, one_ne_zero, if_false, if_true, add_zero]
      rw [hk]
      ring
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne', zero_smul, smul_zero, map_zero]
    exact GradedFactorization.IsHomogeneous.zero _ _ _

/-- The basis of `M ⊗ {a, b}` over the polynomial ring in the variables `κ`: the monomials in
the other variables times the elements `g ⊗ eᵢ`. -/
theorem restrictBasis_tensorProduct_basisFun (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))) ((g, i), m)
      = (splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ) := by
  rw [restrictBasis_apply, Module.Basis.tensorProduct_apply, Pi.basisFun_apply]

include hc in
/-- The linear map of the exclusion of a variable preserves parities and degrees. -/
theorem isGradedMap_exclusionLinearMap :
    IsGradedMap
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) M.parity M.deg
      (exclusionLinearMap M f c hf) 0 0 := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := isHomogeneous_exclusionFun hf hc (k := k) M g i m
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

include hc in
/-- The section of the exclusion of a variable preserves parities and degrees. -/
theorem isGradedMap_exclusionSectionLinearMap
    (ha : HasDegree a k)
    (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
      (2 * (n + 1) - k))
    (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w) :
    IsGradedMap (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) M.parity M.deg
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (exclusionSectionLinearMap M f c hf hi₀) 0 0 := by
  intro g
  have key := (isHomogeneous_exclusionSection hf hi₀ hc ha hb M g).restrict
    (M := (M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq h)
    hf
  have e : (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) g
      = Finsupp.single g 1 := by
    rw [Finsupp.coe_basisSingleOne]
  rw [e]
  exact key

include hc in
/-- The homotopy of the exclusion of a variable reverses parities and lowers degrees by
`n + 1`. -/
theorem isGradedMap_exclusionHomotopyLinearMap
    (ha : HasDegree a k)
    (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
      (2 * (n + 1) - k))
    (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w) :
    IsGradedMap
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (exclusionHomotopyLinearMap M f c hf hi₀) 1 (-(n + 1)) := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := (isHomogeneous_exclusionHomotopy hf hi₀ hc ha hb M g i m).restrict
    (M := (M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq h)
    hf
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

/-- The exclusion of a variable (Khovanov–Rozansky, Proposition 9) as a homomorphism of graded
factorizations: for a graded factorization `M` over the polynomial ring in the variables `ι`,
the map `m ⊗ e₀ ↦ m mod (x_{i₀} - c)`, `m ⊗ e₁ ↦ 0` from `M ⊗ {a, x_{i₀} - c}`, regarded over
the polynomial ring in the other variables, to the base change of `M` along the substitution
`x_{i₀} ↦ c`. -/
noncomputable def exclusionHom :
    ((M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq
        h).restrict f hf ⟶
      (M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).ofEq
        (substOutside_eq_of_add_mul_eq hf hi₀ h) :=
  ⟨exclusionLinearMap M f c hf, isGradedMap_exclusionLinearMap hf hc M,
    LinearMap.ext fun t => exclusionFun_d M f c hf a ((hi₀ i₀).2 rfl) t⟩

/-- The homotopy inverse of the exclusion of a variable. -/
noncomputable def exclusionInv :
    (M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).ofEq
        (substOutside_eq_of_add_mul_eq hf hi₀ h) ⟶
      ((M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq
        h).restrict f hf :=
  ⟨exclusionSectionLinearMap M f c hf hi₀,
    isGradedMap_exclusionSectionLinearMap hf hi₀ hc M ha hb h,
    LinearMap.ext fun y => (d_exclusionSection M f c hf hi₀ a
      (hasDegree_substOutside_X hf hc) h y).symm⟩

/-- The homotopy inverse of the exclusion of a variable is a section of it. -/
theorem exclusionInv_comp_exclusionHom :
    exclusionInv hf hi₀ hc ha hb h M ≫ exclusionHom hf hi₀ hc ha hb h M = 𝟙 _ :=
  Subtype.ext (LinearMap.ext fun y => exclusionFun_exclusionSection M f c hf hi₀ y)

/-- The exclusion of a variable followed by its homotopy inverse is homotopic to the
identity. -/
theorem homotopic_id_exclusionHom_comp_exclusionInv :
    GradedFactorization.Homotopic (𝟙 _)
      (exclusionHom hf hi₀ hc ha hb h M ≫ exclusionInv hf hi₀ hc ha hb h M) :=
  ⟨exclusionHomotopyLinearMap M f c hf hi₀,
    isGradedMap_exclusionHomotopyLinearMap hf hi₀ hc M ha hb h,
    LinearMap.ext fun t => exclusionHomotopy_d_add M f c hf hi₀ a t⟩

end Exclusion

section Naturality

variable {n : ℕ} {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}
  {f : κ → ι} (hf : Function.Injective f) {i₀ : ι} (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {a : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
  (hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
    (2 * (n + 1) - k))
  (h : w₁ + a * (MvPolynomial.X i₀ - MvPolynomial.rename f c) = MvPolynomial.rename f w)

/-- The exclusion of a variable is natural in the factorization `M`. -/
theorem exclusionHom_naturality {M M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap φ
          (𝟙 (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb))))
        ≫ exclusionHom hf hi₀ hc ha hb h M'
      = exclusionHom hf hi₀ hc ha hb h M
        ≫ (ofEqFunctor (substOutside_eq_of_add_mul_eq hf hi₀ h)).map
          (GradedFactorization.baseChangeMap (substOutside f c)
            (hasDegree_substOutside_X hf hc) φ) := by
  have key : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
      exclusionFun M' f c (TensorProduct.map φ.1 LinearMap.id t)
        = baseChangeLinearMap (substOutside f c) M.basis M'.basis φ.1 (exclusionFun M f c t) :=
    fun t => by
      rw [exclusionFun, koszulComponent_map, exclusionFun, baseChangeLinearMap_coordinates]
  exact Subtype.ext (LinearMap.ext fun t => key t)

/-- **Exclusion of a variable** (Khovanov–Rozansky, Proposition 9).  Let `x_{i₀}` be the only
variable outside the image of `f : κ → ι`, let `c` be a polynomial of degree `2` in the variables
`κ`, and let `M` be a graded factorization over the polynomial ring in the variables `ι` such
that the potential of `M ⊗ {a, x_{i₀} - c}` is a polynomial `w` in the variables `κ`.  Then
`M ⊗ {a, x_{i₀} - c}`, regarded as a graded factorization of `w` over the polynomial ring in
the variables `κ`, is isomorphic in the homotopy category to the base change of `M` along the
substitution `x_{i₀} ↦ c`. -/
noncomputable def exclusionIso (M : GradedFactorization ι n w₁) :
    (toHmfAll κ n w).obj
        (((M.tensor (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)).ofEq
          h).restrict f hf) ≅
      (toHmfAll κ n w).obj
        ((M.baseChange (substOutside f c) (hasDegree_substOutside_X hf hc)).ofEq
          (substOutside_eq_of_add_mul_eq hf hi₀ h)) where
  hom := (toHmfAll κ n w).map (exclusionHom hf hi₀ hc ha hb h M)
  inv := (toHmfAll κ n w).map (exclusionInv hf hi₀ hc ha hb h M)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id, toHmfAll_map_eq_iff]
    exact (homotopic_id_exclusionHom_comp_exclusionInv hf hi₀ hc ha hb h M).symm
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, exclusionInv_comp_exclusionHom,
      CategoryTheory.Functor.map_id]

/-- The exclusion of a variable as a natural isomorphism of functors from the graded
factorizations over the polynomial ring in the variables `ι` to the homotopy category of graded
factorizations over the polynomial ring in the variables `κ`: tensoring with `{a, x_{i₀} - c}`
and restricting the variables is isomorphic to the base change along the substitution
`x_{i₀} ↦ c`. -/
noncomputable def exclusionNatIso :
    tensorRightFunctor w₁ (koszul n a (MvPolynomial.X i₀ - MvPolynomial.rename f c) k ha hb)
        ⋙ ofEqFunctor h ⋙ restrictFunctor f hf n w ⋙ toHmfAll κ n w ≅
      baseChangeFunctor (substOutside f c) (hasDegree_substOutside_X hf hc) n w₁
        ⋙ ofEqFunctor (substOutside_eq_of_add_mul_eq hf hi₀ h) ⋙ toHmfAll κ n w :=
  NatIso.ofComponents (fun M => exclusionIso hf hi₀ hc ha hb h M) fun φ =>
    ((toHmfAll κ n w).map_comp _ _).symm.trans
      ((congrArg (toHmfAll κ n w).map (exclusionHom_naturality hf hi₀ hc ha hb h φ)).trans
        ((toHmfAll κ n w).map_comp _ _))

end Naturality

end MatrixFactorization
