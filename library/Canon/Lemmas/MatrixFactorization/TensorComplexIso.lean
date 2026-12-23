/-
Associativity and commutativity of the tensor product of complexes of graded factorizations.
-/
import Canon.Lemmas.MatrixFactorization.TensorDirectSum
import Mathlib.Algebra.Homology.Additive

/-!
# The tensor product of complexes of graded factorizations up to isomorphism

The tensor product of complexes of graded factorizations is functorial, and it is associative
and commutative up to isomorphisms of complexes: the associator is the associator of the
factorizations on every summand `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`, the braiding is `(-1)^(i j)` times the braiding
of the factorizations on the summand `Xⁱ ⊗ Yʲ`.  The potentials of the two sides are equal but not
identical, so both sides are seen as complexes of factorizations of one potential `w`
(`tensorComplexOfEq`).

## Main definitions

* `MatrixFactorization.tensorComplexMap`, `MatrixFactorization.tensorComplexMapIso`: functoriality.
* `MatrixFactorization.tensorComplexComm`: `X ⊗ Y ≅ Y ⊗ X`.
* `MatrixFactorization.tensorComplexAssoc`: `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

open GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ w₃ : MvPolynomial ι ℚ}

section Summands

variable (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (h : w₁ + w₂ = w)

/-- The tensor product of two complexes of graded factorizations of `w₁` and of `w₂`, seen as a
complex of factorizations of a potential `w` equal to `w₁ + w₂`. -/
noncomputable abbrev tensorComplexOfEq : CochainComplex (GradedFactorization ι n w) ℤ :=
  ((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex X Y)

/-- The inclusion of the summand `Xⁱ ⊗ Yʲ` into the term of degree `k = i + j` of the tensor
product of two complexes. -/
noncomputable def tcι (i j k : ℤ) (hk : i + j = k) :
    (ofEqFunctor h).obj ((X.X i).tensor (Y.X j)) ⟶ (tensorComplexOfEq X Y h).X k :=
  (ofEqFunctor h).map (directSumι (tensorComplexSummand X Y k) ⟨(i, j), hk⟩)

/-- Two homomorphisms out of a term of the tensor product of two complexes are equal when they
agree on every summand `Xⁱ ⊗ Yʲ`. -/
theorem tc_hom_ext {k : ℤ} {Q : GradedFactorization ι n w}
    {f g : (tensorComplexOfEq X Y h).X k ⟶ Q}
    (hfg : ∀ i j (hk : i + j = k), tcι X Y h i j k hk ≫ f = tcι X Y h i j k hk ≫ g) : f = g := by
  subst h
  exact directSum_hom_ext (tensorComplexSummand X Y k) fun p => hfg p.1.1 p.1.2 p.2

/-- The homomorphism out of a term of the tensor product of two complexes with given components
on the summands `Xⁱ ⊗ Yʲ`. -/
noncomputable def tcDesc (k : ℤ) {Q : GradedFactorization ι n w}
    (φ : ∀ i j, i + j = k → ((ofEqFunctor h).obj ((X.X i).tensor (Y.X j)) ⟶ Q)) :
    (tensorComplexOfEq X Y h).X k ⟶ Q :=
  directSumDesc (fun p => (tensorComplexSummand X Y k p).ofEq h) fun p => φ p.1.1 p.1.2 p.2

/-- The homomorphism with given components restricts to each component. -/
@[reassoc]
theorem tcι_desc (k : ℤ) {Q : GradedFactorization ι n w}
    (φ : ∀ i j, i + j = k → ((ofEqFunctor h).obj ((X.X i).tensor (Y.X j)) ⟶ Q)) (i j : ℤ)
    (hk : i + j = k) : tcι X Y h i j k hk ≫ tcDesc X Y h k φ = φ i j hk :=
  directSumι_desc (fun p => (tensorComplexSummand X Y k p).ofEq h)
    (fun p => φ p.1.1 p.1.2 p.2) ⟨(i, j), hk⟩

/-- The differential of the tensor product of two complexes on the summand `Xⁱ ⊗ Yʲ`. -/
@[reassoc]
theorem tcι_d (i j k : ℤ) (hk : i + j = k) :
    tcι X Y h i j k hk ≫ (tensorComplexOfEq X Y h).d k (k + 1)
      = (ofEqFunctor h).map (tensorMap (X.d i (i + 1)) (𝟙 (Y.X j))) ≫
          tcι X Y h (i + 1) j (k + 1) (by omega)
        + (i.negOnePow : ℤ) • ((ofEqFunctor h).map (tensorMap (𝟙 (X.X i)) (Y.d j (j + 1))) ≫
          tcι X Y h i (j + 1) (k + 1) (by omega)) := by
  subst h
  refine Eq.trans ?_ (directSumι_tensorComplexD X Y k i j hk)
  exact congrArg (fun φ => directSumι (tensorComplexSummand X Y k) ⟨(i, j), hk⟩ ≫ φ)
    (tensorComplex_d X Y k)

end Summands

section Functoriality

variable {X X' X'' : CochainComplex (GradedFactorization ι n w₁) ℤ}
  {Y Y' Y'' : CochainComplex (GradedFactorization ι n w₂) ℤ}

/-- The tensor product of two homomorphisms of complexes of graded factorizations in degree `k`:
`f ⊗ g` on every summand `Xⁱ ⊗ Yʲ`. -/
noncomputable def tensorComplexMapF (f : X ⟶ X') (g : Y ⟶ Y') (k : ℤ) :
    tensorComplexX X Y k ⟶ tensorComplexX X' Y' k :=
  directSumDesc (tensorComplexSummand X Y k) fun p =>
    tensorMap (f.f p.1.1) (g.f p.1.2) ≫ directSumι (tensorComplexSummand X' Y' k) p

/-- The tensor product of two homomorphisms of complexes on the summand `Xⁱ ⊗ Yʲ`. -/
theorem directSumι_tensorComplexMapF (f : X ⟶ X') (g : Y ⟶ Y') (k i j : ℤ) (hk : i + j = k) :
    directSumι (tensorComplexSummand X Y k) ⟨(i, j), hk⟩ ≫ tensorComplexMapF f g k
      = tensorMap (f.f i) (g.f j) ≫ directSumι (tensorComplexSummand X' Y' k) ⟨(i, j), hk⟩ :=
  directSumι_desc _ _ _

/-- The tensor product of two homomorphisms of complexes commutes with the differentials. -/
theorem tensorComplexMapF_comm (f : X ⟶ X') (g : Y ⟶ Y') (k : ℤ) :
    tensorComplexMapF f g k ≫ tensorComplexD X' Y' k
      = tensorComplexD X Y k ≫ tensorComplexMapF f g (k + 1) := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only at hij
  rw [← Category.assoc, directSumι_tensorComplexMapF, Category.assoc, directSumι_tensorComplexD,
    ← Category.assoc, directSumι_tensorComplexD, Preadditive.comp_add, Preadditive.add_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
    directSumι_tensorComplexMapF, directSumι_tensorComplexMapF, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← tensorMap_comp, ← tensorMap_comp,
    ← tensorMap_comp, ← tensorMap_comp, Category.comp_id, Category.id_comp, Category.comp_id,
    Category.id_comp, f.comm, g.comm]

/-- The tensor product of two identity homomorphisms of complexes is the identity. -/
theorem tensorComplexMapF_id (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (k : ℤ) :
    tensorComplexMapF (𝟙 X) (𝟙 Y) k = 𝟙 (tensorComplexX X Y k) := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rw [directSumι_tensorComplexMapF, HomologicalComplex.id_f, HomologicalComplex.id_f,
    tensorMap_id, Category.id_comp, Category.comp_id]

/-- The tensor product of homomorphisms of complexes is compatible with composition. -/
theorem tensorComplexMapF_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (k : ℤ) :
    tensorComplexMapF (f ≫ f') (g ≫ g') k
      = tensorComplexMapF f g k ≫ tensorComplexMapF f' g' k := by
  refine directSum_hom_ext _ fun p => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rw [directSumι_tensorComplexMapF, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    tensorMap_comp, ← Category.assoc, directSumι_tensorComplexMapF, Category.assoc,
    Category.assoc, directSumι_tensorComplexMapF]

/-- The tensor product of two homomorphisms of complexes of graded factorizations: `f ⊗ g` on
every summand `Xⁱ ⊗ Yʲ`. -/
noncomputable def tensorComplexMap (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorComplex X Y ⟶ tensorComplex X' Y' where
  f k := tensorComplexMapF f g k
  comm' k k' hk := by
    obtain rfl : k + 1 = k' := hk
    rw [tensorComplex_d, tensorComplex_d]
    exact tensorComplexMapF_comm f g k

/-- The tensor product of two identity homomorphisms of complexes is the identity. -/
theorem tensorComplexMap_id (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) :
    tensorComplexMap (𝟙 X) (𝟙 Y) = 𝟙 (tensorComplex X Y) :=
  HomologicalComplex.hom_ext _ _ fun k => tensorComplexMapF_id X Y k

/-- The tensor product of homomorphisms of complexes is compatible with composition. -/
theorem tensorComplexMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorComplexMap (f ≫ f') (g ≫ g') = tensorComplexMap f g ≫ tensorComplexMap f' g' :=
  HomologicalComplex.hom_ext _ _ fun k => tensorComplexMapF_comp f f' g g' k

/-- The tensor product of two isomorphisms of complexes of graded factorizations. -/
noncomputable def tensorComplexMapIso (e : X ≅ X') (e' : Y ≅ Y') :
    tensorComplex X Y ≅ tensorComplex X' Y' where
  hom := tensorComplexMap e.hom e'.hom
  inv := tensorComplexMap e.inv e'.inv
  hom_inv_id := by rw [← tensorComplexMap_comp, e.hom_inv_id, e'.hom_inv_id, tensorComplexMap_id]
  inv_hom_id := by rw [← tensorComplexMap_comp, e.inv_hom_id, e'.inv_hom_id, tensorComplexMap_id]

end Functoriality

section Braiding

variable (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ) (h : w₁ + w₂ = w) (h' : w₂ + w₁ = w)

/-- The braiding of the tensor product of two complexes of graded factorizations in degree `k`:
on the summand `Xⁱ ⊗ Yʲ` it is `(-1)^(i j)` times the braiding of the factorizations. -/
noncomputable def tensorComplexCommF (k : ℤ) :
    (tensorComplexOfEq X Y h).X k ⟶ (tensorComplexOfEq Y X h').X k :=
  tcDesc X Y h k fun i j hk => ((i * j).negOnePow : ℤ) •
    ((tensorBraiding (X.X i) (Y.X j) h h').hom ≫ tcι Y X h' j i k (by omega))

/-- The braiding of the tensor product of two complexes on the summand `Xⁱ ⊗ Yʲ`. -/
@[reassoc]
theorem tcι_tensorComplexCommF (i j k : ℤ) (hk : i + j = k) :
    tcι X Y h i j k hk ≫ tensorComplexCommF X Y h h' k
      = ((i * j).negOnePow : ℤ) •
        ((tensorBraiding (X.X i) (Y.X j) h h').hom ≫ tcι Y X h' j i k (by omega)) :=
  tcι_desc X Y h k _ i j hk

/-- The braiding of `X ⊗ Y` followed by the braiding of `Y ⊗ X` is the identity. -/
theorem tensorComplexCommF_comp (k : ℤ) :
    tensorComplexCommF X Y h h' k ≫ tensorComplexCommF Y X h' h k = 𝟙 _ := by
  refine tc_hom_ext X Y h fun i j hk => ?_
  rw [tcι_tensorComplexCommF_assoc, Preadditive.zsmul_comp, Category.assoc,
    tcι_tensorComplexCommF, Preadditive.comp_zsmul, smul_smul, ← Category.assoc,
    tensorBraiding_hom_comp_hom, Category.id_comp, Category.comp_id, ← Units.val_mul,
    mul_comm j i, Int.units_mul_self, Units.val_one, one_smul]

/-- The braiding of the tensor product of two complexes commutes with the differentials. -/
theorem tensorComplexCommF_comm (k : ℤ) :
    tensorComplexCommF X Y h h' k ≫ (tensorComplexOfEq Y X h').d k (k + 1)
      = (tensorComplexOfEq X Y h).d k (k + 1) ≫ tensorComplexCommF X Y h h' (k + 1) := by
  refine tc_hom_ext X Y h fun i j hk => ?_
  have e1 : (((i + 1) * j).negOnePow : ℤ) = ((i * j).negOnePow : ℤ) * (j.negOnePow : ℤ) := by
    rw [add_mul, one_mul, Int.negOnePow_add, Units.val_mul]
  have e2 : (i.negOnePow : ℤ) * ((i * (j + 1)).negOnePow : ℤ) = ((i * j).negOnePow : ℤ) := by
    rw [mul_add, mul_one, Int.negOnePow_add, Units.val_mul, mul_comm, mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  rw [tcι_tensorComplexCommF_assoc, tcι_d_assoc]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.assoc, tcι_d, tcι_tensorComplexCommF, smul_add,
    smul_smul, tensorBraiding_hom_naturality_assoc]
  rw [e1, e2]
  exact add_comm _ _

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` of the tensor product of complexes of graded factorizations:
on the summand `Xⁱ ⊗ Yʲ` it is `(-1)^(i j)` times the braiding of the factorizations.  Both sides
are seen as complexes of factorizations of a potential `w` equal to `w₁ + w₂` and to
`w₂ + w₁`. -/
noncomputable def tensorComplexComm : tensorComplexOfEq X Y h ≅ tensorComplexOfEq Y X h' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k => ⟨tensorComplexCommF X Y h h' k, tensorComplexCommF Y X h' h k,
      tensorComplexCommF_comp X Y h h' k, tensorComplexCommF_comp Y X h' h k⟩)
    (fun k k' hk => by
      obtain rfl : k + 1 = k' := hk
      exact tensorComplexCommF_comm X Y h h' k)

end Braiding

section Assoc

variable (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)

/-- The inclusion of the summand `Xᵃ ⊗ Yᵇ` into the term of degree `i = a + b` of `X ⊗ Y`. -/
noncomputable def tcι₀ (a b i : ℤ) (hab : a + b = i) :
    (X.X a).tensor (Y.X b) ⟶ (tensorComplex X Y).X i :=
  directSumι (tensorComplexSummand X Y i) ⟨(a, b), hab⟩

/-- The differential of `X ⊗ Y` on the summand `Xᵃ ⊗ Yᵇ`. -/
theorem tcι₀_d (a b i : ℤ) (hab : a + b = i) :
    tcι₀ X Y a b i hab ≫ (tensorComplex X Y).d i (i + 1)
      = tensorMap (X.d a (a + 1)) (𝟙 (Y.X b)) ≫ tcι₀ X Y (a + 1) b (i + 1) (by omega)
        + (a.negOnePow : ℤ) • (tensorMap (𝟙 (X.X a)) (Y.d b (b + 1)) ≫
          tcι₀ X Y a (b + 1) (i + 1) (by omega)) := by
  rw [tensorComplex_d]
  exact directSumι_tensorComplexD X Y i a b hab

/-- Two homomorphisms out of `(X ⊗ Y)ⁱ ⊗ N` are equal when they agree on every
`(Xᵃ ⊗ Yᵇ) ⊗ N`. -/
theorem tc_tensor_hom_ext_left {i : ℤ} {N : GradedFactorization ι n w₃}
    {Q : GradedFactorization ι n w} (h : w₁ + w₂ + w₃ = w)
    {f g : (ofEqFunctor h).obj (((tensorComplex X Y).X i).tensor N) ⟶ Q}
    (hfg : ∀ a b (hab : a + b = i),
      (ofEqFunctor h).map (tensorMap (tcι₀ X Y a b i hab) (𝟙 N)) ≫ f
        = (ofEqFunctor h).map (tensorMap (tcι₀ X Y a b i hab) (𝟙 N)) ≫ g) : f = g := by
  subst h
  exact tensor_directSum_hom_ext_left (F := tensorComplexSummand X Y i)
    fun p => hfg p.1.1 p.1.2 p.2

/-- The homomorphism out of `(X ⊗ Y)ⁱ ⊗ N` with given restrictions to the
`(Xᵃ ⊗ Yᵇ) ⊗ N`. -/
noncomputable def tcTensorDescLeft (i : ℤ) (N : GradedFactorization ι n w₃)
    (h : w₁ + w₂ + w₃ = w) {Q : GradedFactorization ι n w}
    (φ : ∀ a b, a + b = i → ((ofEqFunctor h).obj (((X.X a).tensor (Y.X b)).tensor N) ⟶ Q)) :
    (ofEqFunctor h).obj (((tensorComplex X Y).X i).tensor N) ⟶ Q :=
  (ofEqFunctor h).map (tensorDirectSumLeft (tensorComplexSummand X Y i) N).hom ≫
    directSumDesc (fun p => (ofEqFunctor h).obj ((tensorComplexSummand X Y i p).tensor N))
      fun p => φ p.1.1 p.1.2 p.2

/-- The homomorphism out of `(X ⊗ Y)ⁱ ⊗ N` with given restrictions restricts to each of
them. -/
@[reassoc]
theorem tcι₀_tcTensorDescLeft (i : ℤ) (N : GradedFactorization ι n w₃)
    (h : w₁ + w₂ + w₃ = w) {Q : GradedFactorization ι n w}
    (φ : ∀ a b, a + b = i → ((ofEqFunctor h).obj (((X.X a).tensor (Y.X b)).tensor N) ⟶ Q))
    (a b : ℤ) (hab : a + b = i) :
    (ofEqFunctor h).map (tensorMap (tcι₀ X Y a b i hab) (𝟙 N)) ≫ tcTensorDescLeft X Y i N h φ
      = φ a b hab := by
  subst h
  exact tensorMap_directSumι_comp_tensorDirectSumLeft_hom_desc (tensorComplexSummand X Y i) N
    (fun p => φ p.1.1 p.1.2 p.2) ⟨(a, b), hab⟩

/-- Two homomorphisms out of `M ⊗ (X ⊗ Y)ⁱ` are equal when they agree on every
`M ⊗ (Xᵃ ⊗ Yᵇ)`. -/
theorem tc_tensor_hom_ext_right {i : ℤ} {M : GradedFactorization ι n w₃}
    {Q : GradedFactorization ι n w} (h : w₃ + (w₁ + w₂) = w)
    {f g : (ofEqFunctor h).obj (M.tensor ((tensorComplex X Y).X i)) ⟶ Q}
    (hfg : ∀ a b (hab : a + b = i),
      (ofEqFunctor h).map (tensorMap (𝟙 M) (tcι₀ X Y a b i hab)) ≫ f
        = (ofEqFunctor h).map (tensorMap (𝟙 M) (tcι₀ X Y a b i hab)) ≫ g) : f = g := by
  subst h
  exact tensor_directSum_hom_ext_right (F := tensorComplexSummand X Y i)
    fun p => hfg p.1.1 p.1.2 p.2

/-- The homomorphism out of `M ⊗ (X ⊗ Y)ⁱ` with given restrictions to the
`M ⊗ (Xᵃ ⊗ Yᵇ)`. -/
noncomputable def tcTensorDescRight (M : GradedFactorization ι n w₃) (i : ℤ)
    (h : w₃ + (w₁ + w₂) = w) {Q : GradedFactorization ι n w}
    (φ : ∀ a b, a + b = i → ((ofEqFunctor h).obj (M.tensor ((X.X a).tensor (Y.X b))) ⟶ Q)) :
    (ofEqFunctor h).obj (M.tensor ((tensorComplex X Y).X i)) ⟶ Q :=
  (ofEqFunctor h).map (tensorDirectSumRight M (tensorComplexSummand X Y i)).hom ≫
    directSumDesc (fun p => (ofEqFunctor h).obj (M.tensor (tensorComplexSummand X Y i p)))
      fun p => φ p.1.1 p.1.2 p.2

/-- The homomorphism out of `M ⊗ (X ⊗ Y)ⁱ` with given restrictions restricts to each of
them. -/
@[reassoc]
theorem tcι₀_tcTensorDescRight (M : GradedFactorization ι n w₃) (i : ℤ)
    (h : w₃ + (w₁ + w₂) = w) {Q : GradedFactorization ι n w}
    (φ : ∀ a b, a + b = i → ((ofEqFunctor h).obj (M.tensor ((X.X a).tensor (Y.X b))) ⟶ Q))
    (a b : ℤ) (hab : a + b = i) :
    (ofEqFunctor h).map (tensorMap (𝟙 M) (tcι₀ X Y a b i hab)) ≫ tcTensorDescRight X Y M i h φ
      = φ a b hab := by
  subst h
  exact tensorMap_directSumι_comp_tensorDirectSumRight_hom_desc M (tensorComplexSummand X Y i)
    (fun p => φ p.1.1 p.1.2 p.2) ⟨(a, b), hab⟩

end Assoc

section AssocTriple

variable (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
  (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)
  (Z : CochainComplex (GradedFactorization ι n w₃) ℤ)
  (h : w₁ + w₂ + w₃ = w) (h' : w₁ + (w₂ + w₃) = w)

/-- The inclusion of `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ` into the term of degree `k = a + b + c` of
`(X ⊗ Y) ⊗ Z`. -/
noncomputable def tcιL (a b c k : ℤ) (hk : a + b + c = k) :
    (ofEqFunctor h).obj (((X.X a).tensor (Y.X b)).tensor (Z.X c)) ⟶
      (tensorComplexOfEq (tensorComplex X Y) Z h).X k :=
  (ofEqFunctor h).map (tensorMap (tcι₀ X Y a b (a + b) rfl) (𝟙 (Z.X c))) ≫
    tcι (tensorComplex X Y) Z h (a + b) c k hk

/-- The inclusion of `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ` through `(X ⊗ Y)ⁱ ⊗ Zᶜ` for `i = a + b`. -/
theorem tcιL_eq (a b c i k : ℤ) (hab : a + b = i) (hk : i + c = k) :
    (ofEqFunctor h).map (tensorMap (tcι₀ X Y a b i hab) (𝟙 (Z.X c))) ≫
        tcι (tensorComplex X Y) Z h i c k hk
      = tcιL X Y Z h a b c k (by omega) := by
  subst hab
  rfl

/-- Two homomorphisms out of a term of `(X ⊗ Y) ⊗ Z` are equal when they agree on every
`(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`. -/
theorem tcL_hom_ext {k : ℤ} {Q : GradedFactorization ι n w}
    {f g : (tensorComplexOfEq (tensorComplex X Y) Z h).X k ⟶ Q}
    (hfg : ∀ a b c (hk : a + b + c = k),
      tcιL X Y Z h a b c k hk ≫ f = tcιL X Y Z h a b c k hk ≫ g) : f = g := by
  refine tc_hom_ext (tensorComplex X Y) Z h fun i c hk => ?_
  refine tc_tensor_hom_ext_left X Y h fun a b hab => ?_
  rw [← Category.assoc, ← Category.assoc, tcιL_eq]
  exact hfg a b c _

/-- The differential of `(X ⊗ Y) ⊗ Z` on the summand `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`. -/
@[reassoc]
theorem tcιL_d (a b c k : ℤ) (hk : a + b + c = k) :
    tcιL X Y Z h a b c k hk ≫ (tensorComplexOfEq (tensorComplex X Y) Z h).d k (k + 1)
      = (ofEqFunctor h).map (tensorMap (tensorMap (X.d a (a + 1)) (𝟙 (Y.X b))) (𝟙 (Z.X c))) ≫
          tcιL X Y Z h (a + 1) b c (k + 1) (by omega)
        + (a.negOnePow : ℤ) •
          ((ofEqFunctor h).map (tensorMap (tensorMap (𝟙 (X.X a)) (Y.d b (b + 1))) (𝟙 (Z.X c))) ≫
            tcιL X Y Z h a (b + 1) c (k + 1) (by omega))
        + ((a + b).negOnePow : ℤ) •
          ((ofEqFunctor h).map
              (tensorMap (tensorMap (𝟙 (X.X a)) (𝟙 (Y.X b))) (Z.d c (c + 1))) ≫
            tcιL X Y Z h a b (c + 1) (k + 1) (by omega)) := by
  rw [tcιL, Category.assoc, tcι_d, Preadditive.comp_add, Preadditive.comp_zsmul,
    ← Category.assoc, ← Functor.map_comp, ← tensorMap_comp_id, tcι₀_d, tensorMap_add_left,
    tensorMap_zsmul_left, tensorMap_comp_id, tensorMap_comp_id, Functor.map_add,
    Functor.map_zsmul, Functor.map_comp, Functor.map_comp, Preadditive.add_comp,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, tcιL_eq, tcιL_eq]
  congr 2
  rw [tensorMap_id, ← Category.assoc, ← Functor.map_comp, tensorMap_id_right_comp_id_left,
    Functor.map_comp, Category.assoc, tcιL_eq]

/-- The inclusion of `Xᵃ ⊗ (Yᵇ ⊗ Zᶜ)` into the term of degree `k = a + b + c` of
`X ⊗ (Y ⊗ Z)`. -/
noncomputable def tcιR (a b c k : ℤ) (hk : a + b + c = k) :
    (ofEqFunctor h').obj ((X.X a).tensor ((Y.X b).tensor (Z.X c))) ⟶
      (tensorComplexOfEq X (tensorComplex Y Z) h').X k :=
  (ofEqFunctor h').map (tensorMap (𝟙 (X.X a)) (tcι₀ Y Z b c (b + c) rfl)) ≫
    tcι X (tensorComplex Y Z) h' a (b + c) k (by omega)

/-- The inclusion of `Xᵃ ⊗ (Yᵇ ⊗ Zᶜ)` through `Xᵃ ⊗ (Y ⊗ Z)ᵐ` for `m = b + c`. -/
theorem tcιR_eq (a b c m k : ℤ) (hbc : b + c = m) (hk : a + m = k) :
    (ofEqFunctor h').map (tensorMap (𝟙 (X.X a)) (tcι₀ Y Z b c m hbc)) ≫
        tcι X (tensorComplex Y Z) h' a m k hk
      = tcιR X Y Z h' a b c k (by omega) := by
  subst hbc
  rfl

/-- Two homomorphisms out of a term of `X ⊗ (Y ⊗ Z)` are equal when they agree on every
`Xᵃ ⊗ (Yᵇ ⊗ Zᶜ)`. -/
theorem tcR_hom_ext {k : ℤ} {Q : GradedFactorization ι n w}
    {f g : (tensorComplexOfEq X (tensorComplex Y Z) h').X k ⟶ Q}
    (hfg : ∀ a b c (hk : a + b + c = k),
      tcιR X Y Z h' a b c k hk ≫ f = tcιR X Y Z h' a b c k hk ≫ g) : f = g := by
  refine tc_hom_ext X (tensorComplex Y Z) h' fun a m hk => ?_
  refine tc_tensor_hom_ext_right Y Z h' fun b c hbc => ?_
  rw [← Category.assoc, ← Category.assoc, tcιR_eq]
  exact hfg a b c _

/-- The differential of `X ⊗ (Y ⊗ Z)` on the summand `Xᵃ ⊗ (Yᵇ ⊗ Zᶜ)`. -/
@[reassoc]
theorem tcιR_d (a b c k : ℤ) (hk : a + b + c = k) :
    tcιR X Y Z h' a b c k hk ≫ (tensorComplexOfEq X (tensorComplex Y Z) h').d k (k + 1)
      = (ofEqFunctor h').map (tensorMap (X.d a (a + 1)) (𝟙 ((Y.X b).tensor (Z.X c)))) ≫
          tcιR X Y Z h' (a + 1) b c (k + 1) (by omega)
        + (a.negOnePow : ℤ) •
          ((ofEqFunctor h').map (tensorMap (𝟙 (X.X a)) (tensorMap (Y.d b (b + 1)) (𝟙 (Z.X c)))) ≫
            tcιR X Y Z h' a (b + 1) c (k + 1) (by omega))
        + ((a + b).negOnePow : ℤ) •
          ((ofEqFunctor h').map (tensorMap (𝟙 (X.X a)) (tensorMap (𝟙 (Y.X b)) (Z.d c (c + 1)))) ≫
            tcιR X Y Z h' a b (c + 1) (k + 1) (by omega)) := by
  rw [tcιR, Category.assoc, tcι_d, Preadditive.comp_add, Preadditive.comp_zsmul,
    ← Category.assoc, ← Functor.map_comp, ← tensorMap_id_right_comp_id_left, Functor.map_comp,
    Category.assoc, tcιR_eq, ← Category.assoc (f := (ofEqFunctor h').map _),
    ← Functor.map_comp, ← tensorMap_id_comp, tcι₀_d, tensorMap_add_right,
    tensorMap_zsmul_right, tensorMap_id_comp, tensorMap_id_comp, Functor.map_add,
    Functor.map_zsmul, Functor.map_comp, Functor.map_comp, Preadditive.add_comp,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, tcιR_eq, tcιR_eq, smul_add,
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact (add_assoc _ _ _).symm

/-- The associator of the tensor product of three complexes of graded factorizations in degree
`k`: the associator of the factorizations on every summand `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`. -/
noncomputable def tensorComplexAssocF (k : ℤ) :
    (tensorComplexOfEq (tensorComplex X Y) Z h).X k ⟶
      (tensorComplexOfEq X (tensorComplex Y Z) h').X k :=
  tcDesc (tensorComplex X Y) Z h k fun i c _ => tcTensorDescLeft X Y i (Z.X c) h fun a b _ =>
    (tensorAssoc (X.X a) (Y.X b) (Z.X c) h h').hom ≫ tcιR X Y Z h' a b c k (by omega)

/-- The associator on the summand `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`. -/
@[reassoc]
theorem tcιL_tensorComplexAssocF (a b c k : ℤ) (hk : a + b + c = k) :
    tcιL X Y Z h a b c k hk ≫ tensorComplexAssocF X Y Z h h' k
      = (tensorAssoc (X.X a) (Y.X b) (Z.X c) h h').hom ≫ tcιR X Y Z h' a b c k hk := by
  rw [tcιL, Category.assoc, tensorComplexAssocF, tcι_desc, tcι₀_tcTensorDescLeft]

/-- The inverse of the associator of the tensor product of three complexes in degree `k`. -/
noncomputable def tensorComplexAssocInvF (k : ℤ) :
    (tensorComplexOfEq X (tensorComplex Y Z) h').X k ⟶
      (tensorComplexOfEq (tensorComplex X Y) Z h).X k :=
  tcDesc X (tensorComplex Y Z) h' k fun a m _ => tcTensorDescRight Y Z (X.X a) m h' fun b c _ =>
    (tensorAssoc (X.X a) (Y.X b) (Z.X c) h h').inv ≫ tcιL X Y Z h a b c k (by omega)

/-- The inverse of the associator on the summand `Xᵃ ⊗ (Yᵇ ⊗ Zᶜ)`. -/
@[reassoc]
theorem tcιR_tensorComplexAssocInvF (a b c k : ℤ) (hk : a + b + c = k) :
    tcιR X Y Z h' a b c k hk ≫ tensorComplexAssocInvF X Y Z h h' k
      = (tensorAssoc (X.X a) (Y.X b) (Z.X c) h h').inv ≫ tcιL X Y Z h a b c k hk := by
  rw [tcιR, Category.assoc, tensorComplexAssocInvF, tcι_desc, tcι₀_tcTensorDescRight]

/-- The associator followed by its inverse is the identity. -/
theorem tensorComplexAssocF_comp_inv (k : ℤ) :
    tensorComplexAssocF X Y Z h h' k ≫ tensorComplexAssocInvF X Y Z h h' k = 𝟙 _ := by
  refine tcL_hom_ext X Y Z h fun a b c hk => ?_
  rw [tcιL_tensorComplexAssocF_assoc, tcιR_tensorComplexAssocInvF, Iso.hom_inv_id_assoc,
    Category.comp_id]

/-- The inverse of the associator followed by the associator is the identity. -/
theorem tensorComplexAssocInvF_comp (k : ℤ) :
    tensorComplexAssocInvF X Y Z h h' k ≫ tensorComplexAssocF X Y Z h h' k = 𝟙 _ := by
  refine tcR_hom_ext X Y Z h' fun a b c hk => ?_
  rw [tcιR_tensorComplexAssocInvF_assoc, tcιL_tensorComplexAssocF, Iso.inv_hom_id_assoc,
    Category.comp_id]

/-- The associator commutes with the differentials. -/
theorem tensorComplexAssocF_comm (k : ℤ) :
    tensorComplexAssocF X Y Z h h' k ≫ (tensorComplexOfEq X (tensorComplex Y Z) h').d k (k + 1)
      = (tensorComplexOfEq (tensorComplex X Y) Z h).d k (k + 1) ≫
        tensorComplexAssocF X Y Z h h' (k + 1) := by
  refine tcL_hom_ext X Y Z h fun a b c hk => ?_
  rw [tcιL_tensorComplexAssocF_assoc, tcιR_d, tcιL_d_assoc]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.assoc, tcιL_tensorComplexAssocF,
    tensorAssoc_hom_naturality_assoc]
  rw [tensorMap_id]

/-- The associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` of the tensor product of complexes of graded
factorizations: the associator of the factorizations on every summand `(Xᵃ ⊗ Yᵇ) ⊗ Zᶜ`.  Both
sides are seen as complexes of factorizations of a potential `w` equal to `w₁ + w₂ + w₃` and to
`w₁ + (w₂ + w₃)`. -/
noncomputable def tensorComplexAssoc :
    tensorComplexOfEq (tensorComplex X Y) Z h ≅ tensorComplexOfEq X (tensorComplex Y Z) h' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k => ⟨tensorComplexAssocF X Y Z h h' k, tensorComplexAssocInvF X Y Z h h' k,
      tensorComplexAssocF_comp_inv X Y Z h h' k, tensorComplexAssocInvF_comp X Y Z h h' k⟩)
    (fun k k' hk => by
      obtain rfl : k + 1 = k' := hk
      exact tensorComplexAssocF_comm X Y Z h h' k)

end AssocTriple

end MatrixFactorization
