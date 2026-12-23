import Canon.Algebra.Homology.MatrixFactorization.Basic
import Canon.Lemmas.MatrixFactorization.MatrixForm

/-!
# The module form of a factorization given by a matrix

Graded factorizations of finite rank over `ℚ[x_i : i ∈ ι]`, every variable of degree `2`, occur in
two forms: a `GradedFactorization` has a matrix of homogeneous polynomials, and a
`MatrixFactorization.GradedFactorization` has a free module with a homogeneous basis and an
endomorphism. This file passes from the first form to the second.

## Main results

* `GradedFactorization.toModule`: the module form of a factorization given by a matrix.
* `GradedFactorization.toModuleFunctor`: the module form as a fully faithful functor.
* `GradedFactorization.exists_toModule_iso`: every factorization of finite rank is such a module
  form.
* `GradedFactorization.toModuleTensorIso`: the module form of `M ⊗ N` is the tensor product of the
  module forms of `M` and `N`.
* `GradedFactorization.toModule_rankOne`: the module form of `R --a--> R{k} --b--> R` is the Koszul
  factorization of `a` and `b`.
-/

open MvPolynomial MatrixFactorization CategoryTheory

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w' : MvPolynomial ι ℚ}

/-- The module form of a factorization given by a matrix `d`: the free module of the functions on
the index set, with the standard basis and the endomorphism with the matrix `d`. -/
noncomputable def toModule
    (M : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w) :
    MatrixFactorization.GradedFactorization ι n w where
  carrier := M.ι → MvPolynomial ι ℚ
  Gen := M.ι
  basis := Pi.basisFun _ _
  parity := M.parity
  deg := M.deg
  d := Matrix.toLin' M.d
  d_graded := (isGradedMap_matrix_iff _ _ _ _ _ _ _).2 fun g h =>
    ⟨M.d_odd h g, by
      have e := M.d_mem h g
      rwa [show M.deg g - M.deg h + ((n : ℤ) + 1) = M.deg g + (n + 1) - M.deg h by ring] at e⟩
  d_sq m := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, M.d_mul_d, Matrix.toLin'_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec]

variable (M : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w)
  (N : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w')

/-- The basis of the module form is finite. -/
instance : Fintype M.toModule.Gen :=
  M.fintype

/-- The basis elements of the module form have decidable equality. -/
instance : DecidableEq M.toModule.Gen :=
  M.decEq

/-- The matrix of the differential of the module form is the given matrix. -/
theorem toMatrix_toModule_d :
    LinearMap.toMatrix M.toModule.basis M.toModule.basis M.toModule.d = M.d :=
  LinearMap.toMatrix'_toLin' _

/-- The matrix of the differential of the tensor product of the module forms is the matrix of the
tensor product. -/
theorem toMatrix_tensor_toModule_d :
    LinearMap.toMatrix (M.toModule.basis.tensorProduct N.toModule.basis)
      (M.toModule.basis.tensorProduct N.toModule.basis) (M.toModule.tensor N.toModule).d =
        (M.tensor N).d := by
  refine (MatrixFactorization.GradedFactorization.toMatrix_tensor_d M.toModule N.toModule).trans ?_
  rw [toMatrix_toModule_d, toMatrix_toModule_d]
  refine congrArg₂ (· + ·) rfl (congrArg (fun A => Matrix.kroneckerMap (· * ·) A N.d) ?_)
  refine congrArg Matrix.diagonal (funext fun g => ?_)
  change ((paritySign (M.parity g) : ℤ) : MvPolynomial ι ℚ) = if M.parity g = 0 then 1 else -1
  rw [paritySign]
  split_ifs <;> simp

/-- The module form of the tensor product of two factorizations given by matrices is the tensor
product of their module forms: the basis element `(i, j)` corresponds to the tensor `e_i ⊗ e_j`. -/
noncomputable def toModuleTensorIso : (M.tensor N).toModule ≅ M.toModule.tensor N.toModule := by
  have h (i j : M.ι × N.ι) : HasDegree ((1 : Matrix (M.ι × N.ι) (M.ι × N.ι) (MvPolynomial ι ℚ)) i j)
      ((M.tensor N).deg j - (M.tensor N).deg i) := by
    by_cases e : i = j
    · subst e
      rw [Matrix.one_apply_eq, sub_self]
      exact HasDegree.one
    · rw [Matrix.one_apply_ne e]
      exact HasDegree.zero _
  have h' (i j : M.ι × N.ι) (e : (M.tensor N).parity i ≠ (M.tensor N).parity j) :
      (1 : Matrix (M.ι × N.ι) (M.ι × N.ι) (MvPolynomial ι ℚ)) i j = 0 :=
    Matrix.one_apply_ne fun k => e (k ▸ rfl)
  let _ : Fintype (M.toModule.tensor N.toModule).Gen := inferInstanceAs (Fintype (M.ι × N.ι))
  let _ : DecidableEq (M.toModule.tensor N.toModule).Gen :=
    inferInstanceAs (DecidableEq (M.ι × N.ι))
  exact MatrixFactorization.GradedFactorization.isoOfBasisMatrix
    (M := (M.tensor N).toModule) (N := M.toModule.tensor N.toModule)
    (1 : Matrix (M.ι × N.ι) (M.ι × N.ι) (MvPolynomial ι ℚ))
    (1 : Matrix (M.ι × N.ι) (M.ι × N.ι) (MvPolynomial ι ℚ)) (Matrix.one_mul _) (Matrix.one_mul _)
    (fun g k => ⟨h' k g, h k g⟩) (fun g k => ⟨h' k g, h k g⟩)
    ((Matrix.one_mul _).trans ((toMatrix_toModule_d (M.tensor N)).trans
      ((toMatrix_tensor_toModule_d M N).symm.trans (Matrix.mul_one _).symm)))

/-- The module form of the factorization `R --a--> R{n + 1 - k} --b--> R` given by its matrix is the
Koszul factorization of `a` and `b`. -/
theorem toModule_rankOne (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    (GradedFactorization.rankOne (𝒜 := weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ))
      (δ := n + 1) a b (n + 1 - k) (by rwa [sub_sub_cancel])
      (by rwa [show (n + 1 - k + (n + 1) : ℤ) = 2 * (n + 1) - k by ring])).toModule =
        MatrixFactorization.koszul n a b k ha hb := by
  have hp : (![0, 1] : Fin 2 → ZMod 2) = fun g => if g = 0 then 0 else 1 := by
    funext g
    fin_cases g <;> rfl
  have hd : (![0, n + 1 - k] : Fin 2 → ℤ) = fun g => if g = 0 then 0 else n + 1 - k := by
    funext g
    fin_cases g <;> rfl
  unfold toModule MatrixFactorization.koszul
  congr 1

/-- Every graded factorization of finite rank is the module form of one given by a matrix. -/
theorem exists_toModule_iso (P : MatrixFactorization.GradedFactorization ι n w) [Finite P.Gen] :
    ∃ M : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w,
      Nonempty (M.toModule ≅ P) := by
  classical
  have := Fintype.ofFinite P.Gen
  have e : ∀ h g, LinearMap.toMatrix P.basis P.basis P.d h g = P.basis.repr (P.d (P.basis g)) h :=
    fun h g => LinearMap.toMatrix_apply _ _ _ _ _
  let M : GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w :=
    { ι := P.Gen
      parity := P.parity
      deg := P.deg
      d := LinearMap.toMatrix P.basis P.basis P.d
      d_odd := fun h g hne => (e h g).trans ((P.d_graded g h).1 hne)
      d_mul_d := by
        rw [← LinearMap.toMatrix_comp, show P.d ∘ₗ P.d = w • LinearMap.id from
          LinearMap.ext P.d_sq, map_smul, LinearMap.toMatrix_id]
      d_mem := fun h g => by
        have := (P.d_graded g h).2
        rw [← e, show P.deg g + (n + 1 : ℤ) - P.deg h = P.deg g - P.deg h + (n + 1) by ring]
          at this
        exact this }
  have h (i j : P.Gen) : HasDegree ((1 : Matrix P.Gen P.Gen (MvPolynomial ι ℚ)) i j)
      (P.deg j - P.deg i) := by
    by_cases e : i = j
    · subst e
      rw [Matrix.one_apply_eq, sub_self]
      exact HasDegree.one
    · rw [Matrix.one_apply_ne e]
      exact HasDegree.zero _
  have h' (i j : P.Gen) (e : P.parity i ≠ P.parity j) :
      (1 : Matrix P.Gen P.Gen (MvPolynomial ι ℚ)) i j = 0 :=
    Matrix.one_apply_ne fun k => e (k ▸ rfl)
  exact ⟨M, ⟨MatrixFactorization.GradedFactorization.isoOfBasisMatrix (M := M.toModule) (N := P)
    (1 : Matrix P.Gen P.Gen (MvPolynomial ι ℚ)) (1 : Matrix P.Gen P.Gen (MvPolynomial ι ℚ))
    (Matrix.one_mul _) (Matrix.one_mul _) (fun g k => ⟨h' k g, h k g⟩)
    (fun g k => ⟨h' k g, h k g⟩)
    ((Matrix.one_mul _).trans ((toMatrix_toModule_d M).trans (Matrix.mul_one _).symm))⟩⟩

/-- Passing to the module form is functorial: the homomorphism with the matrix `F` goes to the
linear map with this matrix. -/
noncomputable def toModuleFunctor (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    GradedFactorization (weightedHomogeneousSubmodule ℚ fun _ : ι => (2 : ℤ)) (n + 1) w ⥤
      MatrixFactorization.GradedFactorization ι n w where
  obj M := M.toModule
  map {M N} f := ⟨Matrix.toLin' f.1, (isGradedMap_matrix_iff _ _ _ _ _ _ _).2 fun g h =>
    ⟨(f.2.1 h g).1, by
      have e := (f.2.1 h g).2
      rwa [show M.deg g - N.deg h + 0 = M.deg g + 0 - N.deg h by ring] at e⟩, by
    change Matrix.toLin' f.1 ∘ₗ Matrix.toLin' M.d = Matrix.toLin' N.d ∘ₗ Matrix.toLin' f.1
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' f.2.2.symm⟩
  map_id M := Subtype.ext Matrix.toLin'_one
  map_comp f g := Subtype.ext (Matrix.toLin'_mul g.1 f.1)

/-- Different matrices give different homomorphisms of the module forms. -/
instance (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) : (toModuleFunctor ι n w).Faithful :=
  ⟨fun h => Subtype.ext (Matrix.toLin'.injective (congrArg Subtype.val h))⟩

/-- Every homomorphism of the module forms is given by a homomorphism of the factorizations. -/
instance (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) : (toModuleFunctor ι n w).Full := by
  refine ⟨fun {M N} f => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix N.ι M.ι (MvPolynomial ι ℚ), Matrix.toLin' F = f.1 :=
    ⟨_, Matrix.toLin'_toMatrix' _⟩
  have h := f.2
  rw [← hF] at h
  have h₁ := (isGradedMap_matrix_iff M.parity M.deg N.parity N.deg F 0 0).1 h.1
  have h₂ : Matrix.toLin' F ∘ₗ Matrix.toLin' M.d = Matrix.toLin' N.d ∘ₗ Matrix.toLin' F := h.2
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul] at h₂
  exact ⟨⟨F, fun i j => ⟨(h₁ j i).1, by
    have e := (h₁ j i).2
    rwa [show M.deg j + 0 - N.deg i = M.deg j - N.deg i + 0 by ring] at e⟩,
    (Matrix.toLin'.injective h₂).symm⟩, Subtype.ext hF⟩

end GradedFactorization
