/-
Tests for the sub-bicategory of finite-dimensional algebras and bimodules: matrices as an object,
polynomials excluded, every finite-dimensional bimodule and every map of bimodules present, the
composition and structure cells on pure tensors and as in the bicategory of all algebras, the
bimodules of homomorphisms, the matrices of dimensions over products of the field, and the tensor
product over the field.
-/
import Canon.Morita.FinDim
import Canon.Morita.HomBimodule
import Canon.Morita.Monoidal
import Canon.Lemmas.Morita.FinDim
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.TensorHom
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace Morita.FinAlg.Sanity

open CategoryTheory Bicategory MulOpposite

universe u

variable {k : Type u} [Field k]

/-- A noncommutative finite-dimensional algebra is an object. -/
theorem exists_matrix :
    ∃ A : FinAlg ℚ, Nonempty (A.toAlg2.carrier ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨⟨Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)⟩, ⟨AlgEquiv.refl⟩⟩

/-- An algebra with a nilpotent element other than zero is an object: the dual numbers. -/
theorem exists_nilpotent :
    ∃ (A : FinAlg ℚ) (a : A.toAlg2.carrier), a ≠ 0 ∧ a * a = 0 :=
  ⟨{ toAlg2 := Alg2.of ℚ (DualNumber ℚ)
     finite := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ)) },
    DualNumber.eps, fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h), DualNumber.eps_mul_eps⟩

/-- A product of finitely many copies of the field is an object. -/
theorem exists_pi (n : ℕ) :
    ∃ A : FinAlg ℚ, Nonempty (A.toAlg2.carrier ≃ₐ[ℚ] (Fin n → ℚ)) :=
  ⟨⟨Alg2.of ℚ (Fin n → ℚ)⟩, ⟨AlgEquiv.refl⟩⟩

/-- The field and the algebra of two by two matrices are equivalent objects, by the bimodules of
rows and of columns. -/
theorem exists_matrix_equivalence :
    ∃ (M : unit ℚ ⟶ ⟨Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)⟩)
      (N : (⟨Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)⟩ : FinAlg ℚ) ⟶ unit ℚ),
      Nonempty (M ≫ N ≅ 𝟙 _) ∧ Nonempty (N ≫ M ≅ 𝟙 _) :=
  ⟨⟨BimoduleCat.of (Bimodule.row ℚ (Fin 2)), Module.Finite.pi⟩,
    ⟨BimoduleCat.of (Bimodule.column ℚ (Fin 2)), Module.Finite.pi⟩,
    ⟨ObjectProperty.isoMk _ (Context.matrixCounit ℚ (Fin 2))⟩,
    ⟨ObjectProperty.isoMk _ (Context.matrixUnitInv ℚ (Fin 2))⟩⟩

/-- The algebra of polynomials is not an object. -/
theorem not_exists_polynomial :
    ¬ ∃ A : FinAlg ℚ, Nonempty (A.toAlg2.carrier ≃ₗ[ℚ] Polynomial ℚ) := by
  rintro ⟨A, ⟨e⟩⟩
  have : Module.Finite ℚ (Polynomial ℚ) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Polynomial.basisMonomials ℚ))

/-- The 1-morphisms are exactly the bimodules of finite dimension. -/
theorem exists_hom_iff (A B : FinAlg k) (M : BimoduleCat k A.toAlg2.carrier B.toAlg2.carrier) :
    (∃ N : A ⟶ B, N.obj = M) ↔ Module.Finite k M.carrier :=
  ⟨by rintro ⟨N, rfl⟩; exact N.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- No 1-morphism has the space of finitely supported sequences as its vector space. -/
theorem not_exists_hom_finsupp (A B : FinAlg k) :
    ¬ ∃ M : A ⟶ B, Nonempty (M.obj.carrier ≃ₗ[k] (ℕ →₀ k)) := by
  rintro ⟨M, ⟨e⟩⟩
  have : Module.Finite k M.obj.carrier := M.property
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k)))

/-- The 2-morphisms are all the maps of bimodules. -/
theorem bijective_hom {A B : FinAlg k} (M N : A ⟶ B) :
    Function.Bijective (fun f : M ⟶ N => f.hom) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- The composite is balanced over the middle algebra, the first bimodule on the left. -/
theorem comp_tmul {A B C : FinAlg k} (M : A ⟶ B) (N : B ⟶ C) (b : B.toAlg2.carrier)
    (m : M.obj.carrier) (n : N.obj.carrier) :
    Bimodule.tmul M.obj.str N.obj.str (M.obj.str.rsmul (op b) m) n =
      (Bimodule.tmul M.obj.str N.obj.str m (N.obj.str.lsmul b n) : (M ≫ N).obj.carrier) :=
  Bimodule.tmul_rsmul b m n

/-- The whiskerings act on pure tensors through the whiskered map. -/
theorem whisker_tmul {A B C : FinAlg k} {M M' : A ⟶ B} {N N' : B ⟶ C} (f : M ⟶ M')
    (g : N ⟶ N') (m : M.obj.carrier) (n : N.obj.carrier) :
    (M ◁ g).hom (Bimodule.tmul M.obj.str N.obj.str m n) =
        Bimodule.tmul M.obj.str N'.obj.str m (g.hom n) ∧
      (f ▷ N).hom (Bimodule.tmul M.obj.str N.obj.str m n) =
        Bimodule.tmul M'.obj.str N.obj.str (f.hom m) n :=
  ⟨rfl, rfl⟩

/-- The unitors multiply by the element of the algebra, the associator moves the brackets. -/
theorem structure_tmul {A B C D : FinAlg k} (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D)
    (a : A.toAlg2.carrier) (b : B.toAlg2.carrier) (m : M.obj.carrier) (n : N.obj.carrier)
    (p : P.obj.carrier) :
    (λ_ M).hom.hom (Bimodule.tmul (𝟙 A : A ⟶ A).obj.str M.obj.str a m) = M.obj.str.lsmul a m ∧
      (ρ_ M).hom.hom (Bimodule.tmul M.obj.str (𝟙 B : B ⟶ B).obj.str m b) =
        M.obj.str.rsmul (op b) m ∧
      (α_ M N P).hom.hom (Bimodule.tmul (M ≫ N).obj.str P.obj.str
          (Bimodule.tmul M.obj.str N.obj.str m n) p) =
        Bimodule.tmul M.obj.str (N ≫ P).obj.str m (Bimodule.tmul N.obj.str P.obj.str n p) :=
  ⟨rfl, rfl, rfl⟩

/-- A 1-morphism as one of the Morita bicategory of all algebras. -/
abbrev incl {A B : FinAlg k} (M : A ⟶ B) : A.toAlg2 ⟶ B.toAlg2 :=
  M.obj

/-- A 2-morphism as one of the Morita bicategory of all algebras. -/
abbrev incl₂ {A B : FinAlg k} {M N : A ⟶ B} (f : M ⟶ N) : incl M ⟶ incl N :=
  f.hom

/-- Identities, composites, whiskerings, unitors and associators are those of the Morita bicategory
of all algebras. -/
theorem inclusion {A B C D : FinAlg k} {M M' : A ⟶ B} {N N' : B ⟶ C} (P : C ⟶ D) (f : M ⟶ M')
    (g : N ⟶ N') :
    incl (𝟙 A) = 𝟙 A.toAlg2 ∧ incl (M ≫ N) = incl M ≫ incl N ∧
      incl₂ (M ◁ g) = incl M ◁ incl₂ g ∧ incl₂ (f ▷ N) = incl₂ f ▷ incl N ∧
      incl₂ (λ_ M).hom = (λ_ (incl M)).hom ∧ incl₂ (ρ_ M).hom = (ρ_ (incl M)).hom ∧
      incl₂ (α_ M N P).hom = (α_ (incl M) (incl N) (incl P)).hom :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bimodule of a homomorphism `h : A → B`, a 1-morphism from `B` to `A`: the algebra `B`, on
which `A` acts on the right through `h`. -/
abbrev ofAlgHom {A B : FinAlg k} (h : A.toAlg2.carrier →ₐ[k] B.toAlg2.carrier) : B ⟶ A :=
  ⟨BimoduleCat.ofAlgHom h, B.finite⟩

/-- The bimodules of two homomorphisms `h : A → B` and `g : B → C` compose to that of `g ∘ h`, with
the bimodule of `g` on the left. -/
theorem exists_iso_ofAlgHom_comp {A B C : FinAlg k} (h : A.toAlg2.carrier →ₐ[k] B.toAlg2.carrier)
    (g : B.toAlg2.carrier →ₐ[k] C.toAlg2.carrier) :
    ∃ e : ofAlgHom g ≫ ofAlgHom h ≅ ofAlgHom (g.comp h),
      ∀ (c : C.toAlg2.carrier) (b : B.toAlg2.carrier),
        e.hom.hom (Bimodule.tmul (ofAlgHom g).obj.str (ofAlgHom h).obj.str c b) = c * g b :=
  ⟨ObjectProperty.isoMk _ (BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Bimodule.Tensor.lift (s := (ofAlgHom g).obj.str) (t := (ofAlgHom h).obj.str)
        ((LinearMap.mul k C.toAlg2.carrier).compl₂ g.toLinearMap)
        fun b (c : C.toAlg2.carrier) (x : B.toAlg2.carrier) => by
          change c * g b * g x = c * g (b * x)
          rw [map_mul, mul_assoc])
      ((Bimodule.tmul (ofAlgHom g).obj.str (ofAlgHom h).obj.str).flip (1 : B.toAlg2.carrier))
      (LinearMap.ext fun (c : C.toAlg2.carrier) => by
        change c * g 1 = c
        rw [map_one, mul_one])
      (Bimodule.Tensor.ext (LinearMap.ext₂ fun (c : C.toAlg2.carrier) (b : B.toAlg2.carrier) => by
        have h' := Bimodule.tmul_rsmul (s := (ofAlgHom g).obj.str) (t := (ofAlgHom h).obj.str) b c
          (1 : B.toAlg2.carrier)
        simp only [BimoduleCat.ofAlgHom_rsmul_apply, BimoduleCat.ofAlgHom_lsmul_apply, unop_op,
          mul_one] at h'
        exact h')))
    (Bimodule.Tensor.isHom_of_tmul
      (fun c' (c : C.toAlg2.carrier) (b : B.toAlg2.carrier) => mul_assoc c' c (g b))
      fun a (c : C.toAlg2.carrier) (b : B.toAlg2.carrier) => by
        change c * g (b * h a.unop) = c * g b * g (h a.unop)
        rw [map_mul, mul_assoc])), fun _ _ => rfl⟩

/-- The product of `n` copies of the field. -/
abbrev pi (k : Type u) [Field k] (n : ℕ) : FinAlg k :=
  ⟨Alg2.of k (Fin n → k)⟩

/-- The matrix of the dimensions of `e i · M · e j`, for the idempotents `e i` and `e j` of two
products of copies of the field. -/
def dims {m n : ℕ} (M : pi k m ⟶ pi k n) : Matrix (Fin m) (Fin n) ℕ :=
  fun i j => Module.finrank k (LinearMap.range (M.obj.str.cut (Pi.single i 1) (Pi.single j 1)))

/-- Between products of copies of the field the matrices of dimensions multiply. -/
theorem dims_comp {l m n : ℕ} (M : pi k l ⟶ pi k m) (N : pi k m ⟶ pi k n) :
    dims (M ≫ N) = dims M * dims N := by
  have : Module.Finite k M.obj.carrier := M.property
  have : Module.Finite k N.obj.carrier := N.property
  ext i j
  exact Bimodule.finrank_range_cut_tensor M.obj.str N.obj.str
    (by rw [← Pi.single_mul, one_mul]) (by rw [← Pi.single_mul, one_mul])

/-- Isomorphic 1-morphisms have the same matrix. -/
theorem dims_congr {m n : ℕ} {M N : pi k m ⟶ pi k n} (e : M ≅ N) : dims M = dims N := by
  ext i j
  let f : M.obj ≅ N.obj := (finiteDimensional _ _).ι.mapIso e
  let g : M.obj.carrier ≃ₗ[k] N.obj.carrier :=
    LinearEquiv.ofLinearMap f.hom.toLinearMap f.inv.toLinearMap
      (LinearMap.ext (BimoduleCat.inv_hom_apply f)) (LinearMap.ext (BimoduleCat.hom_inv_apply f))
  have h : N.obj.str.cut (Pi.single i 1) (Pi.single j 1) ∘ₗ g.toLinearMap =
      g.toLinearMap ∘ₗ M.obj.str.cut (Pi.single i 1) (Pi.single j 1) :=
    LinearMap.ext fun x => by
      change N.obj.str.lsmul _ (N.obj.str.rsmul _ (f.hom x)) =
        f.hom (M.obj.str.lsmul _ (M.obj.str.rsmul _ x))
      rw [BimoduleCat.Hom.map_lsmul, BimoduleCat.Hom.map_rsmul]
  have h' := congrArg LinearMap.range h
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp] at h'
  rw [dims, dims, h', LinearEquiv.finrank_map_eq]

/-- The identity has the unit matrix. -/
theorem dims_id (n : ℕ) : dims (𝟙 (pi k n)) = 1 := by
  ext i j
  let f : (Fin n → k) →ₗ[k] Fin n → k :=
    LinearMap.mulLeft k (Pi.single i 1) ∘ₗ LinearMap.mulRight k (Pi.single j 1)
  have hf (x : Fin n → k) (l : Fin n) : f x l = if l = i ∧ l = j then x l else 0 := by
    change (Pi.single i 1 : Fin n → k) l * (x l * (Pi.single j 1 : Fin n → k) l) = _
    simp only [Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and]
    split_ifs <;> rfl
  change Module.finrank k (LinearMap.range f) = _
  rcases eq_or_ne i j with rfl | hij
  · have h : LinearMap.range f = Submodule.span k {(Pi.single i 1 : Fin n → k)} := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      refine ⟨fun ⟨y, hy⟩ => ⟨y i, hy ▸ funext fun l => ?_⟩,
        fun ⟨c, hc⟩ => ⟨x, hc ▸ funext fun l => ?_⟩⟩
      · rw [hf]
        by_cases hl : l = i <;> simp [hl]
      · rw [hf]
        by_cases hl : l = i <;> simp [hl]
    rw [h, Matrix.one_apply_eq, finrank_span_singleton (Pi.single_ne_zero_iff.2 one_ne_zero)]
  · have h : f = 0 := LinearMap.ext fun x => funext fun l => (hf x l).trans
      (if_neg fun h => hij (h.1.symm.trans h.2))
    rw [h, LinearMap.range_zero, finrank_bot, Matrix.one_apply_ne hij]

/-- Products of one and of two copies of the field are not equivalent. -/
theorem not_exists_equivalence_pi :
    ¬ ∃ (M : pi k 1 ⟶ pi k 2) (N : pi k 2 ⟶ pi k 1),
      Nonempty (M ≫ N ≅ 𝟙 _) ∧ Nonempty (N ≫ M ≅ 𝟙 _) := by
  rintro ⟨M, N, -, ⟨e⟩⟩
  have h := (dims_comp N M).symm.trans ((dims_congr e).trans (dims_id 2))
  have h₀ := congrFun (congrFun h 0) 0
  have h₁ := congrFun (congrFun h 0) 1
  have h₂ := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply] at h₀ h₁ h₂
  simp at h₀ h₁ h₂
  omega

/-- The tensor product of two objects over the field. -/
abbrev tensor (A B : FinAlg k) : FinAlg k :=
  ⟨Alg2.tensorObj A.toAlg2 B.toAlg2⟩

/-- The tensor product of two 1-morphisms over the field is a 1-morphism. -/
theorem exists_tensor {A A' B B' : FinAlg k} (M : A ⟶ B) (M' : A' ⟶ B') :
    ∃ N : tensor A A' ⟶ tensor B B', incl N = Alg2.tensorHom (incl M) (incl M') := by
  have : Module.Finite k M.obj.carrier := M.property
  have : Module.Finite k M'.obj.carrier := M'.property
  exact ⟨⟨Alg2.tensorHom (incl M) (incl M'), Module.Finite.tensorProduct k _ _⟩, rfl⟩

end Morita.FinAlg.Sanity

end
