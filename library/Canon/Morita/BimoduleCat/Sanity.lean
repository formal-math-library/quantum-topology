/-
Tests for the category of bimodules: its morphisms are the maps commuting with both actions; it is
equivalent to the category of modules over a tensor product of algebras;
the endomorphisms of the regular bimodule are the central multiplications, those of the column
vectors over a matrix algebra are the scalars; the bimodule of a homomorphism of algebras, the
morphisms out of it, and linear maps commuting with one action that are no morphisms; no
bimodule with the `2 × 2` matrices on one side is a line, none with them on both sides is a
plane, and two actions that do not commute give no bimodule; the adjunction of the tensor product
and the bimodule of left-linear maps, and restriction along a homomorphism as a tensor product and
as maps out of the bimodule of the homomorphism; the composition of the bimodules of two
homomorphisms; the linearity of the tensor product with a bimodule for the modules over the ground
ring; and the criterion for that tensor product to be a right adjoint.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Canon.Lemmas.Morita.RightAdjointTensor
import Canon.Lemmas.Morita.TensorScalar
import Canon.Morita.BimoduleCat
import Canon.Morita.RelativeTensor
import Canon.Lemmas.ComplementaryLemmas.BimoduleCategory.Modules

namespace Morita.BimoduleCatSanity

open CategoryTheory MulOpposite Matrix Bimodule

/-- Morphisms of bimodules compose as maps, and the identity morphism is the identity map. -/
theorem comp_apply_id_apply (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (M N P : BimoduleCat k A B) (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g) x = g (f x) ∧ (𝟙 M : M ⟶ M) x = x :=
  ⟨rfl, rfl⟩

/-- A morphism of bimodules commutes with the two actions: `f (a · x · b) = a · f x · b`. -/
theorem hom_lsmul_rsmul (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (M N : BimoduleCat k A B) (f : M ⟶ N) (a : A) (b : B) (x : M.carrier) :
    f (M.str.lsmul a (M.str.rsmul (op b) x)) = N.str.lsmul a (N.str.rsmul (op b) (f x)) := by
  rw [BimoduleCat.Hom.map_lsmul, BimoduleCat.Hom.map_rsmul]

open scoped TensorProduct in
/-- An `(A, B)`-bimodule is a module over the tensor product of `A` with the opposite algebra of
`B`: the two categories are equivalent, the elements are the same, and `a ⊗ b` acts as
`x ↦ a · x · b`. -/
theorem exists_equivalence_moduleCat (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] :
    ∃ (e : BimoduleCat k A B ≌ ModuleCat.{0} (A ⊗[k] Bᵐᵒᵖ))
      (φ : ∀ M : BimoduleCat k A B, M.carrier ≃+ e.functor.obj M),
      (∀ (M : BimoduleCat k A B) (a : A) (b : B) (x : M.carrier),
        (a ⊗ₜ[k] op b) • φ M x = φ M (M.str.lsmul a (M.str.rsmul (op b) x))) ∧
      ∀ (M N : BimoduleCat k A B) (f : M ⟶ N) (x : M.carrier),
        e.functor.map f (φ M x) = φ N (f x) := by
  obtain ⟨e, φ, h, h'⟩ := ComplementaryLemmas.BimoduleCategory.exists_equivalence_moduleCat
    (k := k) (A := A) (B := B)
  exact ⟨e, φ, fun M a b x => (h M a (op b) x).symm, h'⟩

/-- An endomorphism `f` of the regular bimodule of `A` is the multiplication by `f 1`, and
`f 1` is central. -/
theorem end_regular (k A : Type) [CommRing k] [Ring A] [Algebra k A]
    (f : BimoduleCat.of (regular k A) ⟶ BimoduleCat.of (regular k A)) :
    f (1 : A) ∈ Subalgebra.center k A ∧ ∀ x : A, f x = f (1 : A) * x := by
  have hl : ∀ a x : A, f (a * x) = a * f x := fun a x => BimoduleCat.Hom.map_lsmul f a x
  have hr : ∀ b x : A, f (x * b) = f x * b := fun b x => BimoduleCat.Hom.map_rsmul f (op b) x
  refine ⟨Subalgebra.mem_center_iff.2 fun b => ?_, fun x => ?_⟩
  · rw [← hl, ← hr, mul_one, one_mul]
  · rw [← hr, one_mul]

/-- Every central element `z` of `A` gives the endomorphism `x ↦ z * x` of the regular
bimodule. -/
theorem exists_end_regular (k A : Type) [CommRing k] [Ring A] [Algebra k A] (z : A)
    (hz : z ∈ Subalgebra.center k A) :
    ∃ f : BimoduleCat.of (regular k A) ⟶ BimoduleCat.of (regular k A), ∀ x : A, f x = z * x := by
  rw [Subalgebra.mem_center_iff] at hz
  refine ⟨BimoduleCat.Hom.mk' (LinearMap.mulLeft k z) ⟨fun a x => ?_, fun b x => ?_⟩,
    fun x => rfl⟩
  · simp only [regular_lsmul_apply, LinearMap.mulLeft_apply, ← mul_assoc, hz a]
  · simp only [regular_rsmul_apply, LinearMap.mulLeft_apply, mul_assoc]

/-- No endomorphism of the regular bimodule of the `2 × 2` rational matrices sends the unit
matrix to a matrix unit: a matrix unit is not central. -/
theorem not_exists_end_matrix :
    ¬ ∃ f : BimoduleCat.of (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ⟶
        BimoduleCat.of (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      f (1 : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 0, 0] := by
  rintro ⟨f, hf⟩
  have h := Subalgebra.mem_center_iff.1 (end_regular ℚ (Matrix (Fin 2) (Fin 2) ℚ) f).1
    !![0, 0; 1, 0]
  rw [hf] at h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- Bimodules of any size are objects: the algebra of rational polynomials, as a bimodule over
itself, is not finitely generated as a module over the rational numbers. -/
theorem exists_not_finite :
    ∃ M : BimoduleCat ℚ (Polynomial ℚ) (Polynomial ℚ), ¬ Module.Finite ℚ M.carrier :=
  ⟨BimoduleCat.of (regular ℚ (Polynomial ℚ)), Polynomial.not_finite⟩

/-- The column vectors of length two, a bimodule over the `2 × 2` rational matrices on the left
and over the rationals on the right. -/
abbrev columns : BimoduleCat ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ :=
  BimoduleCat.of
    { lsmul := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom
      rsmul := (Algebra.lsmul ℚ ℚ (Fin 2 → ℚ)).comp (AlgEquiv.toOpposite ℚ ℚ).symm.toAlgHom
      lsmul_rsmul := fun a b x => by simp }

/-- The matrices act on the column vectors by the product of a matrix and a vector. -/
theorem columns_lsmul (a : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    columns.str.lsmul a v = a *ᵥ v :=
  rfl

/-- Every endomorphism of the bimodule of column vectors is a scalar. -/
theorem end_columns (f : columns ⟶ columns) : ∃ c : ℚ, ∀ v : Fin 2 → ℚ, f v = c • v := by
  have hl : ∀ (a : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ), f (a *ᵥ v) = a *ᵥ f v :=
    fun a v => BimoduleCat.Hom.map_lsmul f a v
  have h₀ := hl !![1, 0; 0, 0] ![1, 0]
  have h₁ := hl !![0, 0; 1, 0] ![1, 0]
  have e₀ : !![(1 : ℚ), 0; 0, 0] *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e₁ : !![(0 : ℚ), 0; 1, 0] *ᵥ ![1, 0] = ![0, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e₀] at h₀
  rw [e₁] at h₁
  refine ⟨f ![1, 0] 0, fun v => ?_⟩
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have h₀' := congrFun h₀ 1
  have h₁₀ := congrFun h₁ 0
  have h₁₁ := congrFun h₁ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀' h₁₀ h₁₁
  rw [hv, map_add, map_smul, map_smul]
  ext i
  fin_cases i <;> simp [h₀', h₁₀, h₁₁, mul_comm]

/-- A linear equivalence commuting with the two actions is an isomorphism of bimodules, whose
inverse is the inverse map. -/
theorem isoMk_hom_inv_apply (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (M N : BimoduleCat k A B) (e : M.carrier ≃ₗ[k] N.carrier)
    (he : IsHom M.str N.str e.toLinearMap) (x : M.carrier) (y : N.carrier) :
    (BimoduleCat.isoMk e he).hom x = e x ∧ (BimoduleCat.isoMk e he).inv y = e.symm y :=
  ⟨rfl, rfl⟩

/-- The two maps of an isomorphism of bimodules are mutually inverse bijections. -/
theorem iso_hom_inv_apply (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (M N : BimoduleCat k A B) (e : M ≅ N) (x : M.carrier) (y : N.carrier) :
    e.inv (e.hom x) = x ∧ e.hom (e.inv y) = y :=
  ⟨BimoduleCat.hom_inv_apply e x, BimoduleCat.inv_hom_apply e y⟩

/-- The bimodule of a homomorphism `h : A → B` of algebras: the algebra `B` as an
`(A, B)`-bimodule, on which `A` acts on the left by the multiplication after applying `h` and
`B` acts on the right by the multiplication. -/
abbrev restrictLeft {k A B : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (h : A →ₐ[k] B) : BimoduleCat k A B :=
  BimoduleCat.of
    { lsmul := (Algebra.lsmul k k B).comp h
      rsmul := Algebra.lsmul k k B
      lsmul_rsmul := fun a b x => smul_comm (h a) b x }

/-- On the bimodule of a homomorphism `h : A → B`, the two actions are
`a · x · b = h a * x * b`. -/
theorem restrictLeft_lsmul_rsmul (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (a : A) (b x : B) :
    (restrictLeft h).str.lsmul a ((restrictLeft h).str.rsmul (op b) x) = h a * (x * b) :=
  rfl

/-- A morphism `f` of bimodules from the bimodule of a homomorphism `h : A → B` to an
`(A, B)`-bimodule `N` is given by the element `f 1`: it sends `x` to `f 1 · x`, and
`a · f 1 = f 1 · h a` for every `a`. -/
theorem hom_restrictLeft (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (N : BimoduleCat k A B) (f : restrictLeft h ⟶ N) :
    (∀ x : B, f x = N.str.rsmul (op x) (f (1 : B))) ∧
      ∀ a : A, N.str.lsmul a (f (1 : B)) = N.str.rsmul (op (h a)) (f (1 : B)) := by
  have hl : ∀ (a : A) (x : B), f (h a * x) = N.str.lsmul a (f x) :=
    fun a x => BimoduleCat.Hom.map_lsmul f a x
  have hr : ∀ b x : B, f (x * b) = N.str.rsmul (op b) (f x) :=
    fun b x => BimoduleCat.Hom.map_rsmul f (op b) x
  refine ⟨fun x => ?_, fun a => ?_⟩
  · rw [← hr, one_mul]
  · rw [← hl, ← hr, mul_one, one_mul]

/-- Every element `n` of an `(A, B)`-bimodule with `a · n = n · h a` for every `a` is the image
of `1` under a morphism of bimodules out of the bimodule of the homomorphism `h : A → B`. -/
theorem exists_hom_restrictLeft (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (N : BimoduleCat k A B) (n : N.carrier)
    (hn : ∀ a : A, N.str.lsmul a n = N.str.rsmul (op (h a)) n) :
    ∃ f : restrictLeft h ⟶ N, f (1 : B) = n := by
  refine ⟨BimoduleCat.Hom.mk'
    ((N.str.rsmul.toLinearMap.flip n).comp (opLinearEquiv k).toLinearMap)
    ⟨fun a (x : B) => ?_, fun b (x : B) => ?_⟩, ?_⟩
  · show N.str.rsmul (op (h a * x)) n = N.str.lsmul a (N.str.rsmul (op x) n)
    rw [op_mul, map_mul, Module.End.mul_apply, ← hn a, N.str.lsmul_rsmul]
  · show N.str.rsmul (op (x * b.unop)) n = N.str.rsmul b (N.str.rsmul (op x) n)
    rw [op_mul, map_mul, Module.End.mul_apply, op_unop]
  · show N.str.rsmul (op (1 : B)) n = n
    rw [op_one, map_one, Module.End.one_apply]

/-- A linear map that commutes with one of the two actions need not be a morphism: on the
bimodule of the homomorphism `ℚ → ℚ × ℚ`, the exchange of the two coordinates commutes with the
left action of `ℚ`, and no morphism of bimodules is the exchange of the two coordinates. -/
theorem not_exists_hom_swap :
    (∀ (a : ℚ) (x : ℚ × ℚ), ((restrictLeft (Algebra.ofId ℚ (ℚ × ℚ))).str.lsmul a x).swap =
        (restrictLeft (Algebra.ofId ℚ (ℚ × ℚ))).str.lsmul a x.swap) ∧
      ¬ ∃ f : restrictLeft (Algebra.ofId ℚ (ℚ × ℚ)) ⟶ restrictLeft (Algebra.ofId ℚ (ℚ × ℚ)),
        ∀ x : ℚ × ℚ, f x = x.swap := by
  refine ⟨fun a x => rfl, ?_⟩
  rintro ⟨f, hf⟩
  have h := (hom_restrictLeft ℚ ℚ (ℚ × ℚ) (Algebra.ofId ℚ (ℚ × ℚ)) _ f).1 (1, 0)
  rw [hf, hf] at h
  have h' : ((0 : ℚ), (1 : ℚ)) = (1, 1) * (1, 0) := h
  simp at h'

/-- An algebra with two elements `x`, `y` such that `x * y + y * x = 1` and
`x * y * (y * x) = 0`, as the `2 × 2` matrices and their opposite algebra, does not act on a
one-dimensional rational vector space. -/
theorem finrank_ne_one_of_algHom {R V : Type} [Ring R] [Algebra ℚ R] [AddCommGroup V]
    [Module ℚ V] (φ : R →ₐ[ℚ] Module.End ℚ V) (x y : R) (h₁ : x * y + y * x = 1)
    (h₂ : x * y * (y * x) = 0) : Module.finrank ℚ V ≠ 1 := by
  intro h
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hspan (φ x v)
  obtain ⟨d, hd⟩ := hspan (φ y v)
  have hxy : φ (x * y) v = (c * d) • v := by
    rw [map_mul, Module.End.mul_apply, ← hd, map_smul, ← hc, smul_smul, mul_comm]
  have hyx : φ (y * x) v = (c * d) • v := by
    rw [map_mul, Module.End.mul_apply, ← hc, map_smul, ← hd, smul_smul]
  have e₁ := congrArg (fun f => f v) (congrArg φ h₁)
  simp only [map_add, LinearMap.add_apply, hxy, hyx, map_one, Module.End.one_apply, ← add_smul]
    at e₁
  have e₂ : φ (x * y) (φ (y * x) v) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, h₂, map_zero, LinearMap.zero_apply]
  rw [hyx, map_smul, hxy, smul_smul] at e₂
  have f₂ : c * d = 0 := by
    rcases smul_eq_zero.1 e₂ with h' | h'
    · exact mul_self_eq_zero.1 h'
    · exact absurd h' hv
  rw [f₂, add_zero, zero_smul] at e₁
  exact hv e₁.symm

/-- Each of the two algebras matters: no bimodule with the `2 × 2` rational matrices on the
right, or on the left, and the rationals on the other side is one-dimensional over the
rationals, since the matrices do not act on a line; the rationals are a one-dimensional
bimodule over themselves. -/
theorem not_exists_finrank_one_matrix :
    (¬ ∃ M : BimoduleCat ℚ ℚ (Matrix (Fin 2) (Fin 2) ℚ), Module.finrank ℚ M.carrier = 1) ∧
      (¬ ∃ M : BimoduleCat ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ, Module.finrank ℚ M.carrier = 1) ∧
      ∃ M : BimoduleCat ℚ ℚ ℚ, Module.finrank ℚ M.carrier = 1 := by
  have e₁ : !![(0 : ℚ), 1; 0, 0] * !![0, 0; 1, 0] + !![0, 0; 1, 0] * !![0, 1; 0, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e₂ : !![(0 : ℚ), 0; 1, 0] * !![0, 1; 0, 0] + !![0, 1; 0, 0] * !![0, 0; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e₃ : !![(0 : ℚ), 1; 0, 0] * !![0, 0; 1, 0] * (!![0, 0; 1, 0] * !![0, 1; 0, 0]) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, BimoduleCat.of (regular ℚ ℚ), Module.finrank_self ℚ⟩
  · rintro ⟨M, hM⟩
    refine finrank_ne_one_of_algHom M.str.rsmul (op !![0, 1; 0, 0]) (op !![0, 0; 1, 0]) ?_ ?_ hM
    · rw [← op_mul, ← op_mul, ← op_add, e₂, op_one]
    · rw [← op_mul, ← op_mul, ← op_mul, e₃, op_zero]
  · rintro ⟨M, hM⟩
    exact finrank_ne_one_of_algHom M.str.lsmul !![0, 1; 0, 0] !![0, 0; 1, 0] e₁ e₃ hM

/-- A linear map that commutes with the right action only need not be a morphism either: on the
regular bimodule of the `2 × 2` rational matrices, the multiplication on the left by a matrix
unit commutes with the right multiplications and is no morphism of bimodules. -/
theorem not_exists_hom_mulLeft :
    (∀ b x : Matrix (Fin 2) (Fin 2) ℚ, !![0, 1; 0, 0] * (x * b) = !![0, 1; 0, 0] * x * b) ∧
      ¬ ∃ f : BimoduleCat.of (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ⟶
          BimoduleCat.of (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
        ∀ x : Matrix (Fin 2) (Fin 2) ℚ, f x = !![0, 1; 0, 0] * x := by
  refine ⟨fun b x => (mul_assoc _ x b).symm, ?_⟩
  rintro ⟨f, hf⟩
  exact not_exists_end_matrix ⟨f, by rw [hf, mul_one]⟩

/-- The two actions of an object commute, so two actions that do not commute give no object: no
bimodule with the `2 × 2` rational matrices on the left and their opposite algebra on the right
has both acting on the column vectors by the product of a matrix and a vector. -/
theorem not_exists_noncommuting :
    ¬ ∃ (M : BimoduleCat ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ)
        (e : M.carrier ≃ₗ[ℚ] (Fin 2 → ℚ)),
      ∀ (a : Matrix (Fin 2) (Fin 2) ℚ) (x : M.carrier),
        e (M.str.lsmul a x) = a *ᵥ e x ∧ e (M.str.rsmul (op (op a)) x) = a *ᵥ e x := by
  rintro ⟨M, e, h⟩
  have h' := congrArg e
    (M.str.lsmul_rsmul !![0, 1; 0, 0] (op (op !![0, 0; 1, 0])) (e.symm ![1, 0]))
  rw [(h _ _).1, (h _ _).2, (h _ _).2, (h _ _).1, e.apply_symm_apply] at h'
  have h'' := congrFun h' 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h''

/-- The two actions of an object commute: the `2 × 2` rational matrices on both sides do not act on
a plane, since the image of a matrix unit on the left would be a line on which the matrices act on
the right. They act on themselves, a space of dimension four. -/
theorem not_exists_finrank_two_matrix :
    (¬ ∃ M : BimoduleCat ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        Module.finrank ℚ M.carrier = 2) ∧
      ∃ M : BimoduleCat ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        Module.finrank ℚ M.carrier = 4 := by
  refine ⟨?_, BimoduleCat.of (regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)), by
    simp [Module.finrank_matrix]⟩
  obtain ⟨x, y, h₀, h₁, h₂⟩ : ∃ x y : Matrix (Fin 2) (Fin 2) ℚ,
      x * x = 0 ∧ x * y + y * x = 1 ∧ y * x * (x * y) = 0 :=
    ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rintro ⟨M, hM⟩
  have : FiniteDimensional ℚ M.carrier := Module.finite_of_finrank_eq_succ hM
  let t := M.str.lsmul x
  have ht : LinearMap.ker t = LinearMap.range t := by
    ext v
    refine ⟨fun hv => ⟨M.str.lsmul y v, ?_⟩, ?_⟩
    · have h := congrArg (fun f => f v) (congrArg M.str.lsmul h₁)
      rwa [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, LinearMap.mem_ker.1 hv, map_zero, add_zero] at h
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, h₀, map_zero, LinearMap.zero_apply]
  have hN : Module.finrank ℚ (LinearMap.range t) = 1 := by
    have h := t.finrank_range_add_finrank_ker
    rw [ht, hM] at h
    omega
  have hr (b : (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ) :
      ∀ v ∈ LinearMap.range t, M.str.rsmul b v ∈ LinearMap.range t := by
    rintro _ ⟨w, rfl⟩
    exact ⟨M.str.rsmul b w, M.str.lsmul_rsmul x b w⟩
  let φ : (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ →ₐ[ℚ] Module.End ℚ (LinearMap.range t) :=
    AlgHom.ofLinearMap
      { toFun := fun b => (M.str.rsmul b).restrict (hr b)
        map_add' := fun b c => LinearMap.ext fun v => Subtype.ext (by simp)
        map_smul' := fun b c => LinearMap.ext fun v => Subtype.ext (by simp) }
      (LinearMap.ext fun v => Subtype.ext (by simp))
      fun b c => LinearMap.ext fun v => Subtype.ext (by simp)
  refine finrank_ne_one_of_algHom φ (op y) (op x) ?_ ?_ hN
  · rw [← op_mul, ← op_mul, ← op_add, h₁, op_one]
  · rw [← op_mul, ← op_mul, ← op_mul, h₂, op_zero]

/-! ### The adjunction of the tensor product and the maps of left modules -/

/-- The `k`-linear maps `T → V` that commute with the left actions of `A`. -/
def leftLinear {k A B C : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] (T : BimoduleCat k A B) (V : BimoduleCat k A C) :
    Submodule k (T.carrier →ₗ[k] V.carrier) where
  carrier := {g | ∀ a t, g (T.str.lsmul a t) = V.str.lsmul a (g t)}
  zero_mem' := fun a t => by simp
  add_mem' := fun {g g'} hg hg' a t => by simp [hg a t, hg' a t]
  smul_mem' := fun r g hg a t => by simp [hg a t]

/-- The maps of left `A`-modules from an `(A, B)`-bimodule `T` to an `(A, C)`-bimodule `V`, as a
`(B, C)`-bimodule: `b · g` is `t ↦ g (t · b)` and `g · c` is `t ↦ g t · c`. -/
abbrev homLeft {k A B C : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] (T : BimoduleCat k A B) (V : BimoduleCat k A C) : BimoduleCat k B C :=
  BimoduleCat.of (X := ↥(leftLinear T V))
    { lsmul := AlgHom.ofLinearMap
        { toFun := fun b =>
            { toFun := fun g => ⟨g.1 ∘ₗ T.str.rsmul (op b), fun a t => by
                simp [← T.str.lsmul_rsmul, g.2 a]⟩
              map_add' := fun g g' => rfl
              map_smul' := fun r g => rfl }
          map_add' := fun b b' => by
            apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
            simp
          map_smul' := fun r b => by
            apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
            simp }
        (by
          apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
          simp)
        (fun b b' => by
          apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
          simp)
      rsmul := AlgHom.ofLinearMap
        { toFun := fun c =>
            { toFun := fun g => ⟨V.str.rsmul c ∘ₗ g.1, fun a t => by
                simp [g.2 a, V.str.lsmul_rsmul]⟩
              map_add' := fun g g' => by
                apply Subtype.ext; apply LinearMap.ext; intro t
                simp
              map_smul' := fun r g => by
                apply Subtype.ext; apply LinearMap.ext; intro t
                simp }
          map_add' := fun c c' => by
            apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
            simp
          map_smul' := fun r c => by
            apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
            simp }
        (by
          apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
          simp)
        (fun c c' => by
          apply LinearMap.ext; intro g; apply Subtype.ext; apply LinearMap.ext; intro t
          simp)
      lsmul_rsmul := fun b c g => Subtype.ext rfl }

/-- The adjunction `Hom_A(T ⊗_B W, V) ≅ Hom_B(W, Hom_A(T, V))`: morphisms of bimodules out of
the relative tensor product are morphisms into the bimodule of left linear maps, a morphism `f`
going to `w ↦ (t ↦ f (t ⊗ w))`. -/
theorem tensor_hom_adjunction (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (T : BimoduleCat k A B) (W : BimoduleCat k B C)
    (V : BimoduleCat k A C) :
    ∃ e : (BimoduleCat.of (T.str.tensor W.str) ⟶ V) ≃ (W ⟶ homLeft T V),
      ∀ f w t, (e f w).1 t = f (Bimodule.tmul T.str W.str t w) := by
  refine ⟨
    { toFun := fun f => BimoduleCat.Hom.mk'
        { toFun := fun w => (⟨f.toLinearMap ∘ₗ (Bimodule.tmul T.str W.str).flip w, fun a t => ?_⟩ :
            ↥(leftLinear T V))
          map_add' := fun w w' => ?_
          map_smul' := fun r w => ?_ }
        ⟨fun b w => ?_, fun c w => ?_⟩
      invFun := fun g => BimoduleCat.Hom.mk'
        (Bimodule.Tensor.lift ((leftLinear T V).subtype ∘ₗ g.toLinearMap).flip fun b t w => ?_)
        ⟨fun a z => ?_, fun c z => ?_⟩
      left_inv := fun f => ?_
      right_inv := fun g => ?_ }, fun f w t => rfl⟩
  · show f (Bimodule.tmul T.str W.str (T.str.lsmul a t) w) =
      V.str.lsmul a (f (Bimodule.tmul T.str W.str t w))
    rw [← Bimodule.tensor_lsmul_tmul]
    exact BimoduleCat.Hom.map_lsmul f a _
  · apply Subtype.ext; apply LinearMap.ext; intro t
    simp
  · apply Subtype.ext; apply LinearMap.ext; intro t
    simp
  · apply Subtype.ext; apply LinearMap.ext; intro t
    show f (Bimodule.tmul T.str W.str t (W.str.lsmul b w)) =
      f (Bimodule.tmul T.str W.str (T.str.rsmul (op b) t) w)
    rw [Bimodule.tmul_rsmul]
  · apply Subtype.ext; apply LinearMap.ext; intro t
    show f (Bimodule.tmul T.str W.str t (W.str.rsmul c w)) =
      V.str.rsmul c (f (Bimodule.tmul T.str W.str t w))
    rw [← Bimodule.tensor_rsmul_tmul]
    exact BimoduleCat.Hom.map_rsmul f c _
  · show (g w).1 (T.str.rsmul (op b) t) = (g (W.str.lsmul b w)).1 t
    rw [BimoduleCat.Hom.map_lsmul g b w]
    rfl
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul t w => exact (g w).2 a t
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul t w =>
      show (g (W.str.rsmul c w)).1 t = V.str.rsmul c ((g w).1 t)
      rw [BimoduleCat.Hom.map_rsmul g c w]
      rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · apply BimoduleCat.Hom.ext; apply Bimodule.Tensor.ext
    apply LinearMap.ext; intro t; apply LinearMap.ext; intro w
    rfl
  · apply BimoduleCat.Hom.ext; apply LinearMap.ext; intro w; apply Subtype.ext
    apply LinearMap.ext; intro t
    rfl

/-- The second bimodule of a homomorphism `h : A → B` of algebras: the algebra `B` as a
`(B, A)`-bimodule, on which `B` acts on the left by the multiplication and `A` acts on the right
by the multiplication after applying `h`. -/
abbrev restrictRight {k A B : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (h : A →ₐ[k] B) : BimoduleCat k B A :=
  BimoduleCat.of
    { lsmul := Algebra.lsmul k k B
      rsmul := (Algebra.lsmul k k B).comp h.op
      lsmul_rsmul := fun a b x => smul_comm a (op (h b.unop)) x }

/-- On the second bimodule of a homomorphism `h : A → B`, the two actions are
`b · x · a = b * x * h a`. -/
theorem restrictRight_lsmul_rsmul (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (a : A) (b x : B) :
    (restrictRight h).str.lsmul b ((restrictRight h).str.rsmul (op a) x) = b * (x * h a) :=
  rfl

/-- A `(B, C)`-bimodule restricted along `h : A → B`: an `(A, C)`-bimodule on the same module,
`A` acting through `h`. -/
abbrev restrict {k A B C : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] (h : A →ₐ[k] B) (V : BimoduleCat k B C) : BimoduleCat k A C :=
  BimoduleCat.of
    { lsmul := V.str.lsmul.comp h
      rsmul := V.str.rsmul
      lsmul_rsmul := fun a c x => V.str.lsmul_rsmul (h a) c x }

/-- The composition isomorphism `A B B ⊗_B V ≅ V↓`: tensoring with the bimodule of `h : A → B`
is restriction along `h`, the element `x ⊗ v` going to `x · v`. -/
theorem tensor_restrictLeft_iso (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (h : A →ₐ[k] B) (V : BimoduleCat k B C) :
    ∃ e : BimoduleCat.of ((restrictLeft h).str.tensor V.str) ≅ restrict h V,
      ∀ (x : B) (v : V.carrier),
        e.hom (Bimodule.tmul (restrictLeft h).str V.str x v) = V.str.lsmul x v := by
  let e₀ : Bimodule.Tensor (restrictLeft h).str V.str ≃ₗ[k] V.carrier := LinearEquiv.ofLinearMap
    (Bimodule.Tensor.lift V.str.lsmul.toLinearMap fun b (x : B) v => by
      show V.str.lsmul (x * b) v = V.str.lsmul x (V.str.lsmul b v)
      rw [map_mul]; rfl)
    (Bimodule.tmul (restrictLeft h).str V.str (1 : B))
    (LinearMap.ext fun v => by
      show V.str.lsmul (1 : B) v = v
      rw [map_one]; rfl)
    (by
      apply Bimodule.Tensor.ext
      apply LinearMap.ext; intro (x : B); apply LinearMap.ext; intro v
      show Bimodule.tmul (restrictLeft h).str V.str (1 : B) (V.str.lsmul x v) =
        Bimodule.tmul (restrictLeft h).str V.str x v
      rw [← Bimodule.tmul_rsmul]
      show Bimodule.tmul (restrictLeft h).str V.str ((1 : B) * x) v = _
      rw [one_mul])
  refine ⟨BimoduleCat.isoMk (M := BimoduleCat.of ((restrictLeft h).str.tensor V.str))
    (N := restrict h V) e₀ ⟨fun a z => ?_, fun c z => ?_⟩, fun x v => rfl⟩
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x v =>
      show V.str.lsmul (h a * x : B) v = V.str.lsmul (h a) (V.str.lsmul (x : B) v)
      rw [map_mul]; rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x v => exact V.str.lsmul_rsmul (x : B) c v
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The isomorphism `Hom_B(B B A, V) ≅ V↓`: the maps of left `B`-modules out of the second
bimodule of `h : A → B` are restriction along `h`, a map going to its value at `1`. -/
theorem homLeft_restrictRight_iso (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (h : A →ₐ[k] B) (V : BimoduleCat k B C) :
    ∃ e : homLeft (restrictRight h) V ≅ restrict h V,
      ∀ g, e.hom g = g.1 (1 : B) := by
  let e₀ : ↥(leftLinear (restrictRight h) V) ≃ₗ[k] V.carrier :=
    { toFun := fun g => g.1 (1 : B)
      map_add' := fun g g' => rfl
      map_smul' := fun r g => rfl
      invFun := fun v => ⟨V.str.lsmul.toLinearMap.flip v, fun (b x : B) => by
        show V.str.lsmul (b * x) v = V.str.lsmul b (V.str.lsmul x v)
        rw [map_mul]; rfl⟩
      left_inv := fun g => Subtype.ext (LinearMap.ext fun (x : B) => by
        show V.str.lsmul x (g.1 (1 : B)) = g.1 x
        rw [← g.2 x (1 : B)]
        show g.1 (x * 1 : B) = g.1 x
        rw [mul_one])
      right_inv := fun v => by
        show V.str.lsmul (1 : B) v = v
        rw [map_one]; rfl }
  refine ⟨BimoduleCat.isoMk (M := homLeft (restrictRight h) V) (N := restrict h V) e₀
    ⟨fun a g => ?_, fun c g => rfl⟩, fun g => rfl⟩
  show g.1 ((1 : B) * h a : B) = V.str.lsmul (h a) (g.1 (1 : B))
  rw [← g.2 (h a) (1 : B)]
  show g.1 ((1 : B) * h a : B) = g.1 (h a * 1 : B)
  rw [one_mul, mul_one]

/-- The bimodules of two homomorphisms compose: `C_g ⊗_B B_f ≅ C_{g ∘ f}` as `(C, A)`-bimodules,
the element `c ⊗ b` going to `c * g b`. -/
theorem tensor_restrictRight_iso (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    ∃ e : BimoduleCat.of ((restrictRight g).str.tensor (restrictRight f).str) ≅
        restrictRight (g.comp f),
      ∀ (c : C) (b : B),
        e.hom (Bimodule.tmul (restrictRight g).str (restrictRight f).str c b) = c * g b := by
  let t := Bimodule.tmul (restrictRight g).str (restrictRight f).str
  let e₀ : Bimodule.Tensor (restrictRight g).str (restrictRight f).str ≃ₗ[k] C :=
    LinearEquiv.ofLinearMap
      (Bimodule.Tensor.lift ((LinearMap.mul k C).compl₂ g.toLinearMap) fun x (c : C) (b : B) => by
        show c * g x * g b = c * g (x * b)
        rw [map_mul, mul_assoc])
      (t.flip (1 : B))
      (LinearMap.ext fun (c : C) => by
        show c * g 1 = c
        rw [map_one, mul_one])
      (by
        apply Bimodule.Tensor.ext
        apply LinearMap.ext; intro (c : C); apply LinearMap.ext; intro (b : B)
        show t (c * g b : C) (1 : B) = t c b
        rw [show (c * g b : C) = (restrictRight g).str.rsmul (op b) c from rfl,
          Bimodule.tmul_rsmul]
        show t c (b * 1 : B) = t c b
        rw [mul_one])
  refine ⟨BimoduleCat.isoMk
    (M := BimoduleCat.of ((restrictRight g).str.tensor (restrictRight f).str))
    (N := restrictRight (g.comp f)) e₀ ⟨fun c z => ?_, fun a z => ?_⟩, fun c b => rfl⟩
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul c' b =>
      show (c * c' : C) * g b = c * (c' * g b)
      rw [mul_assoc]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  · induction z using Bimodule.Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul c b =>
      show (c : C) * g (b * f a.unop : B) = c * g b * g (f a.unop)
      rw [map_mul, mul_assoc]
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-! ### Linearity over the ground ring, and when the tensor product is a right adjoint -/

section GroundRing

open scoped TensorProduct

variable {k R S : Type} [CommRing k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]

/-- The functor `M ⊗_R (–)` commutes with the tensor product by modules over the ground ring:
`M ⊗_R (N ⊗ V) ≅ (M ⊗_R N) ⊗ V`, an element `m ⊗ (n ⊗ v)` going to `(m ⊗ n) ⊗ v`, natural in
`N` and `V`. -/
theorem tensor_scalar_iso (M : BimoduleCat k S R) :
    ∃ η : ∀ (N : BimoduleCat k R k) (V : Type) [AddCommGroup V] [Module k V],
        BimoduleCat.of (M.str.tensor (BimoduleCat.tensorScalar N V).str) ≅
          BimoduleCat.tensorScalar (BimoduleCat.of (M.str.tensor N.str)) V,
      (∀ (N : BimoduleCat k R k) (V : Type) [AddCommGroup V] [Module k V] m (n : N.carrier) (v : V),
        (η N V).hom (Bimodule.tmul M.str (BimoduleCat.tensorScalar N V).str m (n ⊗ₜ[k] v)) =
          Bimodule.tmul M.str N.str m n ⊗ₜ[k] v) ∧
      ∀ (N N' : BimoduleCat k R k) (f : N ⟶ N') (V W : Type) [AddCommGroup V] [Module k V]
        [AddCommGroup W] [Module k W] (g : V →ₗ[k] W),
        BimoduleCat.whiskerLeft M (BimoduleCat.tensorScalarMap f g) ≫ (η N' W).hom =
          (η N V).hom ≫ BimoduleCat.tensorScalarMap (BimoduleCat.whiskerLeft M f) g :=
  ⟨fun N V _ _ => BimoduleCat.scalarIso M N V, fun _ _ _ _ _ _ _ => rfl,
    fun N N' f V W _ _ _ _ g => BimoduleCat.scalarIso_naturality M N V f g⟩

/-- The coherence of this linearity at `V = k`: it is the identity, `N ⊗ k` being identified
with `N`. -/
theorem tensor_scalar_iso_ground (M : BimoduleCat k S R) (N : BimoduleCat k R k) :
    (BimoduleCat.scalarIso M N k).hom ≫
        (BimoduleCat.scalarRid (BimoduleCat.tensorObj M N)).hom =
      BimoduleCat.whiskerLeft M (BimoduleCat.scalarRid N).hom :=
  BimoduleCat.scalarIso_rid M N

/-- The coherence of this linearity for `V ⊗ W`: it is the one for `W` followed by the one for
`V`, the two bracketings being identified. -/
theorem tensor_scalar_iso_tensor (M : BimoduleCat k S R) (N : BimoduleCat k R k) (V W : Type)
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (m : M.carrier) (n : N.carrier)
    (v : V) (w : W) :
    BimoduleCat.tensorScalarMap (BimoduleCat.scalarIso M N V).hom (LinearMap.id : W →ₗ[k] W)
        ((BimoduleCat.scalarIso M (BimoduleCat.tensorScalar N V) W).hom
          (Bimodule.tmul M.str (BimoduleCat.tensorScalar (BimoduleCat.tensorScalar N V) W).str m
            ((n ⊗ₜ[k] v) ⊗ₜ[k] w))) =
      (TensorProduct.assoc k (Bimodule.Tensor M.str N.str) V W).symm
        ((BimoduleCat.scalarIso M N (V ⊗[k] W)).hom
          (Bimodule.tmul M.str (BimoduleCat.tensorScalar N (V ⊗[k] W)).str m
            (n ⊗ₜ[k] (v ⊗ₜ[k] w)))) :=
  BimoduleCat.scalarIso_assoc M N V W m n v w

/-- The source's criterion: for an `(S, R)`-bimodule `M`, the functor `M ⊗_R (–)` on left modules
is a right adjoint exactly when `M` is finitely generated and projective as a right
`R`-module. -/
theorem isRightAdjoint_tensor_iff (M : BimoduleCat k S R) :
    (BimoduleCat.tensorLeft M).IsRightAdjoint ↔
      @Module.Finite Rᵐᵒᵖ M.carrier _ _ (Module.compHom M.carrier M.str.rsmul.toRingHom) ∧
      @Module.Projective Rᵐᵒᵖ _ M.carrier _ (Module.compHom M.carrier M.str.rsmul.toRingHom) :=
  BimoduleCat.isRightAdjoint_tensorLeft_iff_finite_projective M

end GroundRing

/-- Tensoring with the column vectors, a `(Mat₂ ℚ, ℚ)`-bimodule, is a right adjoint. -/
theorem isRightAdjoint_columns : (BimoduleCat.tensorLeft columns).IsRightAdjoint := by
  refine (BimoduleCat.isRightAdjoint_tensorLeft_iff columns).2
    ⟨⟨2, fun i => (Pi.single i 1 : Fin 2 → ℚ),
      fun i => ⟨LinearMap.proj i, fun r (v : Fin 2 → ℚ) => ?_⟩, fun (v : Fin 2 → ℚ) => ?_⟩⟩
  · show (r • v) i = v i * r
    simp [mul_comm]
  · show ∑ i, v i • (Pi.single i 1 : Fin 2 → ℚ) = v
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two]

/-- Tensoring with the rational polynomials over the rationals is not a right adjoint: a finite
dual basis would make them finite-dimensional. -/
theorem not_isRightAdjoint_polynomial :
    ¬ (BimoduleCat.tensorLeft (restrictRight (Algebra.ofId ℚ (Polynomial ℚ)))).IsRightAdjoint := by
  intro h
  obtain ⟨b⟩ := (BimoduleCat.isRightAdjoint_tensorLeft_iff _).1 h
  refine Polynomial.not_finite (R := ℚ) ⟨⟨Finset.univ.image b.x, eq_top_iff.2 fun p _ => ?_⟩⟩
  rw [← b.sum_eq p]
  refine sum_mem fun i _ => ?_
  have e : ∀ (q : Polynomial ℚ) (c : ℚ),
      (restrictRight (Algebra.ofId ℚ (Polynomial ℚ))).str.rsmul (op c) q = c • q := fun q c => by
    show q * algebraMap ℚ (Polynomial ℚ) c = c • q
    rw [Algebra.smul_def, mul_comm]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Morita.BimoduleCatSanity
