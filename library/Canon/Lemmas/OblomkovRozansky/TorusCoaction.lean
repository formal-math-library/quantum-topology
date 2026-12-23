import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.MatrixFactorization.Equivariant.Group
import Canon.OblomkovRozansky.FreeHilbert
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Rational representations of the torus as coactions

The regular functions on `T_sc = ℂˣ × ℂˣ` are the Hopf algebra `ℂ[T;T⁻¹] ⊗ ℂ[T;T⁻¹]`, and a rational
representation of `T_sc` is a coaction of it: the vector `v` goes to the regular map `t ↦ t⁻¹ v`.

## Main definitions and results

* `OblomkovRozansky.torusEval t`, `OblomkovRozansky.torusValue t`: the value at `t` of a regular
  function and of a regular map to a vector space; `torusValue_ext`, `exists_torusValue`: these are
  the regular maps.
* `OblomkovRozansky.torusCoaction`: the coaction of a rational representation, with its laws
  `counit_torusCoaction` and `coassoc_torusCoaction`.
* `OblomkovRozansky.torusCoactionHom`: for an algebra the coaction is a map of algebras.
-/

noncomputable section

open MatrixFactorization LaurentPolynomial TensorProduct

namespace OblomkovRozansky

variable {n : ℕ}

/-- The regular functions on `ℂˣ × ℂˣ`. -/
abbrev TorusRing : Type :=
  ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹]

/-- The monomials are a basis. -/
def torusBasis : Module.Basis (ℤ × ℤ) ℂ TorusRing :=
  (AddMonoidAlgebra.basis ℤ ℂ).tensorProduct (AddMonoidAlgebra.basis ℤ ℂ)

theorem torusBasis_apply (i : ℤ × ℤ) : torusBasis i = T i.1 ⊗ₜ T i.2 := by
  rw [torusBasis, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply,
    AddMonoidAlgebra.basis_apply]
  rfl

/-- The value of a Laurent polynomial. -/
def laurentEval (u : ℂˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ where
  toRingHom := eval₂ (RingHom.id ℂ) u
  commutes' r := by simp [LaurentPolynomial.algebraMap_apply]

theorem laurentEval_C_mul_T (u : ℂˣ) (a : ℂ) (i : ℤ) :
    laurentEval u (C a * T i) = a * (u ^ i : ℂˣ) :=
  eval₂_C_mul_T _ _ a i

/-- The value of a regular function on `T_sc`. -/
def torusEval (t : EquivGroup Unit n 0) : TorusRing →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (laurentEval t.2.2.1) (laurentEval t.2.2.2) fun _ _ => Commute.all _ _

theorem torusEval_tmul (t : EquivGroup Unit n 0) (p q : ℂ[T;T⁻¹]) :
    torusEval t (p ⊗ₜ q) = laurentEval t.2.2.1 p * laurentEval t.2.2.2 q :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem torusEval_T (t : EquivGroup Unit n 0) (i j : ℤ) :
    torusEval t (T i ⊗ₜ T j) = (t.2.2.1 ^ i * t.2.2.2 ^ j : ℂˣ) := by
  have e (u : ℂˣ) (i : ℤ) : laurentEval u (T i) = (u ^ i : ℂˣ) := by
    simpa using laurentEval_C_mul_T u 1 i
  rw [torusEval_tmul, e, e, Units.val_mul]

variable (n) in
/-- The regular functions on `T_sc` as functions. -/
def torusFunctions : TorusRing →ₐ[ℂ] (EquivGroup Unit n 0 → ℂ) :=
  AlgHom.pi torusEval

/-- The character `λ ^ i μ ^ j` of `T_sc`. -/
def torusCharacter (i : ℤ × ℤ) : EquivGroup Unit n 0 →* ℂ where
  toFun t := (t.2.2.1 ^ i.1 * t.2.2.2 ^ i.2 : ℂˣ)
  map_one' := by simp
  map_mul' s t := by simp [mul_zpow]; ring

theorem torusCharacter_injective : Function.Injective (torusCharacter (n := n)) := fun i j h => by
  have h₂ : Function.Injective fun k : ℤ => (2 : ℂ) ^ k := fun k l h =>
    zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num)
      (Complex.ofReal_injective (by simpa using! h))
  have h₁ := DFunLike.congr_fun h (1, 1, Units.mk0 2 two_ne_zero, 1)
  have h₃ := DFunLike.congr_fun h (1, 1, 1, Units.mk0 2 two_ne_zero)
  exact Prod.ext (h₂ (by simpa [torusCharacter] using h₁)) (h₂ (by simpa [torusCharacter] using h₃))

theorem torusFunctions_injective : Function.Injective (torusFunctions n) := by
  have hb (i : ℤ × ℤ) : torusFunctions n (torusBasis i) = torusCharacter i :=
    funext fun t => (congrArg (torusEval t) (torusBasis_apply i)).trans (torusEval_T t _ _)
  have h := (linearIndependent_monoidHom (EquivGroup Unit n 0) ℂ).comp _ torusCharacter_injective
  refine (injective_iff_map_eq_zero _).2 fun x hx =>
    torusBasis.repr.map_eq_zero_iff.1 ?_
  refine linearIndependent_iff.1 h _ (Eq.trans ?_ hx)
  conv_rhs => rw [← torusBasis.linearCombination_repr x]
  refine Eq.trans ?_ (Finsupp.apply_linearCombination ℂ (torusFunctions n).toLinearMap _ _).symm
  exact congrArg (fun f => Finsupp.linearCombination ℂ f (torusBasis.repr x))
    (funext fun i => (hb i).symm)

theorem range_torusFunctions :
    (torusFunctions n).range = equivGroupRing unitFunctions n 0 := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · have hz (u : EquivGroup Unit n 0 → ℂˣ)
        (hu : (fun t => (u t : ℂ)) ∈ equivGroupRing unitFunctions n 0)
        (hv : (fun t => (u t : ℂ)⁻¹) ∈ equivGroupRing unitFunctions n 0) (p : ℂ[T;T⁻¹]) :
        (fun t => laurentEval (u t) p) ∈ equivGroupRing unitFunctions n 0 := by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add]
        exact add_mem hp hq
      | C_mul_T i a =>
        simp only [laurentEval_C_mul_T]
        refine Subalgebra.smul_mem _ (x := fun t => ((u t ^ i : ℂˣ) : ℂ)) ?_ a
        cases i with
        | ofNat k => simpa using! pow_mem hu k
        | negSucc k =>
          convert pow_mem hv (k + 1) using 1
          exact funext fun t => by simp
    rintro _ ⟨x, rfl⟩
    refine TensorProduct.induction_on x ?_ (fun p q => ?_) fun x y hx hy => ?_
    · exact (map_zero (torusFunctions n)).symm ▸ zero_mem _
    · refine mul_mem (hz (fun t => t.2.2.1) ?_ ?_ p) (hz (fun t => t.2.2.2) ?_ ?_ q) <;>
        exact Algebra.subset_adjoin (by simp)
    · exact (map_add (torusFunctions n) x y).symm ▸ add_mem hx hy
  · rintro f (((⟨a, -, rfl⟩ | ⟨p, -⟩) | ⟨p, -⟩) | rfl | rfl | rfl | rfl)
    · exact Subalgebra.algebraMap_mem _ (a ())
    · exact p.1.elim0
    · exact p.1.elim0
    · exact ⟨T 1 ⊗ₜ T 0, funext fun t => (torusEval_T t _ _).trans (by simp)⟩
    · exact ⟨T (-1) ⊗ₜ T 0, funext fun t => (torusEval_T t _ _).trans (by simp)⟩
    · exact ⟨T 0 ⊗ₜ T 1, funext fun t => (torusEval_T t _ _).trans (by simp)⟩
    · exact ⟨T 0 ⊗ₜ T (-1), funext fun t => (torusEval_T t _ _).trans (by simp)⟩

theorem torusEval_one (x : TorusRing) :
    torusEval (1 : EquivGroup Unit n 0) x = Coalgebra.counit x := by
  refine LinearMap.congr_fun (f := (torusEval (1 : EquivGroup Unit n 0)).toLinearMap)
    (torusBasis.ext fun i => ?_) x
  rw [torusBasis_apply, TensorProduct.counit_tmul, counit_T, counit_T]
  exact (torusEval_T _ _ _).trans (by simp)

theorem torusEval_mul (s t : EquivGroup Unit n 0) (x : TorusRing) :
    torusEval (s * t) x = Algebra.TensorProduct.lift (torusEval s) (torusEval t)
      (fun _ _ => Commute.all _ _) (Coalgebra.comul x) := by
  refine LinearMap.congr_fun (f := (torusEval (s * t)).toLinearMap)
    (g := (Algebra.TensorProduct.lift (torusEval s) (torusEval t)
      fun _ _ => Commute.all _ _).toLinearMap ∘ₗ Coalgebra.comul) (torusBasis.ext fun i => ?_) x
  rw [torusBasis_apply, LinearMap.comp_apply, TensorProduct.comul_tmul, comul_T, comul_T,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, torusEval_T, torusEval_T,
    torusEval_T, ← Units.val_mul]
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_mul_mul_comm]

/-! ### Values of functions with values in a vector space -/

section Value

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The value of a regular map from `T_sc` to a vector space. -/
def torusValue (t : EquivGroup Unit n 0) : TorusRing ⊗[ℂ] V →ₗ[ℂ] V :=
  TensorProduct.lid ℂ V ∘ₗ (torusEval t).toLinearMap.rTensor V

theorem torusValue_tmul (t : EquivGroup Unit n 0) (x : TorusRing) (v : V) :
    torusValue t (x ⊗ₜ v) = torusEval t x • v :=
  rfl

/-- The regular functions on `T_sc`. -/
def torusEquiv : TorusRing ≃ₐ[ℂ] (torusFunctions n).range :=
  AlgEquiv.ofInjective _ torusFunctions_injective

theorem tensorToMaps_torusEquiv (x : TorusRing ⊗[ℂ] V) (t : EquivGroup Unit n 0) :
    tensorToMaps (torusFunctions n).range V
      (LinearEquiv.rTensor V (torusEquiv (n := n)).toLinearEquiv x) t = torusValue t x := by
  refine TensorProduct.induction_on x ?_ (fun p v => rfl) fun x y hx hy => ?_
  · simp
  · rw [map_add, map_add, map_add, ← hx, ← hy]
    rfl

theorem torusValue_ext {x y : TorusRing ⊗[ℂ] V}
    (h : ∀ t : EquivGroup Unit n 0, torusValue t x = torusValue t y) : x = y := by
  refine (LinearEquiv.rTensor V (torusEquiv (n := n)).toLinearEquiv).injective
    (tensorToMaps_injective (funext fun t => ?_))
  rw [tensorToMaps_torusEquiv, tensorToMaps_torusEquiv, h]

theorem exists_torusValue {f : EquivGroup Unit n 0 → V}
    (hf : f ∈ regularMaps (equivGroupRing unitFunctions n 0) V) :
    ∃ x : TorusRing ⊗[ℂ] V, ∀ t, torusValue t x = f t := by
  rw [← range_torusFunctions, ← range_tensorToMaps] at hf
  obtain ⟨y, hy⟩ := hf
  refine ⟨(LinearEquiv.rTensor V (torusEquiv (n := n)).toLinearEquiv).symm y, fun t => ?_⟩
  rw [← tensorToMaps_torusEquiv, LinearEquiv.apply_symm_apply, hy]

theorem torusValue_one (x : TorusRing ⊗[ℂ] V) : torusValue (1 : EquivGroup Unit n 0) x =
    TensorProduct.lid ℂ V (Coalgebra.counit.rTensor V x) := by
  refine congrArg (TensorProduct.lid ℂ V) (LinearMap.congr_fun (congrArg _ ?_) x)
  exact LinearMap.ext torusEval_one

theorem torusValue_mul (s t : EquivGroup Unit n 0) (x : TorusRing ⊗[ℂ] V) :
    torusValue (s * t) x = torusValue t (torusValue s
      (TensorProduct.assoc ℂ TorusRing TorusRing V (Coalgebra.comul.rTensor V x))) := by
  refine TensorProduct.induction_on x ?_ (fun p v => ?_) fun x y hx hy => ?_
  · simp only [map_zero]
  · rw [torusValue_tmul, torusEval_mul, LinearMap.rTensor_tmul]
    refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) p) ?_ (fun p q => ?_)
      fun x y hx hy => ?_
    · simp only [map_zero, zero_smul, TensorProduct.zero_tmul]
    · rw [Algebra.TensorProduct.lift_tmul, TensorProduct.assoc_tmul, torusValue_tmul, map_smul,
        torusValue_tmul, mul_smul]
    · rw [map_add, add_smul, hx, hy, TensorProduct.add_tmul, map_add, map_add, map_add]
  · simp only [map_add, hx, hy]

end Value

/-! ### Rational representations -/

section Coaction

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (EquivGroup Unit n 0) V}

theorem exists_torusCoaction (hρ : IsRationalRep unitFunctions ρ) :
    ∃ c : V →ₗ[ℂ] TorusRing ⊗[ℂ] V, ∀ t v, torusValue t (c v) = ρ t⁻¹ v := by
  have h (v : V) : (fun t => ρ t⁻¹ v) ∈ regularMaps (equivGroupRing unitFunctions n 0) V :=
    comp_mem_regularMaps (·⁻¹) (fun _ ha => MatrixFactorization.inv_mem_equivGroupRing
      (fun _ _ => Algebra.mem_top) ha) (hρ v)
  choose c hc using fun v => exists_torusValue (h v)
  exact ⟨{
    toFun := c
    map_add' := fun v w => torusValue_ext fun t => by rw [map_add, hc, hc, hc, map_add]
    map_smul' := fun a v => torusValue_ext fun t => by
      rw [map_smul, hc, hc, map_smul, RingHom.id_apply] }, fun t v => hc v t⟩

/-- **The coaction of a rational representation** of `T_sc`: the regular map `t ↦ t⁻¹ v`. -/
def torusCoaction (hρ : IsRationalRep unitFunctions ρ) : V →ₗ[ℂ] TorusRing ⊗[ℂ] V :=
  (exists_torusCoaction hρ).choose

variable (hρ : IsRationalRep unitFunctions ρ)

theorem torusValue_torusCoaction (t : EquivGroup Unit n 0) (v : V) :
    torusValue t (torusCoaction hρ v) = ρ t⁻¹ v :=
  (exists_torusCoaction hρ).choose_spec t v

theorem counit_torusCoaction (v : V) :
    TensorProduct.lid ℂ V (Coalgebra.counit.rTensor V (torusCoaction hρ v)) = v := by
  rw [← torusValue_one (n := n), torusValue_torusCoaction, inv_one, map_one]
  rfl

theorem torusValue_lTensor {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (t : EquivGroup Unit n 0) (x : TorusRing ⊗[ℂ] V) :
    torusValue t (f.lTensor TorusRing x) = f (torusValue t x) := by
  refine TensorProduct.induction_on x ?_ (fun p v => ?_) fun x y hx hy => ?_
  · simp only [map_zero]
  · rw [LinearMap.lTensor_tmul, torusValue_tmul, torusValue_tmul, map_smul]
  · simp only [map_add, hx, hy]

theorem coassoc_torusCoaction (v : V) : TensorProduct.assoc ℂ TorusRing TorusRing V
    (Coalgebra.comul.rTensor V (torusCoaction hρ v)) =
      (torusCoaction hρ).lTensor TorusRing (torusCoaction hρ v) := by
  refine torusValue_ext fun s : EquivGroup Unit n 0 =>
    torusValue_ext fun t : EquivGroup Unit n 0 => ?_
  rw [← torusValue_mul, torusValue_lTensor, torusValue_torusCoaction, torusValue_torusCoaction,
    torusValue_torusCoaction, mul_inv_rev, map_mul]
  rfl

end Coaction

section Algebra

variable {A : Type} [CommRing A] [Algebra ℂ A] {ρ : Representation ℂ (EquivGroup Unit n 0) A}

theorem torusValue_mul_apply (t : EquivGroup Unit n 0) (x y : TorusRing ⊗[ℂ] A) :
    torusValue t (x * y) = torusValue t x * torusValue t y := by
  let f : TorusRing ⊗[ℂ] A →ₐ[ℂ] A := Algebra.TensorProduct.lift
    ((Algebra.ofId ℂ A).comp (torusEval t)) (AlgHom.id ℂ A) fun _ _ => Commute.all _ _
  have h : torusValue t = f.toLinearMap := TensorProduct.ext' fun p a => by
    rw [torusValue_tmul, Algebra.smul_def]
    exact (Algebra.TensorProduct.lift_tmul ((Algebra.ofId ℂ A).comp (torusEval t))
      (AlgHom.id ℂ A) (fun _ _ => Commute.all _ _) p a).symm
  rw [h]
  exact map_mul f x y

/-- The coaction on an algebra on which `T_sc` acts by automorphisms. -/
def torusCoactionHom (hρ : IsRationalRep unitFunctions ρ) (h₁ : ∀ t, ρ t 1 = 1)
    (h₂ : ∀ t a b, ρ t (a * b) = ρ t a * ρ t b) : A →ₐ[ℂ] TorusRing ⊗[ℂ] A :=
  AlgHom.ofLinearMap (torusCoaction hρ)
    (torusValue_ext fun t => by
      rw [torusValue_torusCoaction, h₁, Algebra.TensorProduct.one_def, torusValue_tmul, map_one,
        one_smul])
    fun a b => torusValue_ext fun t => by
      rw [torusValue_mul_apply, torusValue_torusCoaction, torusValue_torusCoaction,
        torusValue_torusCoaction, h₂]

end Algebra

end OblomkovRozansky
