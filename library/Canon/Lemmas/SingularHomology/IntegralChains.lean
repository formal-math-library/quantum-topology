import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral chains of a simplicial set and chains with coefficients

For a simplicial set `S` the free abelian groups `S _⦋n⦌ →₀ ℤ` with the alternating sum of the
face maps are the classical integral chains of `S`.  Mathlib's `SSet.chainComplex` is more
general: it takes coefficients in an object `R` of a preadditive category with coproducts, and its
chain objects are coproducts of copies of `R`.

The first part of this file lets integral matrices act on such coproducts.  For a type `S`, the
coproduct `∐ fun _ : S => R` plays the role of the free module on `S` with coefficients in `R`.
An additive map `(S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)` between free abelian groups is a column-finite integral
matrix, and such a matrix acts on these coproducts (`SingularHomology.freeMap`), functorially and
additively.

The second part names the integral boundary operator (`SingularHomology.intBoundary`) and the
morphism between chain objects with coefficients induced by an operator on integral chains
(`SingularHomology.ofInt`).  The differential of `S.chainComplex R` and the chain maps induced by
maps of simplicial sets are of this form.  Operators on chains and identities between them
(boundary, barycentric subdivision, chain homotopies) can thus be built and checked on integral
chains, where `Finsupp` is available, and then carried over to all coefficients, which is the
generality of Mathlib's `AlgebraicTopology.singularChainComplexFunctor`.

It also names the operator `1 - ∂ D - D ∂` attached to a family `D` of degree-raising operators
on integral chains (`SingularHomology.intDefect`).
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite

namespace SingularHomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

section FreeMap

variable (R : C)



/-- The morphism `R ⟶ ∐ fun _ : S => R` attached to an integral chain `c` on `S`: the sum of the
coproduct inclusions, weighted by the coefficients of `c`. -/
noncomputable def chainHom {S : Type w} (c : S →₀ ℤ) : R ⟶ ∐ fun _ : S => R :=
  c.sum fun s n => n • Sigma.ι (fun _ : S => R) s

/-- `chainHom` of a basis element is the corresponding multiple of the coproduct inclusion. -/
theorem chainHom_single {S : Type w} (s : S) (n : ℤ) :
    chainHom R (Finsupp.single s n) = n • Sigma.ι (fun _ : S => R) s := by
  simp [chainHom]

/-- `chainHom` is additive in the chain. -/
theorem chainHom_add {S : Type w} (c d : S →₀ ℤ) :
    chainHom R (c + d) = chainHom R c + chainHom R d := by
  unfold chainHom
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- `chainHom` sends the zero chain to the zero morphism. -/
theorem chainHom_zero {S : Type w} : chainHom R (0 : S →₀ ℤ) = 0 := by
  simp [chainHom]

/-- `chainHom` commutes with finite sums of chains. -/
theorem chainHom_sum {S : Type w} {ι : Type*} (s : Finset ι) (c : ι → S →₀ ℤ) :
    chainHom R (∑ i ∈ s, c i) = ∑ i ∈ s, chainHom R (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chainHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chainHom_add, ih]

/-- `chainHom` commutes with integer multiples. -/
theorem chainHom_zsmul {S : Type w} (n : ℤ) (c : S →₀ ℤ) :
    chainHom R (n • c) = n • chainHom R c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [chainHom_zero]
  | add c d hc hd => rw [smul_add, chainHom_add, chainHom_add, hc, hd, smul_add]
  | single s m =>
    rw [Finsupp.smul_single, chainHom_single, chainHom_single, smul_eq_mul, mul_smul]

/-- The morphism between coproducts of copies of `R` induced by a linear map between the free
abelian groups on the index types (a column-finite integral matrix). -/
noncomputable def freeMap {S T : Type w} (f : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    (∐ fun _ : S => R) ⟶ ∐ fun _ : T => R :=
  Sigma.desc fun s => chainHom R (f (Finsupp.single s 1))

/-- On the summand of `s`, `freeMap R f` is the morphism of the chain `f s`. -/
@[reassoc]
theorem ι_freeMap {S T : Type w} (f : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) (s : S) :
    Sigma.ι (fun _ : S => R) s ≫ freeMap R f = chainHom R (f (Finsupp.single s 1)) := by
  simp [freeMap]

/-- Composing the morphism of a chain `c` with `freeMap R f` gives the morphism of `f c`. -/
@[reassoc]
theorem chainHom_freeMap {S T : Type w} (f : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) (c : S →₀ ℤ) :
    chainHom R c ≫ freeMap R f = chainHom R (f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [chainHom_zero]
  | add c d hc hd => rw [chainHom_add, Preadditive.add_comp, hc, hd, map_add, chainHom_add]
  | single s n =>
    rw [chainHom_single, Preadditive.zsmul_comp, ι_freeMap, ← chainHom_zsmul, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `freeMap` of the identity is the identity. -/
@[simp]
theorem freeMap_id {S : Type w} : freeMap R (LinearMap.id : (S →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ)) = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_freeMap, Category.comp_id, LinearMap.id_apply, chainHom_single, one_smul]

/-- `freeMap` turns composition of linear maps into composition of morphisms. -/
@[reassoc]
theorem freeMap_comp {S T U : Type w} (f : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) (g : (T →₀ ℤ) →ₗ[ℤ] (U →₀ ℤ)) :
    freeMap R (g.comp f) = freeMap R f ≫ freeMap R g := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_freeMap, ι_freeMap_assoc, chainHom_freeMap, LinearMap.comp_apply]

/-- `freeMap` is additive. -/
theorem freeMap_add {S T : Type w} (f g : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeMap R (f + g) = freeMap R f + freeMap R g := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [Preadditive.comp_add, ι_freeMap, ι_freeMap, ι_freeMap, LinearMap.add_apply, chainHom_add]

/-- `freeMap` of the zero map is zero. -/
@[simp]
theorem freeMap_zero {S T : Type w} : freeMap R (0 : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) = 0 := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_freeMap, comp_zero, LinearMap.zero_apply, chainHom_zero]

/-- `freeMap` commutes with negation. -/
theorem freeMap_neg {S T : Type w} (f : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeMap R (-f) = -freeMap R f := by
  have h := freeMap_add R f (-f)
  rw [add_neg_cancel, freeMap_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `freeMap` commutes with subtraction. -/
theorem freeMap_sub {S T : Type w} (f g : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeMap R (f - g) = freeMap R f - freeMap R g := by
  rw [sub_eq_add_neg, freeMap_add, freeMap_neg, sub_eq_add_neg]

end FreeMap

/-- The boundary operator on integral chains of a simplicial set: the alternating sum of the
maps induced by the face maps. -/
noncomputable def intBoundary (S : SSet.{w}) (n : ℕ) : (S _⦋n + 1⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n⦌ →₀ ℤ) :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lmapDomain ℤ ℤ (S.δ i)

/-- The integral boundary of a simplex is the alternating sum of its faces. -/
theorem intBoundary_single (S : SSet.{w}) (n : ℕ) (x : S _⦋n + 1⦌) :
    intBoundary S n (Finsupp.single x 1)
      = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (S.δ i x) 1 := by
  simp [intBoundary, LinearMap.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

section OfInt

variable {S T U : SSet.{w}} (R : C) {l m n : ℕ}

/-- The morphism between chain objects with coefficients in `R` induced by a linear map between
groups of integral chains. -/
noncomputable def ofInt (f : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) :
    (S.chainComplex R).X m ⟶ (T.chainComplex R).X n :=
  freeMap R f

/-- On the summand of a simplex `x`, the morphism induced by `f` is the morphism of the chain
`f x`. -/
@[reassoc]
theorem ι_ofInt (f : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) (x : S _⦋m⦌) :
    S.ιChainComplex x ≫ ofInt R f = chainHom R (f (Finsupp.single x 1)) :=
  ι_freeMap R f x

/-- The identity on integral chains induces the identity. -/
@[simp]
theorem ofInt_id :
    ofInt R (LinearMap.id : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋m⦌ →₀ ℤ)) = 𝟙 ((S.chainComplex R).X m) :=
  freeMap_id R

/-- Composition of integral operators corresponds to composition of morphisms. -/
@[reassoc]
theorem ofInt_comp (f : (S _⦋l⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋m⦌ →₀ ℤ))
    (g : (T _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (U _⦋n⦌ →₀ ℤ)) :
    ofInt R (g ∘ₗ f) = ofInt R f ≫ ofInt R g :=
  freeMap_comp R f g

/-- `ofInt` is additive. -/
theorem ofInt_add (f g : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) :
    ofInt R (f + g) = ofInt R f + ofInt R g :=
  freeMap_add R f g

/-- `ofInt` commutes with subtraction. -/
theorem ofInt_sub (f g : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) :
    ofInt R (f - g) = ofInt R f - ofInt R g :=
  freeMap_sub R f g

/-- `ofInt` commutes with negation. -/
theorem ofInt_neg (f : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) :
    ofInt R (-f) = -ofInt R f :=
  freeMap_neg R f

/-- `ofInt` of the zero operator is zero. -/
@[simp]
theorem ofInt_zero : ofInt R (0 : (S _⦋m⦌ →₀ ℤ) →ₗ[ℤ] (T _⦋n⦌ →₀ ℤ)) = 0 :=
  freeMap_zero R

/-- The differential of the chain complex of a simplicial set with coefficients in `R` is induced
by the integral boundary operator. -/
theorem d_eq_ofInt (S : SSet.{w}) (n : ℕ) :
    (S.chainComplex R).d (n + 1) n = ofInt R (intBoundary S n) := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ιChainComplex_d, ι_ofInt, intBoundary_single, chainHom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chainHom_zsmul, chainHom_single, one_smul]
  rfl

/-- The chain map induced by a map of simplicial sets is, in each degree, induced by the map on
integral chains that sends a simplex to its image. -/
theorem chainComplexMap_f_eq_ofInt (f : S ⟶ T) (n : ℕ) :
    (SSet.chainComplexMap f R).f n = ofInt R (Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌))) := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ι_chainComplexMap_f, ι_ofInt, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    chainHom_single, one_smul]
  rfl

end OfInt

/-- The operator `1 - ∂ D - D ∂` on integral chains attached to a family `D` of operators raising
the degree by one (in degree zero it is `1 - ∂ D`).  The family `D` is a chain homotopy between
this operator and the identity. -/
noncomputable def intDefect (S : SSet.{w}) (D : ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n + 1⦌ →₀ ℤ)) :
    ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n⦌ →₀ ℤ)
  | 0 => LinearMap.id - intBoundary S 0 ∘ₗ D 0
  | n + 1 => LinearMap.id - intBoundary S (n + 1) ∘ₗ D (n + 1) - D n ∘ₗ intBoundary S n

/-- The defect operator in degree zero. -/
theorem intDefect_zero (S : SSet.{w}) (D : ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n + 1⦌ →₀ ℤ)) :
    intDefect S D 0 = LinearMap.id - intBoundary S 0 ∘ₗ D 0 :=
  rfl

/-- The defect operator in positive degrees. -/
theorem intDefect_succ (S : SSet.{w}) (D : ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n + 1⦌ →₀ ℤ)) (n : ℕ) :
    intDefect S D (n + 1)
      = LinearMap.id - intBoundary S (n + 1) ∘ₗ D (n + 1) - D n ∘ₗ intBoundary S n :=
  rfl

/-- The morphism induced by the defect operator commutes with the differential, for every
coefficient object. -/
theorem ofInt_intDefect_comp_d (S : SSet.{w}) (R : C)
    (D : ∀ n, (S _⦋n⦌ →₀ ℤ) →ₗ[ℤ] (S _⦋n + 1⦌ →₀ ℤ)) (n : ℕ) :
    ofInt R (intDefect S D (n + 1)) ≫ (S.chainComplex R).d (n + 1) n
      = (S.chainComplex R).d (n + 1) n ≫ ofInt R (intDefect S D n) := by
  rw [intDefect_succ, ofInt_sub, ofInt_sub, ofInt_comp, ofInt_comp, ofInt_id,
    ← d_eq_ofInt, ← d_eq_ofInt]
  cases n with
  | zero =>
    rw [intDefect_zero, ofInt_sub, ofInt_comp, ofInt_id, ← d_eq_ofInt]
    simp
  | succ n =>
    rw [intDefect_succ, ofInt_sub, ofInt_sub, ofInt_comp, ofInt_comp, ofInt_id,
      ← d_eq_ofInt, ← d_eq_ofInt]
    simp

end SingularHomology
