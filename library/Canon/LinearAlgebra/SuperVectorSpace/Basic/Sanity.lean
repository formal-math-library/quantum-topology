import Canon.LinearAlgebra.SuperVectorSpace.Basic
import Mathlib.RepresentationTheory.Character

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CategoryTheory.SuperVect

variable (k : Type u) [Field k]

/-- The graded object `k^{m|n}` (`k^m` in degree `0`, `k^n` in degree `1`). -/
def superSpaceG (m n : ℕ) : GradedObject (ZMod 2) (ModuleCat.{u} k) :=
  fun i => ModuleCat.of k (Fin (if i = 0 then m else n) → k)

/-- `k^{m|n}` as a super vector space. -/
def superSpace (m n : ℕ) : SuperVect k := superSpaceG k m n

/-- The even endomorphism of `k^{m|n}` acting by `a` on `k^m` and by `b` on `k^n`. -/
def scalarEnd (m n : ℕ) (a b : k) : superSpace k m n ⟶ superSpace k m n :=
  (fun i => ModuleCat.ofHom ((if i = 0 then a else b) • LinearMap.id) :
    ∀ i, superSpaceG k m n i ⟶ superSpaceG k m n i)

/-- The super vector space with both parts `k^{(ℕ)}`. -/
def infiniteSpace : SuperVect k :=
  (fun _ => ModuleCat.of k (ℕ →₀ k) : GradedObject (ZMod 2) (ModuleCat.{u} k))

variable {k}

/-- `1 ≠ 0` in `ZMod 2`. -/
lemma svBasic_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- The supertrace of the identity of `k^{m|n}` is its superdimension `m - n`. -/
theorem supertrace_id_superSpace (m n : ℕ) :
    supertrace (𝟙 (superSpace k m n)) = (m : k) - n := by
  show LinearMap.trace k (Fin (if (0 : ZMod 2) = 0 then m else n) → k) LinearMap.id -
    LinearMap.trace k (Fin (if (1 : ZMod 2) = 0 then m else n) → k) LinearMap.id = _
  rw [LinearMap.trace_id, LinearMap.trace_id, Module.finrank_fin_fun, Module.finrank_fin_fun,
    if_pos rfl, if_neg CategoryTheory.SuperVect.svBasic_one_ne_zero]

/-- The supertrace of the endomorphism `a ⊕ b` of `k^{m|n}` is `m a - n b`. -/
theorem supertrace_scalarEnd (m n : ℕ) (a b : k) :
    supertrace (scalarEnd k m n a b) = m * a - n * b := by
  show LinearMap.trace k (Fin (if (0 : ZMod 2) = 0 then m else n) → k)
      ((if (0 : ZMod 2) = 0 then a else b) • LinearMap.id) -
    LinearMap.trace k (Fin (if (1 : ZMod 2) = 0 then m else n) → k)
      ((if (1 : ZMod 2) = 0 then a else b) • LinearMap.id) = _
  rw [map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id, Module.finrank_fin_fun,
    Module.finrank_fin_fun, if_pos rfl, if_pos rfl,
    if_neg CategoryTheory.SuperVect.svBasic_one_ne_zero,
    if_neg CategoryTheory.SuperVect.svBasic_one_ne_zero, smul_eq_mul, smul_eq_mul, mul_comm a,
    mul_comm b]

/-- `k^{m|n}` is an object of `Mod_k^ε`. -/
theorem isFinite_superSpace (m n : ℕ) : isFinite k (superSpace k m n) := fun i =>
  inferInstanceAs (Module.Finite k (Fin (if i = 0 then m else n) → k))

/-- Non-instance: `k^{(ℕ)|(ℕ)}` is not an object of `Mod_k^ε`. -/
theorem not_isFinite_infiniteSpace : ¬ isFinite k (infiniteSpace k) := by
  intro h
  have h1 : Module.Finite k (ℕ →₀ k) := h 1
  rcases Module.finite_finsupp_self_iff.1 h1 with h2 | h2
  · exact not_subsingleton k h2
  · exact @not_finite ℕ _ h2

/-- `X` is an object of `Mod_k^ε` iff the total module `X₀ ⊕ X₁ = ⨁ᵢ Xᵢ` is finitely generated
over `k`. -/
theorem isFinite_iff_finite_directSum (X : GradedObject (ZMod 2) (ModuleCat.{u} k)) :
    isFinite k X ↔ Module.Finite k (DirectSum (ZMod 2) fun i => X i) := by
  classical
  constructor
  · intro h
    have : ∀ i, Module.Finite k (X i) := h
    infer_instance
  · intro h i
    exact Module.Finite.of_surjective (DirectSum.component k (ZMod 2) (fun i => X i) i)
      fun x => ⟨DirectSum.lof k (ZMod 2) (fun i => X i) i x, by rw [DirectSum.component.lof_self]⟩

end CategoryTheory.SuperVect

/-- The Koszul sign rule (Mathlib's `gradedComm`, `ι = ZMod 2`) on two odd vectors:
`a ⊗ b ↦ -(b ⊗ a)`. -/
theorem TensorProduct.gradedComm_odd_odd {R : Type*} [CommRing R] (𝒜 ℬ : ZMod 2 → Type*)
    [∀ i, AddCommGroup (𝒜 i)] [∀ i, AddCommGroup (ℬ i)] [∀ i, Module R (𝒜 i)]
    [∀ i, Module R (ℬ i)] (a : 𝒜 1) (b : ℬ 1) :
    TensorProduct.gradedComm R 𝒜 ℬ (DirectSum.lof R _ 𝒜 1 a ⊗ₜ DirectSum.lof R _ ℬ 1 b) =
      -(DirectSum.lof R _ ℬ 1 b ⊗ₜ DirectSum.lof R _ 𝒜 1 a) := by
  rw [TensorProduct.gradedComm_of_tmul_of, mul_one, uzpow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul]

/-- For `B` with two elements, each identification `ε(B) → ℤ` is an isomorphism. -/
theorem epsilonGroup.eval_bijective {B : Type*} (hB : Nat.card B = 2) (b : B) :
    Function.Bijective (epsilonGroup.eval b) := by
  classical
  obtain ⟨c, _, hcu⟩ := (Nat.card_eq_two_iff' b).1 hB
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_),
    fun n => ⟨⟨fun x => if x = b then n else -n, ?_⟩, if_pos rfl⟩⟩
  · show f.1 x = 0
    by_cases hx : x = b
    · subst hx
      exact hf
    · rw [f.2 b x (Ne.symm hx), show f.1 b = 0 from hf, neg_zero]
  · intro x x' hxx'
    dsimp only
    by_cases hx : x = b
    · subst hx
      rw [if_neg (Ne.symm hxx'), if_pos rfl]
    · by_cases hx' : x' = b
      · rw [if_pos hx', if_neg hx, neg_neg]
      · exact absurd ((hcu x hx).trans (hcu x' hx').symm) hxx'

/-- The two identifications `ε(B) → ℤ` are opposite: `f b' = -f b` for `b ≠ b'`. -/
theorem epsilonGroup.eval_eq_neg_eval {B : Type*} {b b' : B} (h : b ≠ b') (f : epsilonGroup B) :
    epsilonGroup.eval b' f = -epsilonGroup.eval b f :=
  f.2 b b' h

/-- Non-instance: the constant function `1` on `B = Bool` is not in `ε(B)`. -/
theorem epsilonGroup.const_one_not_mem : (fun _ => 1 : Bool → ℤ) ∉ epsilonGroup Bool := by
  intro h
  exact absurd (h false true (by decide)) (by decide)

namespace FiniteField

variable {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- The character of the line `E(ψ)` is `ψ`. -/
theorem character_ofCharacter {G : Type u} [Monoid G] (ψ : G →* Eˣ) (g : G) :
    (FDRep.ofCharacter ψ).character g = ψ g := by
  show LinearMap.trace E E (Algebra.lmul E E (ψ g : E)) = _
  rw [← Algebra.trace_apply, Algebra.trace_self_apply]

/-- The term of `Qℓ(a,b]` in degree `-b` is the line `Qℓ(a/2) = E(χ^a)`. -/
def halfTwistShiftXIso (χ : HalfTateCharacter E K Ω) (a b : ℤ) :
    (halfTwistShift χ a b).X (-b) ≅ FDRep.ofCharacter (χ.toMonoidHom ^ a) :=
  ((HomologicalComplex.single (FDRep E Gal(Ω/K)) (ComplexShape.up ℤ) 0).obj
    (FDRep.ofCharacter (χ.toMonoidHom ^ a))).XIsoOfEq (neg_add_cancel b) ≪≫
    HomologicalComplex.singleObjXSelf _ _ _

/-- The geometric Frobenius acts on the term of `Qℓ(a,b]` in degree `-b` by `χ(F)^a`. -/
theorem halfTwistShift_geomFrobeniusTrace (χ : HalfTateCharacter E K Ω) (a b : ℤ) :
    Representation.geomFrobeniusTrace ((halfTwistShift χ a b).X (-b)).ρ =
      (χ.toMonoidHom (geomFrobenius K Ω) : E) ^ a := by
  refine (congrFun (FDRep.char_iso (halfTwistShiftXIso χ a b)) (geomFrobenius K Ω)).trans ?_
  rw [character_ofCharacter]
  simp

/-- On `Qℓ(2,0]` the geometric Frobenius acts by `q⁻¹`, as on the integral Tate twist `Qℓ(1)`
(at `F` only: a half Tate character is not tied to `Qℓ(1)` off the powers of `F`). -/
theorem halfTwistShift_two_zero (χ : HalfTateCharacter E K Ω) :
    Representation.geomFrobeniusTrace ((halfTwistShift χ 2 0).X 0).ρ = (Fintype.card K : E)⁻¹ := by
  have h := halfTwistShift_geomFrobeniusTrace χ 2 0
  rw [neg_zero] at h
  rw [h, ← χ.sq_geomFrobenius]
  norm_cast

/-- `Qℓ(1,0]` is a half twist: the square of the Frobenius eigenvalue is `q⁻¹`. -/
theorem halfTwistShift_one_zero_sq (χ : HalfTateCharacter E K Ω) :
    Representation.geomFrobeniusTrace ((halfTwistShift χ 1 0).X 0).ρ ^ 2 =
      (Fintype.card K : E)⁻¹ := by
  have h := halfTwistShift_geomFrobeniusTrace χ 1 0
  rw [neg_zero] at h
  rw [h, zpow_one, χ.sq_geomFrobenius]

/-- `Qℓ(a,b]` is concentrated in degree `-b`. -/
theorem isZero_halfTwistShift_X (χ : HalfTateCharacter E K Ω) (a b i : ℤ) (h : i ≠ -b) :
    Limits.IsZero ((halfTwistShift χ a b).X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (i + b) (by omega)

/-- Dictionary: on the term of `Qℓ(a,b]` in degree `-b` the geometric Frobenius acts by
`χ(F)^a`, a square root of `q^{-a}`. -/
theorem halfTwistShift_geomFrobeniusTrace_sq (χ : HalfTateCharacter E K Ω) (a b : ℤ) :
    Representation.geomFrobeniusTrace ((halfTwistShift χ a b).X (-b)).ρ ^ 2 =
      ((Fintype.card K : E)⁻¹) ^ a := by
  rw [halfTwistShift_geomFrobeniusTrace, ← χ.sq_geomFrobenius, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

/-- Edge: `Qℓ(0,0]` is the trivial line in degree `0`: the geometric Frobenius acts by `1`. -/
theorem halfTwistShift_zero_zero (χ : HalfTateCharacter E K Ω) :
    Representation.geomFrobeniusTrace ((halfTwistShift χ 0 0).X 0).ρ = 1 := by
  have h := halfTwistShift_geomFrobeniusTrace χ 0 0
  rw [neg_zero] at h
  rw [h, zpow_zero]

end FiniteField
