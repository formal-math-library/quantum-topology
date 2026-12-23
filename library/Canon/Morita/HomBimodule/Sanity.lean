/-
Tests for the bimodule of a homomorphism of algebras: the two actions, the identity
homomorphism, composition of homomorphisms, the maps of bimodules out of it, complex conjugation
(a bimodule on `ℂ` that is not isomorphic to the regular one), evaluation of rational
polynomials at `0`, the comparison with the companions of an isomorphism of algebras, and the
comparison with the bimodule of a homomorphism of monoid objects in the category of `k`-modules.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.Morita.BimodRestrict
import Canon.Morita.Companion
import Canon.Morita.HomBimodule

namespace Morita.HomBimoduleSanity

open CategoryTheory MulOpposite TensorProduct Bimodule BimoduleCat

/-- On `B_h`, `b` acts on the left and `a` on the right by `b · x · a = b * x * h a`. -/
theorem ofAlgHom_lsmul_rsmul (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (b x : B) (a : A) :
    (ofAlgHom h).str.lsmul b ((ofAlgHom h).str.rsmul (op a) x) = b * (x * h a) :=
  rfl

/-- The bimodule of the identity homomorphism of `A` is `A` as a bimodule over itself. -/
theorem ofAlgHom_id (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    ofAlgHom (AlgHom.id k A) = of (regular k A) :=
  rfl

/-- The bimodules of homomorphisms are compatible with composition: for `h₁ : A → B` and
`h₂ : B → C`, the map `c ⊗ b ↦ c * h₂ b` is an isomorphism of `(C, A)`-bimodules from
`C_{h₂} ⊗_B B_{h₁}` to `C_{h₂ ∘ h₁}`. -/
theorem exists_iso_ofAlgHom_comp (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (h₁ : A →ₐ[k] B) (h₂ : B →ₐ[k] C) :
    ∃ e : tensorObj (ofAlgHom h₂) (ofAlgHom h₁) ≅ ofAlgHom (h₂.comp h₁),
      ∀ (c : C) (b : B), e.hom (tmul (ofAlgHom h₂).str (ofAlgHom h₁).str c b) = c * h₂ b := by
  refine ⟨isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := (ofAlgHom h₂).str) (t := (ofAlgHom h₁).str)
        ((LinearMap.mul k C).compl₂ h₂.toLinearMap) fun b (c : C) (x : B) => by
          show c * h₂ b * h₂ x = c * h₂ (b * x)
          rw [map_mul, mul_assoc])
      ((tmul (ofAlgHom h₂).str (ofAlgHom h₁).str).flip (1 : B))
      (LinearMap.ext fun (c : C) => by
        show c * h₂ 1 = c
        rw [map_one, mul_one])
      (Tensor.ext (LinearMap.ext₂ fun (c : C) (b : B) => by
        have h := tmul_rsmul (s := (ofAlgHom h₂).str) (t := (ofAlgHom h₁).str) b c (1 : B)
        simp only [ofAlgHom_rsmul_apply, ofAlgHom_lsmul_apply, unop_op, mul_one] at h
        exact h)))
    (Tensor.isHom_of_tmul (fun c' (c : C) (b : B) => mul_assoc c' c (h₂ b))
      fun a (c : C) (b : B) => by
        show c * h₂ (b * h₁ a.unop) = c * h₂ b * h₂ (h₁ a.unop)
        rw [map_mul, mul_assoc]), fun c b => rfl⟩

/-- A map of bimodules out of `B_h` sends `1` to an element `n` with `n · a = h a · n`. -/
theorem rsmul_hom_apply_one (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (N : BimoduleCat k B A) (f : ofAlgHom h ⟶ N) (a : A) :
    N.str.rsmul (op a) (f (1 : B)) = N.str.lsmul (h a) (f (1 : B)) := by
  have h₁ := f.map_rsmul (op a) (1 : B)
  have h₂ := f.map_lsmul (h a) (1 : B)
  simp only [ofAlgHom_rsmul_apply, ofAlgHom_lsmul_apply, unop_op, one_mul, mul_one] at h₁ h₂
  rw [← h₁, ← h₂]

/-- The bimodule `B_h` is free on such an element: every element `n` of a `(B, A)`-bimodule
with `n · a = h a · n` for all `a` is the image of `1` under exactly one map of bimodules out of
`B_h`. -/
theorem existsUnique_hom_apply_one (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (N : BimoduleCat k B A) (n : N.carrier)
    (hn : ∀ a, N.str.rsmul (op a) n = N.str.lsmul (h a) n) :
    ∃! f : ofAlgHom h ⟶ N, f (1 : B) = n := by
  refine ⟨Hom.mk' (N.str.lsmul.toLinearMap.flip n) ⟨fun b (x : B) => ?_, fun a (x : B) => ?_⟩,
    ?_, ?_⟩
  · show N.str.lsmul (b * x) n = N.str.lsmul b (N.str.lsmul x n)
    rw [map_mul, Module.End.mul_apply]
  · show N.str.lsmul (x * h a.unop) n = N.str.rsmul a (N.str.lsmul x n)
    rw [map_mul, Module.End.mul_apply, ← hn a.unop, op_unop, N.str.lsmul_rsmul]
  · show N.str.lsmul 1 n = n
    rw [map_one, Module.End.one_apply]
  · rintro g rfl
    refine Hom.ext (LinearMap.ext fun (x : B) => ?_)
    have h₁ := g.map_lsmul x (1 : B)
    simp only [ofAlgHom_lsmul_apply, mul_one] at h₁
    exact h₁

/-- On the bimodule of complex conjugation, `i` acts on `1` from the right by `1 · i = -i`. -/
theorem ofAlgHom_conj_rsmul_I :
    (ofAlgHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)).str.rsmul (op Complex.I) (1 : ℂ) = -Complex.I := by
  show (1 : ℂ) * Complex.conjAe Complex.I = -Complex.I
  rw [Complex.conjAe_coe, Complex.conj_I, one_mul]

/-- The `ℝ`-module underlying the bimodule of complex conjugation has dimension `2`: it is
`ℂ`. -/
theorem finrank_ofAlgHom_conj :
    Module.finrank ℝ (ofAlgHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)).carrier = 2 :=
  Complex.finrank_real_complex

/-- The bimodule of complex conjugation is not isomorphic to `ℂ` as a bimodule over itself:
the bimodule of a homomorphism depends on the homomorphism. -/
theorem not_nonempty_iso_ofAlgHom_conj :
    ¬ Nonempty (ofAlgHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) ≅ ofAlgHom (AlgHom.id ℝ ℂ)) := by
  rintro ⟨e⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, e.hom (1 : ℂ) = z := ⟨_, rfl⟩
  have h₁ := e.hom.map_rsmul (op Complex.I) (1 : ℂ)
  have h₂ := e.hom.map_lsmul (-Complex.I) (1 : ℂ)
  have h₃ : (ofAlgHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)).str.rsmul (op Complex.I) (1 : ℂ) =
      (ofAlgHom (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)).str.lsmul (-Complex.I) (1 : ℂ) :=
    ofAlgHom_conj_rsmul_I.trans (mul_one (-Complex.I)).symm
  rw [h₃, h₂, hz] at h₁
  have h₄ : -Complex.I * z = z * Complex.I := h₁
  have h₅ : (2 * Complex.I) * z = 0 := by linear_combination -h₄
  have h₆ : z = 0 :=
    (mul_eq_zero.1 h₅).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have h₇ := hom_inv_apply e (1 : ℂ)
  rw [hz, h₆] at h₇
  exact one_ne_zero (α := ℂ) (h₇.symm.trans (map_zero e.inv))

/-- On the bimodule of the evaluation of rational polynomials at `0`, the polynomial `X + 3`
acts on `1` from the right by `1 · (X + 3) = 3`. -/
theorem ofAlgHom_aeval_rsmul :
    (ofAlgHom (Polynomial.aeval (0 : ℚ) : Polynomial ℚ →ₐ[ℚ] ℚ)).str.rsmul
      (op (Polynomial.X + Polynomial.C 3)) (1 : ℚ) = (3 : ℚ) := by
  show (1 : ℚ) * Polynomial.aeval (0 : ℚ) (Polynomial.X + Polynomial.C 3 : Polynomial ℚ) = 3
  simp

/-- The companion of an isomorphism of algebras `e : A ≃ B`, the algebra `A` as an
`(A, B)`-bimodule with `B` acting through `e⁻¹`, is the bimodule of the homomorphism `e⁻¹`. -/
theorem companion_eq_ofAlgHom (k : Type) [CommRing k] (A B : Alg2 k)
    (e : A.carrier ≃ₐ[k] B.carrier) : Alg2.companion e = ofAlgHom e.symm.toAlgHom :=
  rfl

/-- The inverse companion of an isomorphism of algebras `e : A ≃ B`, the algebra `A` as a
`(B, A)`-bimodule with `B` acting on the left through `e⁻¹`, is isomorphic to the bimodule of
the homomorphism `e` by the map `e`. -/
theorem exists_iso_companionInv_ofAlgHom (k : Type) [CommRing k] (A B : Alg2 k)
    (e : A.carrier ≃ₐ[k] B.carrier) :
    ∃ f : Alg2.companionInv e ≅ ofAlgHom e.toAlgHom, ∀ x : A.carrier, f.hom x = e x :=
  ⟨isoMk e.toLinearEquiv
    ⟨fun b (x : A.carrier) => by
      show e (e.symm b * x) = b * e x
      rw [map_mul, AlgEquiv.apply_symm_apply],
    fun a (x : A.carrier) => map_mul e x a.unop⟩, fun _ => rfl⟩

/-- For algebras over `k` read as monoid objects in the category of `k`-modules, the regular
bimodule of the target, with the right action restricted along a homomorphism of monoid
objects, has the two actions of the bimodule of the homomorphism of algebras: `b ⊗ x ↦ b · x`
and `x ⊗ a ↦ x · a`. -/
theorem regular_restrict_actLeft_actRight (k A B : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (h : A →ₐ[k] B) (b x : B) (a : A) :
    ((Bimod.regular _).restrict (𝟙 _)
        (ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom h))).actLeft.hom
        (b ⊗ₜ[k] x) = (ofAlgHom h).str.lsmul b x ∧
      ((Bimod.regular _).restrict (𝟙 _)
        (ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom h))).actRight.hom
        (x ⊗ₜ[k] a) = (ofAlgHom h).str.rsmul (op a) x :=
  ⟨rfl, rfl⟩

end Morita.HomBimoduleSanity
