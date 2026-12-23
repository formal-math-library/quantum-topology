import Canon.Lemmas.Subfactor.HaagerupDual
import Canon.Lemmas.Subfactor.TwistedCentral

/-!
# The key lemma for the Haagerup subfactor, algebraic form

Let `N` be a subalgebra with trivial centre of a complex algebra `M`, with a bimodule map
`E : M → N` and a finite dual basis, whose tensor powers are semisimple bimodules with scalar
endomorphisms on the simple ones. If bimodules `S`, `Y` over `N` satisfy, with the bimodule `M`,
the fusion rules of the Haagerup subfactor and `S` is not isomorphic to `N`, then the relative
commutant of `N` in `M` is `ℂ` and the principal graphs of `N` in `M` are the two Haagerup
graphs (`Subfactor.isPrincipalGraph_haagerup_of_fusion`). The bimodule `S` may be taken to be
`N` twisted by an automorphism without non-zero intertwiners with the identity
(`Subfactor.isEmpty_twisted_iso_unit`).
-/

open CategoryTheory MonoidalCategory Limits MulOpposite Module

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs in
/-- **The key lemma, algebraic form.** Let `N` be a subalgebra with trivial centre of a complex
algebra `M`, with a map `E : M → N` of bimodules over `N` and a finite dual basis, such that
the tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple bimodules over `N` or `M` on either side, with
scalar endomorphisms on the simple ones. Let `S` and `Y` be bimodules over `N` with
`M ≅ N ⊞ Y`, `S ⊗ S ⊗ S ≅ N`, `S ⊗ Y ≅ Y ⊗ S ⊗ S`,
`Y ⊗ Y ≅ N ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y` and `S ≇ N`. Then the relative commutant of `N` in `M`
is `ℂ`, and the principal graphs of `N` in `M` are the two Haagerup graphs. -/
theorem isPrincipalGraph_haagerup_of_fusion [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    (S Y : BimodCatB ℂ ↥N)
    (h1 : Nonempty (inclusionBimodule N ≅ 𝟙_ (BimodCatB ℂ ↥N) ⊞ Y))
    (h2 : Nonempty (S ⊗ (S ⊗ S) ≅ 𝟙_ (BimodCatB ℂ ↥N)))
    (h3 : Nonempty (S ⊗ Y ≅ Y ⊗ (S ⊗ S)))
    (h4 : Nonempty (Y ⊗ Y ≅ (𝟙_ (BimodCatB ℂ ↥N) ⊞ Y) ⊞ ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))))
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N))) :
    (∀ x : M, (∀ n ∈ N, n * x = x * n) → ∃ c : ℂ, x = c • (1 : M)) ∧
      IsPrincipalGraph N PointedGraph.haagerup ∧
      IsDualPrincipalGraph N PointedGraph.haagerupDual :=
  have h : HaagerupCount.Rules (inclusionBimodule N) S Y := ⟨h1, h2, h3, h4⟩
  ⟨exists_eq_smul_one_of_haagerupRules hEN hEl hEr b bs hb hbs hNN hc h h5,
    isPrincipalGraph_haagerup_of_rules hEN hEl hEr b bs hb hbs hNN hNT hc h h5,
    isDualPrincipalGraph_haagerupDual_of_rules hEN hEl hEr b bs hb hbs hNN hTN hTT hc h h5⟩

/-- The bimodule `N` twisted on the right by an automorphism `θ` of `N` is not isomorphic to
the unit bimodule when no non-zero `r` in `N` has `a * r = r * θ a` for all `a`; so `S` may be
taken to be this twisted bimodule in the key lemma when `θ` is outer in this sense. -/
theorem isEmpty_twisted_iso_unit [Nontrivial ↥N] (θ : ↥N ≃ₐ[ℂ] ↥N)
    (hθ : ¬ ∃ r : ↥N, r ≠ 0 ∧ ∀ a : ↥N, a * r = r * θ a)
    (S : BimodCatB ℂ ↥N) (hS : S = algBimod (AlgHom.id ℂ ↥N) (θ : ↥N →ₐ[ℂ] ↥N)) :
    IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥N)) := by
  subst hS
  exact ⟨fun e => hθ (exists_mul_eq_mul_of_iso θ e.symm)⟩

end Subfactor
