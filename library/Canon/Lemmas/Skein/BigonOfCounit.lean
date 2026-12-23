/-
The isomorphism of the stated skein algebra of the bigon onto the quantum coordinate ring, from a
counit and the span of the parallel arcs.
-/
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra
import Canon.QuantumGroup.OqSL2
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.Skein.BigonRightCoaction
import Canon.Lemmas.Skein.BigonOqSL2

/-!
# The bigon and `O_{q²}(SL(2))`, from a counit

Let `ψ` be the algebra map from `O_{q²}(SL(2))` to the stated skein algebra of the bigon which
sends the word `OqSL2.signWord η μ` in the generators to the class `arcs R r η μ` of parallel
arcs, and let `Δr` be the coaction at the right edge, which sends `arcs R r η μ` to the sum over
the words `s` of `arcs R r η s ⊗ OqSL2.signWord s μ`.  If the stated skein algebra has a counit
`ε`, a linear form with `ε (arcs R r η μ) = δ_{η μ}`, then `φ₀ = (ε ⊗ id) ∘ Δr` sends
`arcs R r η μ` to `OqSL2.signWord η μ`.  The words span `O_{q²}(SL(2))`, so `φ₀ ∘ ψ` is the
identity; if the parallel arcs span the stated skein algebra, `ψ ∘ φ₀` is the identity too, and
`ψ` is an isomorphism of algebras.

## Main results

* `QuantumGroup.OqSL2.span_signWord`: the words in the generators span `O_q(SL(2))`.
* `Skein.Bigon.exists_algEquiv_oqSL2_of_counit_of_coaction`: the isomorphism, from a counit, the
  span of the parallel arcs, the coaction at the right edge and the map `ψ`.
* `Skein.Bigon.exists_algEquiv_oqSL2_of_counit`: the isomorphism, from a counit and the span of
  the parallel arcs; the coaction and the map `ψ` exist.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace QuantumGroup.OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The words in the generators attached to two sequences of signs span `O_q(SL(2))`: the
monomials of Kashiwara's basis are such words. -/
theorem span_signWord :
    Submodule.span R {x : OqSL2 R q | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = signWord η μ} = ⊤ := by
  rw [eq_top_iff, ← span_monomial (R := R) (q := q)]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, η, μ, -, -, h⟩ :=
    exists_signWord_eq_of_mem_kashiwaraBasis (monomial_mem_kashiwaraBasis (R := R) (q := q) i)
  exact ⟨n, η, μ, h.symm⟩

/-- The word of two sequences of one sign each is the generator of the two signs. -/
theorem signWord_one (η μ : Fin 1 → ℤˣ) :
    (signWord η μ : OqSL2 R q) = signGen (η 0) (μ 0) := by
  rw [signWord_succ, signWord_zero, mul_one]
  rfl

end QuantumGroup.OqSL2

namespace Skein.Bigon

/-- **The isomorphism of the bigon with `O_{q²}(SL(2))`, from a counit.**  Suppose that the
stated skein algebra of the bigon has a linear form `ε` whose value on the parallel arcs with
the states `η`, `μ` is `1` if `η = μ` and `0` otherwise, that the classes of parallel arcs span
it, that `Δr` is a linear map into its tensor product with `O_{q²}(SL(2))` sending the parallel
arcs with the states `η`, `μ` to the sum over `s` of the parallel arcs with the states `η`, `s`
tensor the word of `s`, `μ`, and that `ψ` is an algebra map from `O_{q²}(SL(2))` sending the word
of `η`, `μ` to the parallel arcs with the states `η`, `μ`.  Then there is an isomorphism of
algebras onto `O_{q²}(SL(2))`, the inverse of `ψ`, which sends the parallel arcs with the states
`η`, `μ` to the word of `η`, `μ`. -/
theorem exists_algEquiv_oqSL2_of_counit_of_coaction (R : Type*) [CommRing R] (r : Rˣ)
    {ε : StatedSkein orientation R r →ₗ[R] R}
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (hspan : Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} = ⊤)
    {Δr : StatedSkein orientation R r →ₗ[R] StatedSkein orientation R r ⊗[R] OqSL2 R (r ^ 4)}
    (hΔ : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), Δr (arcs R r η μ) =
      ∑ s : Fin n → ℤˣ, arcs R r η s ⊗ₜ[R] OqSL2.signWord s μ)
    {ψ : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r}
    (hψ : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ψ (OqSL2.signWord η μ) = arcs R r η μ) :
    ∃ φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
      (∀ x, φ.symm x = ψ x) ∧
        ∀ (n : ℕ) (η μ : Fin n → ℤˣ), φ (arcs R r η μ) = OqSL2.signWord η μ := by
  -- the left inverse of `ψ`: the counit on the first factor of the coaction
  set φ₀ : StatedSkein orientation R r →ₗ[R] OqSL2 R (r ^ 4) :=
    (TensorProduct.lid R (OqSL2 R (r ^ 4))).toLinearMap ∘ₗ ε.rTensor (OqSL2 R (r ^ 4)) ∘ₗ Δr
    with hφ₀
  have hφ₀arcs : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), φ₀ (arcs R r η μ) = OqSL2.signWord η μ := by
    intro n η μ
    rw [hφ₀, LinearMap.comp_apply, LinearMap.comp_apply, hΔ, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, hε,
      ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq Finset.univ η fun s => (OqSL2.signWord s μ : OqSL2 R (r ^ 4)),
      if_pos (Finset.mem_univ η)]
  have h1 : φ₀ ∘ₗ ψ.toLinearMap = LinearMap.id := by
    refine LinearMap.ext_on OqSL2.span_signWord ?_
    rintro _ ⟨n, η, μ, rfl⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hψ, hφ₀arcs, LinearMap.id_apply]
  have h2 : ψ.toLinearMap ∘ₗ φ₀ = LinearMap.id := by
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨n, η, μ, rfl⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hφ₀arcs, hψ, LinearMap.id_apply]
  have hinj : Function.Injective ψ :=
    Function.LeftInverse.injective (g := φ₀) fun x => LinearMap.congr_fun h1 x
  have hsurj : Function.Surjective ψ :=
    Function.RightInverse.surjective (g := φ₀) fun y => LinearMap.congr_fun h2 y
  refine ⟨(AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun x => rfl, fun n η μ => ?_⟩
  rw [AlgEquiv.symm_apply_eq]
  exact (hψ n η μ).symm

/-- **The isomorphism of the bigon with `O_{q²}(SL(2))`, from a counit and the span.**  Suppose
that the stated skein algebra of the bigon has a linear form whose value on the parallel arcs
with the states `η`, `μ` is `1` if `η = μ` and `0` otherwise, and that the classes of parallel
arcs span it.  Then there is an isomorphism of algebras onto `O_{q²}(SL(2))`, `q² = r⁴`, which
sends the four arcs with one state at each end to the generators `a`, `b`, `c`, `d`: the
coaction at the right edge and the algebra map from `O_{q²}(SL(2))` exist. -/
theorem exists_algEquiv_oqSL2_of_counit (R : Type*) [CommRing R] (r : Rˣ)
    (hε : ∃ ε : StatedSkein orientation R r →ₗ[R] R,
      ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    (hspan : Submodule.span R {x : StatedSkein orientation R r |
      ∃ (n : ℕ) (η μ : Fin n → ℤˣ), x = arcs R r η μ} = ⊤) :
    ∃ φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
      φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
        φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d := by
  obtain ⟨ε, hε⟩ := hε
  obtain ⟨Δr, hΔ⟩ := exists_rightCoaction_arcs R r
  obtain ⟨ψ, hψ⟩ := exists_algHom_oqSL2 R r
  obtain ⟨φ, -, hφ⟩ := exists_algEquiv_oqSL2_of_counit_of_coaction R r hε hspan hΔ hψ
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [hφ, OqSL2.signWord_one]
    rfl
  · rw [hφ, OqSL2.signWord_one]
    rfl
  · rw [hφ, OqSL2.signWord_one]
    rfl
  · rw [hφ, OqSL2.signWord_one]
    rfl

end Skein.Bigon
