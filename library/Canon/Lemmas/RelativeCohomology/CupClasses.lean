/-
The relative cocycles which represent a relative cup product.
-/
import Canon.AlgebraicTopology.RelativeCupProduct.Excisive
import Canon.Lemmas.SingularHomology.ExcisiveNeighbourhood

/-!
# The cocycles of a relative cup product

Let `φ` and `ψ` be relative cocycles of `(X, S)` and `(X, T)`.  The relative cup product of their
classes is represented by the relative cocycles of `(X, S ∪ T)` which differ from `φ ⌣ ψ` by the
coboundary of a cochain that vanishes on `S` and on `T`, and by no others.  The product for subsets
that are open in their union is that of the excisive pair which they form.

## Main results

* `AlgebraicTopology.excisiveCupProduct_eq_mk_iff`, `AlgebraicTopology.triadCupProduct_eq_mk_iff`:
  the cocycles of the product.
* `AlgebraicTopology.triadCupProduct_eq_excisive`: open subsets as an excisive pair.
-/

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A B C : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}

/-- **The cocycles of the product for an excisive pair.**  The relative cup product of the classes
of `φ` and `ψ` is the class of `χ` if and only if `χ` differs from the cup product of `φ` and `ψ` by
the coboundary of a cochain vanishing on `S` and on `T`. -/
theorem excisiveCupProduct_eq_mk_iff (h : TopCat.IsExcisiveCouple S T)
    (φ : relativeCocycles R X A S p) (ψ : relativeCocycles R X B T q)
    (χ : relativeCocycles R X C (S ∪ T) (p + q)) :
    excisiveCupProduct m h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk χ ↔
      χ.1 - cochainCup m p q φ.1 ψ.1 ∈ triadCoboundaries R X C S T (p + q) := by
  rw [excisiveCupProduct, LinearMap.compr₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
    eq_comm]
  exact Submodule.Quotient.eq _

/-- **Open subsets as an excisive pair.**  Subsets `S` and `T` that are open in `S ∪ T` form an
excisive pair, and their relative cup product is that of this pair. -/
theorem triadCupProduct_eq_excisive (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) :
    ∃ h : TopCat.IsExcisiveCouple S T, ∀ (a : relativeCohomology R X A S p)
      (b : relativeCohomology R X B T q),
      triadCupProduct m hS hT a b = excisiveCupProduct m h a b :=
  ⟨isExcisiveCouple_of_isOpen_preimage hS hT, fun _ _ => rfl⟩

/-- **The cocycles of the product.**  The relative cup product of the classes of `φ` and `ψ` is the
class of `χ` if and only if `χ` differs from the cup product of `φ` and `ψ` by the coboundary of a
cochain vanishing on `S` and on `T`. -/
theorem triadCupProduct_eq_mk_iff (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) (χ : relativeCocycles R X C (S ∪ T) (p + q)) :
    triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Submodule.Quotient.mk χ ↔
      χ.1 - cochainCup m p q φ.1 ψ.1 ∈ triadCoboundaries R X C S T (p + q) := by
  obtain ⟨h, e⟩ := triadCupProduct_eq_excisive m hS hT
  rw [e, excisiveCupProduct_eq_mk_iff]

end AlgebraicTopology
