import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.Vec

/-!
# Simple objects whose endomorphisms are scalars

Every endomorphism of a simple object is a scalar multiple of the identity

* in a fusion category over an algebraically closed field,
* in the category of finite-dimensional vector spaces over any field,
* in the category of finite-dimensional representations of the group with two elements over
  any field.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Module

/-- In a fusion category over an algebraically closed field every endomorphism of a simple
object is a scalar multiple of the identity. -/
theorem simple_end_scalar_of_isAlgClosed (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x :=
  fun x _ f => (isSplit_of_simple k x).exists_smul f

/-- Every endomorphism of a simple finite-dimensional vector space, a line, is a scalar
multiple of the identity. -/
theorem fgModuleCat_simple_end_scalar (K : Type u) [Field K] :
    ∀ x : FGModuleCat.{u} K, Simple x → ∀ f : x ⟶ x, ∃ c : K, f = c • 𝟙 x := by
  intro x _ f
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one
    (fgModuleCat_finrank_eq_one_of_simple x) f.hom.hom
  refine ⟨c, ?_⟩
  ext v
  exact congrArg (fun g : x →ₗ[K] x => g v) hc

/-- Every endomorphism of a simple finite-dimensional representation of the group `ℤˣ` with
two elements, the line of a character, is a scalar multiple of the identity. -/
theorem fdRep_intUnits_simple_end_scalar (K : Type u) [Field K] :
    ∀ x : FDRep K ℤˣ, Simple x → ∀ f : x ⟶ x, ∃ c : K, f = c • 𝟙 x := by
  intro x _ f
  have key : ∀ χ : ℤˣ →* K, Nonempty (x ≅ characterLine χ) → ∃ c : K, f = c • 𝟙 x := by
    rintro χ ⟨e⟩
    refine ⟨characterLineLin (e.inv ≫ f ≫ e.hom) 1, ?_⟩
    have h := characterLine_end_eq_smul χ (e.inv ≫ f ≫ e.hom)
    have h2 := congrArg (fun g => e.hom ≫ g ≫ e.inv) h
    simpa using h2
  rcases fdRep_intUnits_simple_iso K x with h | h
  · exact key _ h
  · exact key _ h

end TensorCat
