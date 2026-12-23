/-
Serre traces on all projective objects of a finite tensor category.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.Presentation
import Canon.Lemmas.TensorCat.RadfordFourth.SerreExistence
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Serre traces in a finite tensor category

If the unit is simple, a projective object `Q` is a retract of `P ⊗ Q` for the projective cover
`P` of the unit, so it has a Serre trace; and a projective cover of the kernel of `P ⟶ 1`
completes the cover to a presentation of the unit with Serre traces.

* `TensorCat.exists_isSerreTrace_of_projective`: Serre traces on all projective objects.
* `TensorCat.exists_presentation`: a presentation of the unit on its projective cover, whose
  Serre object of generators has the unit as essential subobject.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [Simple (𝟙_ C)]

include k

/-- Every projective object of a finite tensor category with simple unit has a Serre trace. -/
theorem exists_isSerreTrace_of_projective (Q : C) [Projective Q] :
    ∃ (Z : C) (t : (Q ⟶ Z) →ₗ[k] k), IsSerreTrace t := by
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
  obtain ⟨I, hI, ι, t, ht, -⟩ := exists_isSerreTrace_cover k hp
  have := hp.epi
  have : (tensorRight Q).IsLeftAdjoint := (tensorRightAdjunction Q Qᘁ).isLeftAdjoint
  have : Epi (p ▷ Q) := (tensorRight Q).map_epi p
  obtain ⟨i, hi⟩ := Projective.factors (𝟙 Q) (p ▷ Q ≫ (λ_ Q).hom)
  exact (ht.traceRight Q Qᘁ ((Qᘁ : C)ᘁ : C)).exists_of_retract i _ hi

/-- A finite tensor category with simple unit has a presentation of the unit with Serre traces
whose generators are a given projective cover, with the unit essential in their Serre object. -/
theorem exists_presentation {P : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p) :
    ∃ A : Presentation k C, A.P₀ = P ∧ IsUniversalProjectiveCover A.p ∧
      ∃ ι : 𝟙_ C ⟶ A.Z₀, Mono ι ∧ ∀ {M : C} (g : A.Z₀ ⟶ M), ι ≫ g ≠ 0 → Mono g := by
  obtain ⟨I, hI, ι, t, ht, -, -, hι, hess⟩ := exists_isSerreTrace_cover k hp
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  obtain ⟨Z₁, t₁, ht₁⟩ := exists_isSerreTrace_of_projective k (Projective.syzygies p)
  exact ⟨{
    P₁ := Projective.syzygies p
    P₀ := P
    Z₁ := Z₁
    Z₀ := I
    t₁ := t₁
    t₀ := t
    ht₁ := ht₁
    ht₀ := ht
    f := Projective.d p
    p := p
    w := (Category.assoc _ _ _).trans ((congrArg _ (kernel.condition p)).trans comp_zero)
    exact := exact_d_f p
    epi := hp.epi
    projective := hp.projective }, rfl, hp, ι, hι, hess⟩

end TensorCat
