/-
Change of coefficients for first cohomology classes of a path-connected space.
-/
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Change of coefficients in degree one

On a path-connected space a first cohomology class is a homomorphism of the fundamental group,
so an additive map of coefficients carries classes to classes.

* `AlgebraicTopology.singularCohomologyB.exists_evalLoop_eq_apply`: for an additive map
  `f : A → B` and a class `c` with coefficients in `A` there is a class with coefficients in
  `B` whose value on every loop is `f` of the value of `c`.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- **Change of coefficients.**  On a path-connected space, for an additive map `f : A → B` and
a first cohomology class `c` with coefficients in `A`, there is a class with coefficients in `B`
whose value on every loop is the image under `f` of the value of `c`. -/
theorem singularCohomologyB.exists_evalLoop_eq_apply [PathConnectedSpace X] (f : A →+ B)
    (c : singularCohomologyB R X A 1) :
    ∃ c' : singularCohomologyB R X B 1, ∀ (x : X) (δ : Path x x),
      singularCohomologyB.evalLoop R B δ c' = f (singularCohomologyB.evalLoop R A δ c) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨(singularCohomologyOneEquivHom R X B x₀).symm
    (f.comp (singularCohomologyOneEquivHom R X A x₀ c)), fun x δ => ?_⟩
  let p : Path x x₀ := PathConnectedSpace.somePath x x₀
  rw [singularCohomologyB.evalLoop_equivHom_symm x₀ _ δ p,
    singularCohomologyB.evalLoop_eq_equivHom x₀ c δ p]
  rfl

end AlgebraicTopology
