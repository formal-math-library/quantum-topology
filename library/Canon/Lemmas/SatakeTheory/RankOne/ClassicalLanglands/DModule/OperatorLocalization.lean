import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Operators of bounded order on basic open subsets

The order of an operator is local, and on a smooth scheme in characteristic zero the operators of
order at most `p` on a basic open `D(g)` of an affine open are the fractions, with powers of `g` as
denominators, of those on the affine open.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U V W : X.left.Opens}

theorem restrictOperators_restrictOperators (h : V ≤ U) (h' : W ≤ V)
    (P : differentialOperatorsOn X U) :
    restrictOperators X h' (restrictOperators X h P) = restrictOperators X (h'.trans h) P :=
  rfl

theorem restrictOperators_mulOn (h : V ≤ U) (a : Γ(X.left, U)) :
    restrictOperators X h (mulOn X U a) = mulOn X V (restrictSections X h a) :=
  Subtype.ext (funext fun T => congrArg (Algebra.lsmul k k _)
    (restrictSections_restrictSections X h T.2 a).symm)

variable {ι : Type*} {T : ι → X.left.Opens}

/-- Operators that agree on the members of a cover agree. -/
theorem operators_ext_of_cover (hT : ∀ i, T i ≤ U) (hcov : U ≤ iSup T)
    {P Q : differentialOperatorsOn X U}
    (h : ∀ i, restrictOperators X (hT i) P = restrictOperators X (hT i) Q) : P = Q := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => sections_ext_nhds X fun x hx => ?_)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (V.2 hx))
  refine ⟨V.1 ⊓ T i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  rw [P.2.1 V ⟨_, inf_le_left.trans V.2⟩ inf_le_left,
    Q.2.1 V ⟨_, inf_le_left.trans V.2⟩ inf_le_left]
  exact congrArg (fun R : differentialOperatorsOn X (T i) =>
    R.1 ⟨V.1 ⊓ T i, inf_le_right⟩ (restrictSections X inf_le_left s)) (h i)

end Ring

end SatakeTheory.RankOne.ClassicalLanglands
