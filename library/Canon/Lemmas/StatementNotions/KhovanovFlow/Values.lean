/-
Points and reduced cohomology of the realisations of the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Khovanov.SpectrumSteenrod
import Canon.Lemmas.StatementNotions.FlowRealization.Cells
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Refinement

/-!
# Points and reduced cohomology of the realisations of a flow category

## Main results

* `StatementNotions.nonempty_reducedCohomology_linearEquiv_of_cofibred`: stably equivalent formal
  suspensions of spaces with cofibred base points have isomorphic reduced cohomology.
* `StatementNotions.IsFlowRealization.nonempty_reducedCohomology_linearEquiv`: the realisations of the
  flow category of a diagram have the reduced cohomology of those of its spatial refinements.
* `StatementNotions.IsFlowRealization.nontrivial`: if there is an object, then the space has more than
  one point.
-/

universe u

open CategoryTheory Topology

namespace StatementNotions

/-- Stably homotopy equivalent formal suspensions of spaces with cofibred base points have
isomorphic reduced cohomology in every degree. -/
theorem nonempty_reducedCohomology_linearEquiv_of_cofibred {X X' : FormalSuspension.{0}}
    (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (hX : Cofibred ({X.space.pt} : Set X.space.right))
    (hX' : Cofibred ({X'.space.pt} : Set X'.space.right)) (h : X.StablyEquivalent X') (i : ℤ) :
    Nonempty (X.reducedCohomology R A i ≃ₗ[R] X'.reducedCohomology R A i) := by
  have key : ∀ {P Q : PointedTopCat.{0}} (d : ℤ),
      Nonempty (ContinuousMap.BasedHomotopyEquiv P.pt Q.pt) →
        Nonempty ((⟨P, d⟩ : FormalSuspension).reducedCohomology R A i ≃ₗ[R]
          (⟨Q, d⟩ : FormalSuspension).reducedCohomology R A i) := fun d h =>
    ⟨LinearEquiv.piCongrRight fun m : {m : ℕ // (m : ℤ) + d = i} =>
      (AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv R A h
        m.1).some.symm⟩
  obtain ⟨P, hP, hXP⟩ := hX.exists_isWellPointed_basedHomotopyEquiv
  obtain ⟨P', hP', hXP'⟩ := hX'.exists_isWellPointed_basedHomotopyEquiv
  have h₁ : X.StablyEquivalent ⟨P, X.degree⟩ :=
    FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl hXP
  have h₂ : X'.StablyEquivalent ⟨P', X'.degree⟩ :=
    FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl hXP'
  obtain ⟨e⟩ := FormalSuspension.StablyEquivalent.nonempty_reducedCohomology_linearEquiv
    (E := ⟨P, X.degree⟩) (F := ⟨P', X'.degree⟩) R A hP hP' (h₁.symm.trans (h.trans h₂)) i
  exact ⟨(key X.degree hXP).some.trans (e.trans (key X'.degree hXP').some.symm)⟩

namespace IsFlowRealization

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
  Burnside.FiniteSet.{0}} {X : FormalSuspension.{0}}

/-- A realisation of the flow category of a diagram has the reduced cohomology of the realisations
of the spatial refinements of the diagram. -/
theorem nonempty_reducedCohomology_linearEquiv (h : IsFlowRealization F X) {k : ℕ}
    (T : Burnside.SpatialRefinement F k) (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (i : ℤ) : Nonempty (X.reducedCohomology R A i ≃ₗ[R] T.realization.reducedCohomology R A i) :=
  nonempty_reducedCohomology_linearEquiv_of_cofibred R A h.cofibred_pt T.cofibred_realization_pt
    (h.stablyEquivalent_realization T) i

/-- If the flow category of a diagram has an object, then its realisations have more than one
point. -/
theorem nontrivial (h : IsFlowRealization F X) (x : FlowCategory F) : Nontrivial X.space.right := by
  obtain ⟨N, b, d, ι₀, φ₀, δ, r, ι, φ, ε, R, hN, -, -, h, -, hT, rfl⟩ := h
  obtain ⟨T, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hT
  let s : KhovanovFlow.BoxCoordinate d (x.level b) → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩
  have hs : ∀ κ, s κ ≠ 0 ∧ s κ ≠ 1 := fun κ => by
    constructor <;> intro h <;> have := congrArg Subtype.val h <;> norm_num [s] at this
  exact ⟨_, _, FlowFraming.Thickening.point_ne_pt (T := T) (x := x)
    (a := ⟨_, KhovanovFlow.boxPoint_mem_cell T.bound_pos T.radius_pos _ s⟩)
    ((KhovanovFlow.boxPoint_mem_interior_iff T.bound_pos T.radius_pos _ s).2 hs)⟩

end IsFlowRealization

end StatementNotions
