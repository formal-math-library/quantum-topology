import Canon.Lemmas.LanglandsSatake.Semisimple.Data
import Canon.Lemmas.RootDatum.BaseFromDominance
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.DegreeTwoComponent
import Canon.Lemmas.SatakeCategory.DualGroup.ClosureWeights

/-!
# Weights among the translations in orbit closures

Let the weights of a graded space for `μ` lie among the translations in the closure of the orbit
of `t^μ`.  Then they lie below `μ` in the cone of the weight system of `(G, B, T)`, and above each
antidominant translation in that orbit. So an operator of degree two that does not kill the lowest
weight, for the antidominant weights orthogonal to all but one simple root, has a non-zero
component at each simple coroot.  These are two fields of
`LanglandsSatake.GradedFibreData`.

## Main results

* `LanglandsSatake.sub_mem_cone_of_mem_closure`: weights lie below the top.
* `LanglandsSatake.exists_component_of_weightSystem`: the components.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.FibreFunctor

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {I : Type w} (S : WeightSystem I (X →+ ℤ))
  (hcone : S.cone = AddSubmonoid.closure P.positiveCoroots)

include hG hcone

/-- A translation in the closure of the orbit of a dominant `μ` differs from `μ` by an element
of the cone. -/
theorem sub_mem_cone_of_mem_closure {μ χ : X →+ ℤ} (hμ : P.IsDominant μ)
    (h : P.grassmannianPoint χ ∈ closure (P.arcOrbit μ)) : μ - χ ∈ S.cone := by
  rw [hcone]
  exact ((P.translations_of_closure hG (fun m hm => P.closure_arcOrbit_eq hG hm) hμ).2 χ h).1

variable [Fintype I] [DecidableEq (X →+ ℤ)] {α : I → X}
  (hrange : Set.range α = P.simpleRoots) (hform : ∀ i l, S.form i l = l (α i))
  (hco : ∀ i, P.IsCoroot (α i) (S.root i)) (htwo : ∀ i, S.root i P.twoRho = 2)
  (hdom : ∀ l, l ∈ S.dominant ↔ P.IsDominant l)

include hrange hform hco htwo hdom

/-- **A non-zero component of an operator of degree two at each simple coroot**, if for each
antidominant `y` that is negative on some simple root one of the operators does not kill the
weight `y` for the `μ` in whose orbit `t^y` lies. -/
theorem exists_component_of_weightSystem
    {V : (X →+ ℤ) → Type v} [∀ μ, AddCommGroup (V μ)] [∀ μ, Module k (V μ)]
    (W : ∀ μ, (X →+ ℤ) → Submodule k (V μ)) (hW : ∀ μ, DirectSum.IsInternal (W μ))
    (hsupp : ∀ μ χ, P.IsDominant μ → W μ χ ≠ ⊥ →
      P.grassmannianPoint χ ∈ closure (P.arcOrbit μ))
    {J : Type*} (N : J → ∀ μ, V μ →ₗ[k] V μ)
    (hN : ∀ j μ a, P.IsDominant μ → ∀ v ∈ W μ a,
      N j μ v ∈ ⨆ (c : X →+ ℤ) (_ : c P.twoRho = a P.twoRho + 2), W μ c)
    (hc : ∀ μ y, P.IsDominant μ → P.IsDominant (-y) → P.grassmannianPoint y ∈ P.arcOrbit μ →
      (∃ β ∈ P.simpleRoots, y β < 0) → ∃ j, ∃ v ∈ W μ y, N j μ v ≠ 0)
    (i : I) :
    ∃ j, ∃ μ ∈ S.dominant, ∃ (a : X →+ ℤ) (v : V μ), v ∈ W μ a ∧
      gradingProj (W μ) (hW μ) (a + S.root i) (N j μ v) ≠ 0 := by
  classical
  have : Module.Free ℤ (X →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt ℤ (A := X) (B := ℤ)).symm
  have : Module.Finite ℤ (X →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt ℤ (A := X) (B := ℤ)).symm
  obtain ⟨z, hpos, horth⟩ := RootDatum.exists_pos_orthogonal S.form S.linearIndependent_form i
  have horth' : ∀ j, j ≠ i → S.form j (-z) = 0 := fun j hj => by rw [map_neg, horth j hj, neg_zero]
  have hz : P.IsDominant (- -z) := by
    rw [neg_neg, ← hdom]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hpos.le
    · exact (horth j hj).ge
  have hclosure := fun m hm => P.closure_arcOrbit_eq hG (m := m) hm
  obtain ⟨μ, hμ, hzμ, habove⟩ := P.exists_dominant_above hG hclosure (y := -z) hz
  obtain ⟨j, v, hv, hne⟩ := hc μ (-z) hμ hz hzμ ⟨α i, hrange ▸ Set.mem_range_self i,
    by rw [← hform, map_neg]; omega⟩
  refine ⟨j, μ, (hdom μ).2 hμ, -z, v, hv, ?_⟩
  exact gradingProj_ne_zero_of_translations (W μ) (hW μ) (c := S.form) (α := S.root)
    S.form_root_self (AddMonoidHom.eval P.twoRho) htwo (N j μ)
    {χ | P.grassmannianPoint χ ∈ closure (P.arcOrbit μ)} (fun χ h => hsupp μ χ hμ h) horth'
    (fun χ hχ => by
      have h : χ - -z ∈ S.cone := by rw [hcone]; exact habove χ hχ
      exact h)
    (fun χ hχ j => by
      rw [hform]
      exact ((P.translations_of_closure hG hclosure hμ).2 χ hχ).2 (α j)
        (hrange ▸ Set.mem_range_self j) _ (hco j))
    hne (hN j μ (-z) hμ v hv)

end SatakePackage.LanglandsSatake

end
