import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FreeChart
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The components of a curve of degree one over the line
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial

namespace StatementNotions.GromovWitten

open _root_.GromovWitten

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A point of the projective line is closed if it is not the generic point. -/
theorem isClosed_singleton_of_ne {k : Type} [Field k] {η p : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) (hp : p ≠ η) : IsClosed {p} := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1
    ((iSup_standardChart_eq_top k).ge (show p ∈ (⊤ : (projectiveLine k).left.Opens) from trivial))
  have hV := isAffineOpen_standardChart k i
  have := isDomain_standardChart k i
  let e : Γ((projectiveLine k).left, standardChart k i) ≃+* MvPolynomial (Fin 1) k :=
    (Proj.basicOpenIsoAway (grading 1 k) (X i)
      (coordinate_mem 1 k i) one_pos).commRingCatIsoToRingEquiv.symm.trans
        (projectiveLine.chartEquiv k i).symm
  have : Ring.KrullDimLE 1 Γ((projectiveLine k).left, standardChart k i) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_eq_of_ringEquiv e,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hi
  obtain ⟨z, rfl⟩ := hV.range_fromSpec.ge (mem_standardChart k hη i)
  have he := hV.fromSpec.isOpenEmbedding
  have hzy : z.asIdeal ≤ y.asIdeal := (PrimeSpectrum.le_iff_specializes z y).2
    (he.isInducing.specializes_iff.1 (hη.specializes (Set.mem_univ _)))
  have hy : y.asIdeal.IsMaximal := y.2.isMaximal_of_ne_bot fun h => hp <|
    congrArg _ (PrimeSpectrum.ext (h.trans (le_bot_iff.1 (hzy.trans h.le)).symm))
  have := LocallyOfFiniteType.jacobsonSpace (projectiveLine k).hom
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  rw [← Set.image_singleton]
  exact (((PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2 hy).isLocallyClosed).image
    he.isInducing he.isOpen_range.isLocallyClosed

/-- A proper map of degree one from a curve to the projective line is constant on all components
but one. -/
theorem exists_dominant_component {k : Type} [Field k] {C : Scheme.{0}}
    (φ : C ⟶ (projectiveLine k).left) [IsProper φ] [NoetherianSpace C]
    (hdim : topologicalKrullDim C ≤ 1) {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) (hd : φ.finrank η = 1) :
    ∃ C₀ ∈ irreducibleComponents C, (∃ x ∈ C₀, φ x = η) ∧
      ∀ E ∈ irreducibleComponents C, E ≠ C₀ → ∃ p, IsClosed {p} ∧ ∀ x ∈ E, φ x = p := by
  obtain ⟨h, -, hηV, hU, ⟨hfree, hfin⟩, hrank⟩ := exists_free_chart φ hdim hη
  have := isIntegral_projectiveLine k hη
  let V := (projectiveLine k).left.basicOpen h
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  let := (φ.app V).hom.toAlgebra
  have hV : IsAffineOpen V := (isAffineOpen_standardChart k 0).basicOpen h
  have : IsIso (φ.appLE V (φ ⁻¹ᵁ V) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact (ConcreteCategory.isIso_iff_bijective (φ.app V)).2
      (Module.Free.bijective_algebraMap_of_finrank_eq_one (hrank.trans hd))
  let g := Spec.map (φ.appLE V (φ ⁻¹ᵁ V) le_rfl)
  have hg (y : Spec Γ(C, φ ⁻¹ᵁ V)) : hV.fromSpec (g y) = φ (hU.fromSpec y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hV.SpecMap_appLE_fromSpec φ hU le_rfl]
  obtain ⟨z, rfl⟩ := hV.range_fromSpec.ge hηV
  obtain ⟨x, rfl⟩ := g.homeomorph.surjective z
  have hx {y : C} (hy : φ y = hV.fromSpec (g x)) : y = hU.fromSpec x := by
    obtain ⟨y, rfl⟩ := hU.range_fromSpec.ge (show φ y ∈ V from hy ▸ hηV)
    exact congrArg _ (g.homeomorph.injective
      (hV.fromSpec.isOpenEmbedding.injective ((hg y).trans hy)))
  refine ⟨irreducibleComponent (hU.fromSpec x), irreducibleComponent_mem_irreducibleComponents _,
    ⟨_, mem_irreducibleComponent, (hg x).symm⟩, fun E hE hne => ?_⟩
  obtain ⟨e, he⟩ := QuasiSober.sober hE.1 (isClosed_of_mem_irreducibleComponents E hE)
  have hp : φ e ≠ hV.fromSpec (g x) := fun h => hne <| by
    have hle : E ⊆ irreducibleComponent (hU.fromSpec x) := by
      rw [← he.def, hx h]
      exact isClosed_irreducibleComponent.closure_subset_iff.2
        (Set.singleton_subset_iff.2 mem_irreducibleComponent)
    exact hle.antisymm (hE.2 isIrreducible_irreducibleComponent hle)
  have hcl := isClosed_singleton_of_ne hη hp
  exact ⟨φ e, hcl, fun y hy => (he.specializes hy).mem_closed (hcl.preimage φ.continuous) rfl⟩

end StatementNotions.GromovWitten
