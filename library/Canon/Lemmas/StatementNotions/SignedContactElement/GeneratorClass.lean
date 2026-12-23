/-
The class of one generator, and the classes over the integers.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.StatementNotions.ContactElement.FreeClasses

/-!
# The class of a generator

## Main results

* `StatementNotions.exists_equiv_isGeneratorClass_iff`: without differential the hat homology of one
  generator is the ring of coefficients, and the class of the generator is `1`.
* `StatementNotions.exists_isModTwoReduction_of_isGeneratorClass`: the class of a generator over the
  integers reduces to its class modulo two.
-/

open ContactCurves.CobordismReduction FloerAnalysis HeegaardFloer

open scoped Polynomial

namespace StatementNotions

/-- **Without differential** the hat homology of one generator is the ring of coefficients, and the
class of the generator is `1`. -/
theorem exists_equiv_isGeneratorClass_iff {R : Type*} [CommRing R] {G : Type*} [Subsingleton G]
    (x₀ : G) {c : G → G → ℤ → R} (hc : ∀ x y n, c x y n = 0) :
    ∃ e : levelHomology c Flavour.hat.levels ≃+ R, ∀ x h, IsGeneratorClass x h ↔ e h = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_finsupp hc
  have : Unique G := uniqueOfSubsingleton x₀
  let u : (G →₀ R) ≃+ R := (Finsupp.uniqueLinearEquiv R R x₀).toAddEquiv
  refine ⟨e.trans u, fun x h => (he x h).trans (u.injective.eq_iff.symm.trans ?_)⟩
  rw [Subsingleton.elim x x₀, show u (Finsupp.single x₀ 1) = 1 from Finsupp.single_eq_same]
  rfl

/-- **Where the coefficients reduce** modulo two, the class of a generator over the integers reduces
to its class over the field with two elements. -/
theorem exists_isModTwoReduction_of_isGeneratorClass {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) {x : G}
    {h : levelHomology c Flavour.hat.levels} (hx : IsGeneratorClass x h) :
    ∃ g : levelHomology c₂ Flavour.hat.levels, IsGeneratorClass x g ∧ IsModTwoReduction h g := by
  obtain ⟨hx, rfl⟩ := hx
  have hw : levelDifferential c₂ Flavour.hat.levels (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 := by
    have hm : mapTwo (G × Flavour.hat.levels) (Finsupp.single (x, ⟨0, rfl⟩) 1) =
      Finsupp.single (x, ⟨0, rfl⟩) 1 := by simp
    rw [← hm, ← mapTwo_levelDifferential hc,
      (PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c)).1 hx, map_zero]
  exact ⟨_, ⟨(PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c₂)).2 hw, rfl⟩,
    ⟨_, hx⟩, ⟨_, _⟩, rfl, by simp, rfl⟩

end StatementNotions
