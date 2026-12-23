import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StepUnits

/-!
# The maps of Morse steps and relabellings under coloured comparisons

Between comparisons that are coloured surfaces at all states, with colours that agree at the
points that a step keeps, the entries of a relabelling, birth, death or saddle are one unit times
those of the formal maps, so every disoriented map of such a step is a lift up to a unit.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_relabel` and the same for a birth,
  a death and a saddle.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.FormalComparison

open CategoryTheory BarNatan LinkHomology UnorientedVirtualTangleDiagram MovieStep
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} [IsValueFaithful (plainFunctor R ω)]
  {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'}

/-- Every map of a relabelling is a lift up to a unit. -/
theorem exists_isLiftUpToUnit_relabel (hω : (ω : R) ^ 2 = -1) (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (M : D.Relabelling D')
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.point p) = k p) (hκ : ∀ B, κ.IsColouredAt k B)
    (hκ' : ∀ B, κ'.IsColouredAt k' B) {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (MovieStep.relabel M).IsDisorientedStepMap φ) :
    ∃ φ₀, (MovieStep.relabel M).IsFormalStepMap R hD hD' φ₀ ∧ κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨u, hu⟩ := exists_unit_relabel (κ := κ) (κ' := κ') h2 M fun B =>
    (hκ B).exists_unit_relabel hω M hk hk' hkk (hκ' _)
  exact (κ.exists_stepMap_relabel κ' M u hu).2 φ hφ

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar}
  {κE : FormalComparison (plainFunctor R ω) hE} {k₁ : PointColouring D.addCircle}
  {h₁ : IsSquareZero R ω D.addCircle}

/-- Every map of a birth is a lift up to a unit. -/
theorem exists_isLiftUpToUnit_birth (hω : (ω : R) ^ 2 = -1) (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk₁ : IsCanonicalColour D.addCircle
      (Finset.univ.filter fun c => D.addCircle.isPositive c = false) k₁)
    (hkk : ∀ p, k₁ (keptPoint D p) = k p) (hκ : ∀ B, κ.IsColouredAt k B)
    (hκE : ∀ B, κE.IsColouredAt k₁ B)
    {φ : disorientedComplex D h ⟶ disorientedComplex D.addCircle h₁}
    (hφ : (MovieStep.birth D).IsDisorientedStepMap φ) :
    ∃ φ₀, (MovieStep.birth D).IsFormalStepMap R hD hE φ₀ ∧ κ.IsLiftUpToUnit κE φ₀ φ := by
  obtain ⟨u, hu⟩ := exists_unit_birth (κ := κ) (κE := κE) h2 fun B =>
    (hκ B).exists_unit_birth hω hk hk₁ hkk (hκE B)
  exact (κ.exists_stepMap_birth κE u hu).2 φ hφ

/-- Every map of a death is a lift up to a unit. -/
theorem exists_isLiftUpToUnit_death (hω : (ω : R) ^ 2 = -1) (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk₁ : IsCanonicalColour D.addCircle
      (Finset.univ.filter fun c => D.addCircle.isPositive c = false) k₁)
    (hkk : ∀ p, k₁ (keptPoint D p) = k p) (hκ : ∀ B, κ.IsColouredAt k B)
    (hκE : ∀ B, κE.IsColouredAt k₁ B)
    {φ : disorientedComplex D.addCircle h₁ ⟶ disorientedComplex D h}
    (hφ : (MovieStep.death D).IsDisorientedStepMap φ) :
    ∃ φ₀, (MovieStep.death D).IsFormalStepMap R hE hD φ₀ ∧ κE.IsLiftUpToUnit κ φ₀ φ := by
  obtain ⟨u, hu⟩ := exists_unit_death (κ := κ) (κE := κE) h2 fun B =>
    (hκ B).exists_unit_death hω hk hk₁ hkk (hκE B)
  exact (κE.exists_stepMap_death κ u hu).2 φ hφ

/-- Every map of a saddle is a lift up to a unit. -/
theorem exists_isLiftUpToUnit_saddle (hω : (ω : R) ^ 2 = -1) (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (band : D.SaddleBand) {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}
    {κS : FormalComparison (plainFunctor R ω) hS} {kS : PointColouring (D.saddle band)}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hkS : IsCanonicalColour (D.saddle band)
      (Finset.univ.filter fun c => (D.saddle band).isPositive c = false) kS)
    (hkk : ∀ p, kS (band.point p) = k p)
    (hends : ∀ p q, (p = band.ends.1 ∨ p = band.ends.2) →
      (q = band.newEnds.1 ∨ q = band.newEnds.2) → kS q = k p)
    (hκ : ∀ B, κ.IsColouredAt k B) (hκS : ∀ B, κS.IsColouredAt kS B)
    {hS' : IsSquareZero R ω (D.saddle band)}
    {φ : disorientedComplex D h ⟶ disorientedComplex (D.saddle band) hS'}
    (hφ : (MovieStep.saddle D band).IsDisorientedStepMap φ) :
    ∃ φ₀, (MovieStep.saddle D band).IsFormalStepMap R hD hS φ₀ ∧ κ.IsLiftUpToUnit κS φ₀ φ := by
  obtain ⟨u, hu⟩ := exists_unit_saddle (κ := κ) (κS := κS) h2 band fun B =>
    (hκ B).exists_unit_saddle hω band hk hkS hkk hends (hκS B)
  exact (κ.exists_stepMap_saddle band κS u hu).2 φ hφ

end Canon.ClarkMorrisonWalker.FormalComparison

end
