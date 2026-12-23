/-
Kirby-coloured homology computed along any presentation of the framed link.
-/
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TubeAmbientFamily
import Canon.Models.FurtherNotions.ColouredUnique.Reflection

/-!
# Independence of the presentation

Tubes of isotopic links of space with the same linking numbers of components and parallels differ
by an isotopy of space and reflections of some discs, and cabling functors pass along both.  So
every tubed link of space that presents a framed link of the sphere computes its Kirby-coloured
homology with the same functors.

## Main results

* `FoamCat.KirbyColour.IsCablingFunctor.of_linkingNumber_eq`: the change of tube.
* `FoamCat.KirbyColour.IsKirbyColouredKhR.exists_cablingFunctor`: the change of presentation.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k] [CharZero k]

/-- **The cabling functor does not depend on the tube**: if two links of space are isotopic and
their components have the same linking numbers with their parallels, every cabling functor of a
tube of the one is one of a tube of the other. -/
theorem IsCablingFunctor.of_linkingNumber_eq {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube L} {T' : Knot.Tube L'} (h : L.IsotopicB L')
    (hlk : ∀ i, (T.corePair i).linkingNumber 0 1 = (T'.corePair i).linkingNumber 0 1)
    {A : Lasagna.Theory.{0} k 2} {Φ : MultilinearFunctor k n}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hΦ : IsCablingFunctor A T Φ d) :
    IsCablingFunctor A T' Φ d := by
  obtain ⟨ε, Θ, hΘ, hΘT⟩ := Knot.Tube.exists_supportedFamily_of_linkingNumber_eq h T T' hlk
  obtain ⟨T₀, hT₀⟩ := FurtherNotions.KirbyColour.exists_reflected T ε
  refine (hΦ.of_reflection hT₀).of_isotopy hΘ fun i t w hw => ?_
  rw [hT₀]
  exact hΘT i t w hw

/-- **The Kirby-coloured homology does not depend on the presentation**: it is the value of a
cabling functor of every tubed link of space that is isotopic to the framed link in the sphere
and framed like it. -/
theorem IsKirbyColouredKhR.exists_cablingFunctor {A : Lasagna.Theory.{0} k 2}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hH : IsKirbyColouredKhR A L H L₁ d)
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T' : Knot.Tube K')
    (hK' : K'.toSphere.IsotopicB L.toLink)
    (hfr : ∀ i, (T'.corePair i).linkingNumber 0 1 = L.framing i) :
    ∃ Φ : MultilinearFunctor k n, IsCablingFunctor A T' Φ d ∧ IsKirbyValue Φ H L₁ := by
  obtain ⟨K, T, hK, hT, Φ, hΦ, hH'⟩ := hH
  exact ⟨Φ, hΦ.of_linkingNumber_eq (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hK'.symm))
    (fun i => (hT i).trans (hfr i).symm), hH'⟩

end FoamCat.KirbyColour

end
