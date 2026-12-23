/-
Turaev's theorems from the monopole counts on data.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.Instance
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevFilling
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevFromFillings
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.FillingCoreSign

/-!
# Turaev's theorems from the counts on data

The monopole counts of regular data form a centred braid system and satisfy the filling equations
of surgery presentations, so Turaev's theorems hold.

## Main results

* `SeibergWitten.MengTaubes.turaev_of_data`: both theorems.
-/

universe u

open scoped Manifold ContDiff Topology
open AlgebraicTopology GroupRing

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold OnData

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

/-- **Turaev's theorems from the counts on data.** -/
theorem turaev_of_data
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M) (w : HomologyOrientation M) :
    (2 ≤ bettiNumber 1 M →
      (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
        ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
          ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
            q = algebraMap _ _ x) ∧
      (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
        ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
          (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
            q = algebraMap _ _ x) ∧
          ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
      {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite) ∧
    (bettiNumber 1 M = 1 →
      ∃ ε : ℤˣ, ∀ (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)),
      AddSubgroup.zmultiples (QuotientAddGroup.mk t :
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤ →
      ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
        (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = (ε : ℤ) * n ∧
        GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
          GroupRing.tExpansion (Multiplicative.ofAdd t) b 1) := by
  obtain ⟨B, hB, ⟨b₁, ε, hsolid, hcentre⟩, hexterior, hglue, hpants, hinv⟩ := exists_braidSystem
  exact turaev_of_fillings B hB hsolid hcentre hglue hpants hinv hexterior M o hb w
    (exists_surgery_fillings
      (fun f g hg A hA hpos r hr b₀ hb₀ δ hδ z =>
        f.filling.chosenSign_capData f.isComparison.2 hg hA hpos hr b₀ hb₀ hδ z)
      counts.valuation (fun E α hα d hd => counts.series_eq_datumSeries hα (d := d) hd)
      (Comparison.ofDegree_restricts_of_exists_data exists_data exists_fillSign) o)

end SeibergWitten.MengTaubes

end
