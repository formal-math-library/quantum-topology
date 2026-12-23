/-
The homogeneous generator is one element of the direct limit.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.RefinedNotions.OpenBookClass.MovedGenerator
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.HatNaturality
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.NaturalityParity
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.LimitMaps
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusGenerator

/-!
# The homogeneous generator in the direct limit

Over the field with two elements a homogeneous hat class that goes to a generator of the plus group
is unique at each diagram.  Naturality maps carry the one of a diagram to the one of another, so all
of them are one element of the direct limit.

## Main result

* `RefinedNotions.OpenBookClass.floerLimit_of_eq_of_isPlusGenerator`: one element.
-/

open Set Function HeegaardFloer HeegaardFloer.MaslovParity FloerAnalysis StatementNotions
  StatementNotions.StepParity FloerTheory.VertexSequences FurtherProofs.ContactClass
  FurtherProofs.FloerNaturality FurtherProofs.OpenBook FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff Polynomial

open private commute_hat_plus from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The vertex of the plus flavour with the diagram and the path of one of the hat flavour. -/
abbrev plusVertex (n : FloerVertex X .hat s) : FloerVertex X .plus s :=
  withFlavour n .plus ((isAdmissibleFor_iff n).1.1 n.isAdmissible)

variable {n n' : FloerVertex X .hat s} {g : n.floerGroup} {g' : n'.floerGroup}

/-- Pairs of one parity have generators of one sign. -/
theorem torusSign_eq_of_levelDegree {D : AnalyticDiagram X.orientation} {G : Set D.Generator}
    {k : ℤ} {p p' : G × Flavour.hat.levels}
    (h : levelDegree (fun x : G => parity x.1) p ≡ k [ZMOD ((2 : ℕ) : ℤ)])
    (h' : levelDegree (fun x : G => parity x.1) p' ≡ k [ZMOD ((2 : ℕ) : ℤ)]) :
    torusSign D.lower D.upper p.1.1 = torusSign D.lower D.upper p'.1.1 := by
  have h1 := modEq_two_iff.1 (h.trans h'.symm)
  unfold levelDegree at h1
  rwa [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_two_mul, mul_one,
    mul_one, negOnePow_parity, negOnePow_parity] at h1

/-- Generators of one degree have one sign. -/
theorem torusSign_eq_of_sameDegree {D : AnalyticDiagram X.orientation} {x y : D.Generator}
    (h : AnalyticDiagram.IsHomogeneousGenerator.sameDegree
      (fun (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) (n : ℤ) =>
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ n)
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper))) :
    torusSign D.lower D.upper x = torusSign D.lower D.upper y := by
  obtain ⟨φ, n, -, hμ⟩ := h
  have h1 := StepParity.negOnePow_eq (x := x) (y := y) hμ
  rwa [Int.negOnePow_two_mul, eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h1

/-- The homogeneous generator has one parity. -/
theorem isHomogeneousModulo_of_isPlusGenerator
    (hg : IsPlusGenerator n.path (n.diagram.spinGenerators s) g) :
    IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 g := by
  obtain ⟨⟨v, hv⟩, -, rfl, -, hr, -⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  rcases v.support.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · exact ⟨0, v, hv, by simp [h], rfl⟩
  refine ⟨levelDegree (fun x => parity x.1) q, v, hv, fun p hp => modEq_two_iff.2 ?_, rfl⟩
  unfold levelDegree
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_two_mul, mul_one,
    mul_one, negOnePow_parity, negOnePow_parity]
  exact torusSign_eq_of_sameDegree (hr p hp q hq)

/-- **The homogeneous generator** is one element of the direct limit. -/
theorem floerLimit_of_eq_of_isPlusGenerator
    (hg : IsPlusGenerator n.path (n.diagram.spinGenerators s) g)
    (hg' : IsPlusGenerator n'.path (n'.diagram.spinGenerators s) g') :
    FloerLimit.of n g = FloerLimit.of n' g' := by
  have := finite_spinGenerators n'
  obtain ⟨φ, hφ⟩ := (hasNaturalityMaps s).exists_map (plusVertex n) (plusVertex n')
  have hc := ((hasNaturalityMaps s).areHomotopic _ _ _ _ hφ hφ).1
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hc.2 hc.1
  have h0 := isNaturalityMap_hatPart hφ
  have hc0 := ((hasNaturalityMaps s).areHomotopic _ _ _ _ h0 h0).1
  obtain ⟨m₀, hm₀⟩ := exists_inducesOnHomology hc0.2 hc0.1
  refine (floerLimit_of_apply (n := n) (n' := n') h0 hm₀ g).symm.trans (congrArg _ ?_)
  obtain ⟨k, v, hv, hk, he⟩ := (keepsParity_of_isNaturalityMap (n := n) (n' := n') h0
    hm₀).isHomogeneousModulo (isHomogeneousModulo_of_isPlusGenerator hg)
  have hs : Surjective m := fun b => by
    obtain ⟨a, ha⟩ := (bijective_floerLimit_of (plusVertex n)).2 (FloerLimit.of (plusVertex n') b)
    exact ⟨a, (bijective_floerLimit_of (plusVertex n')).1 ((floerLimit_of_apply hφ hm a).trans ha)⟩
  have h1 := isHomogeneousGenerator_apply (coefficient_of_neg n') hm hs hm₀
    (r' := fun x y => torusSign n'.diagram.lower n'.diagram.upper x.1 =
      torusSign n'.diagram.lower n'.diagram.upper y.1) hg
    ((PolynomialHomology.mem_stableCycles (commute_hat_plus (coefficient_of_neg n')).1).1 hv) he
      fun p hp p' hp' => torusSign_eq_of_levelDegree (hk p hp) (hk p' hp')
  refine eq_of_isHomogeneousGenerator
    (p := fun x => torusSign n'.diagram.lower n'.diagram.upper x.1) (coefficient_of_neg n')
    (fun _ _ _ => torusSign_eq_neg) (FloerTheory.GenericPaths.chainDifferential_mul_self
      (plusVertex n')) (fun _ _ => id) h1 ?_
  obtain ⟨v, w, e, hvw, hr, hgen⟩ := hg'
  exact ⟨v, w, e, hvw, fun p hp p' hp' => torusSign_eq_of_sameDegree (hr p hp p' hp'), hgen⟩

end RefinedNotions.OpenBookClass

end
