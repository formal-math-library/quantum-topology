import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorCharts

/-!
# Common charts with spinors

Every chain of bundles at one point has, after smooth maps of algebras that cover the spectrum, a
chart that is one with spinors for the chain and for the chain of induced bundles.

## Main results

* `MainEquivalence.holdsSmoothLocally_commonChart`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
  SatakeTheory.OneLabel
open LanglandsTheory.LoopFamilies (nodeAt nodeAt_nodeAt isHecke_of_eq)
open LanglandsStatement.FactorisationOperation (colour Label)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') (π : H →ₐc[k] H') {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} (F : AdjointForm k H)
  (F' : AdjointForm k H')

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] in
/-- A frame of a bundle gives one of the induced bundle. -/
theorem hasFrame_induced {A : ChainPoint.{u, w} X (hopfGroup k H')} {n : ChainNode A.operation}
    (h : HasFrame A n) : HasFrame (induced π A).chain n :=
  h.imp' (· ≫ ((induced π A).along n).hom) fun s hs =>
    ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) ((induced π A).along n).hom_proj)).trans hs

include hH hH' in
/-- **Common charts exist locally.** -/
theorem holdsSmoothLocally_commonChart {ρ : FactorisationOperation.{u + 1}}
    [Subsingleton (Label ρ)] (h : (colour ρ).isHecke = true) :
    HoldsSmoothLocally (X := chainsOver k H' X ρ) fun b => ∃ i, IsSpinorChart 𝒜 F' b.1 i ∧
      IsSpinorChart 𝒜 F (induced π b.1).chain i := by
  intro b p
  obtain ⟨y, m, ⟨i, hi⟩, hm, q, rfl⟩ := holdsSmoothLocally_isSpinorChart (𝒜 := 𝒜) hH' F' h b p
  let q' : PrimeSpectrum y.1.algebra := q
  have := q'.isPrime
  have := hi.subsingleton
  obtain ⟨g, hg, key⟩ := exists_isSpinorChart_locally hH F (A := (induced π y.1).chain) hi.isHecke
    hi.mem (fun n => hasFrame_induced π (hi.exists_frame n)) q'.asIdeal
  obtain ⟨z, m', hu, hm', r, rfl⟩ := exists_map_isUnit (X := chainsOver k H' X ρ) y q hg
  have := subsingleton_label z
  have hz := isHecke_of_eq z.2 h
  refine ⟨z, m ≫ m', ⟨i, hi.map hH' m'.1 hz, key ((chainFunctor π X).map m'.1) hz hu⟩, ?_, r, ?_⟩
  · rw [(chainsOver k H' X ρ).p.map_comp]
    exact hm.comp hm'
  · rw [(chainsOver k H' X ρ).p.map_comp]
    rfl

end MainEquivalence
