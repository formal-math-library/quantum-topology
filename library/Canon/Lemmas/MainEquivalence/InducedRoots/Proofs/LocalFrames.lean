import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.FramedChains
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LocalBases

/-!
# Frames along steps exist locally

## Main results

* `MainEquivalence.holdsSmoothLocally_hasStepFrames`: after smooth maps that cover the parameters,
  chains at one point have charts with spinors and frames along their steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
  SatakeTheory.OneLabel
open LanglandsTheory.LoopFamilies (isHecke_of_eq)
open LanglandsStatement.FactorisationOperation (colour Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} (S : LieSplitting π F' F) {ρ : FactorisationOperation.{u + 1}}
  [Subsingleton (Label ρ)] (hρ : (colour ρ).isHecke = true)

include hH hH' hρ in
/-- **Frames along steps exist locally.** -/
theorem holdsSmoothLocally_hasStepFrames :
    HoldsSmoothLocally (X := chainsOver k H' X ρ) fun b => hasStepFrames 𝒜 S ρ b.1 := by
  intro b p
  obtain ⟨y, m, ⟨i, hi, hi'⟩, hm, q, rfl⟩ := holdsSmoothLocally_commonChart (𝒜 := 𝒜)
    hH hH' π F F' hρ b p
  let q' : PrimeSpectrum y.1.algebra := q
  have := q'.isPrime
  have : Subsingleton (Label y.1.operation) := hi.subsingleton
  choose e he using fun D : RootSet y.1.operation =>
    S.exists_isBasisModulo_locally hH (induced π y.1) hi' D.after D.before q'.asIdeal
  choose g hg r key using fun D => he D (e D) le_rfl
  have : Finite (RootSet y.1.operation) :=
    Finite.of_injective RootSet.carrier fun D D' h => RootSet.ext h
  have := Fintype.ofFinite (RootSet y.1.operation)
  have hg' : ∏ D, g D ∉ q'.asIdeal := fun h =>
    let ⟨D, _, hD⟩ := q'.isPrime.prod_mem_iff.1 h
    hg D hD
  obtain ⟨z, m', hu, hm', s, rfl⟩ := exists_map_isUnit (X := chainsOver k H' X ρ) y q hg'
  have : Subsingleton (Label z.1.operation) := subsingleton_label z
  have hj : IsSpinorChart 𝒜 F (induced π z.1).chain i :=
    hi'.map hH ((chainFunctor π X).map m'.1) (isHecke_of_eq z.2 hρ)
  refine ⟨z, m ≫ m', ⟨z.2, ⟨⟨i, hi.map hH' m'.1 (isHecke_of_eq z.2 hρ)⟩, i, hj⟩,
    fun hz D' => ?_⟩, ?_, s, ?_⟩
  · let f : ChainPoint.Hom y.1 z.1 := m'.1
    let D := RootSet.comap f.operation D'
    have hD : RootSet.IsComap f.operation D D' := RootSet.isComap_comap _ D'
    have h₂ : D.before.around D.labels ≤ (D'.before.around D'.labels).lift _ := hD.before_le_lift
    have h₃ : D.after.around D.labels ≤ (D'.after.around D'.labels).lift _ := hD.after_le_lift
    rw [RootSet.labels_eq_univ, RootSet.labels_eq_univ] at h₂ h₃
    have hu' : IsUnit (f.map.hom (g D)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem g (Finset.mem_univ D))) hu
    exact ⟨e D, r D, key D z.1 f (induced π z.1) hz hj hu' h₃ h₂⟩
  · rw [(chainsOver k H' X ρ).p.map_comp]
    exact hm.comp hm'
  · rw [(chainsOver k H' X ρ).p.map_comp]
    rfl

end MainEquivalence
