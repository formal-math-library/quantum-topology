import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ProductCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# Crystals on the Whittaker orbits

The orbit of `t ^ ν` is a locally closed part of the affine Grassmannian.  So crystals on the affine
Grassmannian that vanish off this orbit are crystals on the affine space of the orbit, and the same
holds with parameters.

## Main results

* `SatakeTheory.MainEquivalence.exists_cutOut_orbitPoint`: orbits are locally closed.
* `SatakeTheory.MainEquivalence.isEquivalenceOnto_orbitPoint_of_le`,
  `SatakeTheory.MainEquivalence.isEquivalenceOnto_orbitPoint`: crystals with parameters.
* `SatakeTheory.MainEquivalence.isEquivalenceOnto_orbitPoint_base_of_le`,
  `SatakeTheory.MainEquivalence.isEquivalenceOnto_orbitPoint_base`: crystals without parameters.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos

section

variable {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)

include hm

/-- **The orbits are locally closed**, and immersed in the affine Grassmannian. -/
theorem exists_cutOut_orbitPoint (ν : X →+ ℤ) :
    ∃ S O S' O', CutOut (framedChains k H 1) S O ∧ CutOut (framedChains k H 1) S' O' ∧
      (∀ z z', Function.Bijective ((orbitPoint D b m ν).map : (z ⟶ z') → _)) ∧
        ∀ Q, IsReduced ((framedChains k H 1).p.obj Q) →
          (Q ∈ S ∩ O' ↔ ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨z, hz⟩ := b.exists_forall_root'_pos
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  have hy (i : ι) (hi : b.IsPos i) : m i ≤ D.P.root' i (|n| • z) := by
    have h1 : m i ≤ |n| := (hn ⟨i, rfl⟩).trans (le_abs_self n)
    have h2 := hz i hi
    rw [map_zsmul, smul_eq_mul]
    nlinarith [abs_nonneg n]
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint (ν + |n| • z))
  obtain ⟨hU, _⟩ := (exists_orbitLoop D R hroot hev htor b hlpos ρ ν _ hm hy).1 N
    (hasLevel_iff_isBounded.1 (hN N le_rfl))
  obtain ⟨S, O, S', O', hS, hS', h⟩ := exists_cutOut_of_isImmersion hU
  exact ⟨S, O, S', O', hS, hS', bijective_map_ofLoop hU, h⟩

/-- **Crystals on the affine Grassmannian that vanish off an orbit** are those on the affine space
of the orbit, with parameters. -/
theorem isEquivalenceOnto_orbitPoint_of_le (ν : X →+ ℤ) (Z : ClassicalPrestack k) :
    IsEquivalenceOnto (colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) Z)))
      (zeroColours (avoiding ((framedChains k H 1).prod Z)
        {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q.fst)})) ⊤ := by
  obtain ⟨S, O, S', O', hS, hS', hff, h⟩ :=
    exists_cutOut_orbitPoint hH R hroot hev htor hlpos hm ν
  exact isEquivalenceOnto_timesMap hS hS' hff h Z

/-- **Crystals on the affine Grassmannian that vanish off an orbit** are those on the affine space
of the orbit. -/
theorem isEquivalenceOnto_orbitPoint_base_of_le (ν : X →+ ℤ) :
    IsEquivalenceOnto (colourPullback (deRhamMap (orbitPoint D b m ν)))
      (zeroColours (avoiding (framedChains k H 1)
        {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)})) ⊤ := by
  obtain ⟨S, O, S', O', hS, hS', hff, h⟩ :=
    exists_cutOut_orbitPoint hH R hroot hev htor hlpos hm ν
  exact isEquivalenceOnto_of_cutOut hS hS' hff h

end

/-- Crystals with parameters on the orbits of the group that belongs to the heights of roots. -/
theorem isEquivalenceOnto_orbitPoint (ν : X →+ ℤ) (Z : ClassicalPrestack k) : IsEquivalenceOnto
    (colourPullback (deRhamMap (timesMap (orbitPoint D b b.height ν) Z)))
    (zeroColours (avoiding ((framedChains k H 1).prod Z)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height ν).obj z ⟶ Q.fst)})) ⊤ :=
  isEquivalenceOnto_orbitPoint_of_le hH R hroot hev htor hlpos
    (fun _ _ _ h => (b.height_add h).ge) ν Z

/-- Crystals on the orbits of the group that belongs to the heights of roots. -/
theorem isEquivalenceOnto_orbitPoint_base (ν : X →+ ℤ) : IsEquivalenceOnto
    (colourPullback (deRhamMap (orbitPoint D b b.height ν)))
    (zeroColours (avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height ν).obj z ⟶ Q)})) ⊤ :=
  isEquivalenceOnto_orbitPoint_base_of_le hH R hroot hev htor hlpos
    (fun _ _ _ h => (b.height_add h).ge) ν

end SatakeTheory.MainEquivalence
