/-
The functions of a reductive group and of a covering group in their quantum groups.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalValues
import Canon.Lemmas.StatementNotions.GenusOne.CoveringClassical
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.QuasiRMatrixExists

/-!
# The functions of a group and of a covering group in the quantum groups

The R-matrix with one leg in the quantum group gives a map of the functions of a reductive group to
its quantum group at a root of unity.  The map of a covering group extends that of the group.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_isClassicalMap`: the map for one group.
* `StatementNotions.GenusOne.exists_covering_classicalMaps`: the maps for both groups.
-/

noncomputable section

open ChainFactorization QuantumGroup QuantumGroup.ReductiveDatum TensorProduct
open ShortProofs StatementNotions.SmallHopf
open Uq (latticeSpecialization)

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ}

/-- **The functions of a group embed in its quantum group.** -/
theorem HalfRMatrix.IsQuasi.exists_isClassicalMap {P : HalfRMatrix G q} (hP : P.IsQuasi)
    (hq : G.IsFrobeniusOrder q) {D : RibbonDatum G ℂ q} (hD : IsFactorisableBraiding D) :
    ∃ j, P.IsClassicalMap hq j ∧ Function.Injective j := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap_range_le_center_of_bicharacter (g := 1) hq
    (hD.bicharacter_nsmul_left hq)
  obtain ⟨φ, hφ⟩ := FurtherTheory.CharacterVariety.exists_algHom_of_isLoopFamily (D := D)
    (g := 1) (l := .b 0) ⟨0, .inr rfl⟩ (hP.isRMatrix.isLoopFamily D)
  obtain ⟨j, hj, hj', -⟩ := HalfRMatrix.exists_isClassicalMap hq hFr 0 hφ
  exact ⟨j, hj, hj'⟩

/-- **The functions of a group and of a covering group in their quantum groups**: the map of the
covering group extends that of the group.  The R-matrix on an object of `Rep_q(G)` is the one of the
covering group, so the quantum traces of the group are quantum traces of the covering group. -/
theorem exists_covering_classicalMaps {f : Λ →+ M} (hC : G'.cartan = G.cartan)
    (hf : Function.Injective f) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {π : G'.envelopingAlgebra ℂ →ₐ[ℂ] G.envelopingAlgebra ℂ}
    (hπe : ∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.e G' ℂ i)) =
      envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i))
    (hπf : ∀ i, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.f G' ℂ i)) =
      envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i))
    (hπh : ∀ μ : M →+ ℤ, π (envelopingAlgebra.ι G' ℂ (lieAlgebra.h G' ℂ μ)) =
      envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (μ.comp f)))
    {ι₀ : ClassicalFunctions G → ClassicalFunctions G'}
    (hι₀ : ∀ (a : ClassicalFunctions G) x, (ι₀ a).1.ofConv x = a.1.ofConv (π x))
    (hGq : SatisfiesRootOfUnityAssumption G q) {D : RibbonDatum G' ℂ q}
    (hD : IsFactorisableBraiding D) :
    ∃ (hq : G.IsFrobeniusOrder q) (hq' : G'.IsFrobeniusOrder q)
      (ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q)
      (P : HalfRMatrix G q) (P' : HalfRMatrix G' q)
      (j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q)
      (j' : ClassicalFunctions G' →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q),
      (∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i) ∧
      (∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i) ∧
      (∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x)) ∧
      P.IsQuasi ∧ P'.IsQuasi ∧ P.IsClassicalMap hq j ∧ P'.IsClassicalMap hq' j' ∧
      Function.Injective j ∧ Function.Injective j' ∧ (∀ a, j' (ι₀ a) = ι (j a)) ∧
      (∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) ι (P.matrix V) =
        P'.matrix (coveringRep hC hroot hcoroot hf V)) ∧
      ∀ V : FreeLusztigRep G ℂ q, ∃ V' : FreeLusztigRep G' ℂ q,
        repCharacter V' = AddMonoidAlgebra.mapDomain f (repCharacter V) ∧
        entriesOf (P'.matrix V') (quantumTrace G'.twoRhoCoweight V') =
          ι (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) := by
  have hq := hGq.isFrobeniusOrder
  have hq' : G'.IsFrobeniusOrder q := ⟨hq.1, hq.2.1, fun i => hC ▸ hq.2.2 i⟩
  obtain ⟨ι, hE, hF, hK⟩ : ∃ ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      latticeSpecialization ℂ G'.weightDatum q,
      (∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i) ∧
      (∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i) ∧
      ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x) := by
    obtain ⟨C', h1, h2, r, c, h3⟩ := G'
    obtain rfl : C' = G.cartan := hC
    let G' : ReductiveDatum I M := ⟨G.cartan, h1, h2, r, c, h3⟩
    have hpair (i x) : G'.weightDatum.pairing i (f x) = G.weightDatum.pairing i x :=
      congrArg ((G.cartan.d i : ℤ) * ·) (hcoroot i x)
    exact ⟨latticeSpecialization.map (R := G.weightDatum) (R' := G'.weightDatum) f hroot hpair,
      latticeSpecialization.map_E f hroot hpair, latticeSpecialization.map_F f hroot hpair,
      latticeSpecialization.map_K f hroot hpair⟩
  obtain ⟨Θ, Θ', h⟩ := exists_isQuasi_components (I := I) q
  obtain ⟨P, hP, hL, hU⟩ := h G hq
  obtain ⟨P', hP', hL', hU'⟩ := h G' hq'
  obtain ⟨D₀, hD₀⟩ := exists_isStandardBraiding hGq
  obtain ⟨j, hj, hinj⟩ := hP.exists_isClassicalMap hq hD₀.isFactorisableBraiding
  obtain ⟨j', hj', hinj'⟩ := hP'.exists_isClassicalMap hq' hD
  exact ⟨hq, hq', ι, P, P', j, j', hE, hF, hK, hP, hP', hj, hj', hinj, hinj',
    map_classicalMap hC hroot hcoroot hπe hπf hq hq' hf hE hF hK hL hL' hU hU' hπh hι₀ hj hj',
    map_matrix hC hroot hcoroot hf hE hF hK hL hL' hU hU',
    fun V => ⟨coveringRep hC hroot hcoroot hf V, repCharacter_coveringRep hC hroot hcoroot hf V,
      (map_entriesOf_quantumTrace hC hroot hcoroot hf hE hF hK hL hL' hU hU' V).symm⟩⟩

end StatementNotions.GenusOne

end
