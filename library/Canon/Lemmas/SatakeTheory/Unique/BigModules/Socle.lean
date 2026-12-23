/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Components
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Basic
import Canon.Lemmas.SatakeTheory.Unique.BigModules.MinimalSupport
import Canon.Lemmas.SatakeTheory.Unique.BigModules.NilpotentFields

/-!
# Every big Satake module contains an intersection cohomology module

A submodule of minimal support lives on the closure of one cell and has sections near its base
point, none of which vanishes near it. There the fields of the cell group are nilpotent, so the
intersection cohomology module of the cell maps to it.

## Main results

* `SatakeTheory.IsBigSatakeModule.exists_hom_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  MatrixRealisation Opposite Topology TopologicalSpace

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- An irreducible support in finitely many Schubert varieties has a closed point in a cell in
whose closure it lies. -/
theorem exists_mem_support_schubertPoints
    (hirr : IsIrreducible {x : (ρ.latticeAmbient N k).left |
      ∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (M.over U)})
    (hM : IsBigSatakeModule ρ P N M) :
    ∃ (ν : X →+ ℤ) (y : (ρ.latticeAmbient N k).left),
      P.IsDominant ν ∧ y ∈ ρ.schubertPoints P N ν ∧
      (∀ U : (ρ.latticeAmbient N k).left.Opens, y ∈ U → ¬ IsZero (M.over U)) ∧
      ∀ x, (∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (M.over U)) →
        x ∈ closure (ρ.schubertCell P N ν) := by
  classical
  obtain ⟨S, hS⟩ := hM.2.1
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  set s := {x : (ρ.latticeAmbient N k).left |
    ∀ U : (ρ.latticeAmbient N k).left.Opens, x ∈ U → ¬ IsZero (M.over U)}
  have hcl : IsClosed s := isClosed_support M
  obtain ⟨t, ht, hcov⟩ := ρ.exists_finset_schubertVariety_subset hG P (N := N)
  obtain ⟨C, hC, hsC⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr
    (t.image fun ν => closure (ρ.schubertCell P N ν ∩ s))
    (fun C hC => by
      obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hC
      exact isClosed_closure)
    (fun x hx => by
      obtain ⟨m, -, hxm⟩ := Set.mem_iUnion₂.1 (ρ.support_subset_of_isZeroOn P hS hx)
      obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 (hcov m hxm)
      exact Set.mem_sUnion.2
        ⟨_, Finset.mem_image_of_mem _ hν, subset_closure ⟨hxν, hx⟩⟩)
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hC
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (closure_nonempty_iff.1 (hirr.nonempty.mono hsC))
    ((ρ.isLocallyClosed_schubertCell P ν).inter hcl.isLocallyClosed)
  exact ⟨ν, y, ht ν hν, (ρ.schubertCell_inter_closedPoints hG P (ht ν hν)).subset ⟨hy.1, hyc⟩,
    hy.2, fun x hx => closure_mono Set.inter_subset_left (hsC hx)⟩

/-- **A non-zero big Satake module receives a non-zero map from an intersection cohomology
module.** -/
theorem IsBigSatakeModule.exists_hom_ne_zero (hM : IsBigSatakeModule ρ P N M) (h0 : ¬ IsZero M) :
    ∃ (ν : X →+ ℤ) (L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      P.IsDominant ν ∧ ρ.IsIntersectionCohomology P N ν L ∧ ∃ f : L ⟶ M, f ≠ 0 := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  obtain ⟨M', i, _, hM'q, hM'0, hinj⟩ := exists_minimalSupport hM.1 h0
  have hM' := hM.of_mono i hM'q
  obtain ⟨ν, y, hν, hy, hys, hsub⟩ :=
    exists_mem_support_schubertPoints hG (isIrreducible_support hM'0 hinj) hM'
  obtain ⟨hb, h, hh⟩ := ρ.exists_jetTranslation_eq_loopClosedPoint hG P hy
  obtain ⟨L, hL⟩ := ρ.exists_isIntersectionCohomology hG P hν hb
  let φ := ArcGroup.jetPoint h (2 * N)
  let e := ρ.jetTranslation N φ
  obtain ⟨j⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hM'.2.2 hM'.1
  have hne : ∀ W : (ρ.latticeAmbient N k).left.Opens,
      ρ.loopClosedPoint N (P.loopPoint ν) ∈ W → ¬ IsZeroOn M' W := fun W hW hz =>
    ρ.not_isZeroOn_transport_of_support e hys W (hh.symm ▸ hW) (hz.of_mono j.inv)
  let F := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨d, v, hd, hbr, ⟨f, hf⟩, htan, hn⟩ := exists_nilpotent_cellFields F ν N hG hν hb
  have hpt : ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertPoints P N ν :=
    ⟨_, ⟨hb, 1, by simp⟩, rfl⟩
  have hx₀ := ((ρ.schubertCell_inter_closedPoints hG P hν).superset hpt).1
  have hsupp : ∀ W : (ρ.latticeAmbient N k).left.Opens, IsZero (M'.over W) → IsZeroOn M' W :=
    fun W => (SheafOfModules.isZero_over_iff M').1
  obtain ⟨g, hg⟩ := exists_hom_ne_zero_of_nilpotentFields (ρ.isLocallyClosed_schubertCell P ν)
    (ρ.isIrreducible_schubertCell hG P hν hb) hL.2 (isAffineOpen_cellOpen F ν N) v hbr f hx₀ hf
    (fun a g hg => ρ.notMem_basicOpen_of_primeIdealOf (isAffineOpen_cellOpen F ν N)
      (htan _ (ρ.preimage_ambientAction_schubertCell hG P hν) a g) hg)
    ((IsEmbedding.inclusion (closure_minimal (fun x hx => hx.1) isClosed_closure :
        closure (ρ.schubertCell P N ν) ⊆
          ρ.schubertVariety P N ν)).isInducing.topologicalKrullDim_le.trans
      (ρ.topologicalKrullDim_schubertVariety_le hG P hν ⟨_, hpt⟩ hd))
    hM'.1 (hsupp _ (isZero_over_of_locally fun x hx => by
      by_contra! hx'
      exact hx (hsub x hx'))) (fun W hW => hinj W fun hz => hne W hW (hsupp W hz)) hne
    (fun a => hn L hL.2.isHolonomic.isQuasicoherent
      (IsIntersectionCohomology.isInvariantAlong hG P ρ hν hL) a)
    fun a => hn M' hM'.1 hM'.2.2 a
  exact ⟨ν, L, hν, hL, g ≫ i, fun h => hg (by rwa [← cancel_mono i, zero_comp])⟩

end SatakeTheory
