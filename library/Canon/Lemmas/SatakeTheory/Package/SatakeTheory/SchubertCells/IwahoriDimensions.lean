import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.ClosedUnionClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriPaving
import Canon.SatakeTheory.GrassmannianClass

/-!
# The cells of the parts and Schubert varieties of a level, and their classes

The part of level `N` of the affine Grassmannian and its Schubert varieties are closed unions of
cells indexed by the translations of that level, each cell in the part of the ambient variety of
the dimension of its chart. So the cohomology of a Schubert variety has, in all degrees together,
one dimension for each translation in the closure of its orbit.

## Main results

* `SatakeTheory.exists_cellStrata`: the cells, their dimensions, the closed unions.
* `SatakeTheory.exists_sum_finrank_closedCohomology_schubertVariety`: the count of classes.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

open HopfAlgebra TopologicalSpace

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints sectionsAlgebra SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The chart at a translation lies in the part of the dimension of its coordinates. -/
theorem cellOpen_le_dimensionLocus (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    (l : X →+ ℤ) (N : ℕ) :
    cellOpen Fw l N ≤ dimensionLocus (ρ.latticeAmbient N k)
      (Fintype.card (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j)) :=
  le_dimensionLocus_of_coordinateSystem (isAffineOpen_cellOpen Fw l N)
    (CoordinateSystem.ofMvPolynomial
      ((MvPolynomial.renameEquiv k (Fintype.equivFin _).symm).trans (cellEquiv Fw l N)))

include hG in
/-- A Schubert variety with a point of level `N` is spanned by the closure of its orbit. -/
theorem schubertVariety_eq_closure_levelPoints {N : ℕ} {μ : X →+ ℤ}
    (hne : (ρ.schubertPoints P N μ).Nonempty) :
    ρ.schubertVariety P N μ = closure (ρ.levelPoints N (closure (P.arcOrbit μ))) := by
  refine (ρ.schubertVariety_subset_closure_levelPoints P μ).antisymm
    (closure_minimal ?_ isClosed_closure)
  rw [← ρ.schubertVariety_inter_closedPoints hG P hne]
  exact Set.inter_subset_left

include hG in
/-- **The cells of a level**: strata indexed by its translations, with their codimensions and the
dimensions of the ambient along them; the part of the level and its Schubert varieties are closed
unions of them. -/
theorem exists_cellStrata (N : ℕ) :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (m d : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} → ℕ),
      (∀ a, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) (m a)) ∧
      (∀ a, S.stratum a ⊆ dimensionLocus (ρ.latticeAmbient N k) (d a)) ∧
      (∀ a, m a ≤ d a) ∧
      (∀ a a', a ≤ a' → S.stratum a ⊆ closure (S.stratum a')) ∧
      (∃ T, S.closedUnion T = grassmannianPart ρ N ∧ ∀ a, a ∈ T) ∧
      ∀ μ, P.IsDominant μ → (ρ.schubertPoints P N μ).Nonempty →
        ∃ T, S.closedUnion T = ρ.schubertVariety P N μ ∧
          ∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit μ) := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, _, hev, -, -, -, -, -⟩ := P.exists_cellDatum hG
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨hfin, o, S, m, hcell, hsub, hcount, -, horder, hunion⟩ :=
    exists_iwahoriStrata_le (N := N) (b := b) hG P ρ hev htor F hroot hsurj Fw
  refine ⟨hfin, o, S, m,
    fun a => Fintype.card (Σ j, LatticeSlot Fw a.1 N j × OtherSlot Fw a.1 N j), hcell,
    fun a => (hsub a).trans (cellOpen_le_dimensionLocus P ρ Fw a.1 N),
    fun a => le_trans (Nat.le_add_right _ _) (hcount a).le, horder, ?_,
    fun μ hμ hne => ?_⟩
  · obtain ⟨T, hT, hmem⟩ := hunion Set.univ isClosed_univ fun _ _ _ _ => Set.subset_univ _
    exact ⟨T, hT, fun a => (hmem a).2 trivial⟩
  · rw [schubertVariety_eq_closure_levelPoints hG P ρ hne]
    exact hunion _ isClosed_closure fun l x hx hxs =>
      mem_closure_arcOrbit_of_mem_cell (b := b) hG P hev htor hμ hx hxs

include hG in
/-- **The count of the classes of a Schubert variety**: over all degrees, one for each translation
in the closure of the orbit. -/
theorem exists_sum_finrank_closedCohomology_schubertVariety {N : ℕ} {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) (hne : (ρ.schubertPoints P N μ).Nonempty)
    (hZ : IsClosed (ρ.schubertVariety P N μ)) :
    (∀ a, FiniteDimensional k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a)) ∧
    ∃ s : Finset ℕ,
      (∀ a ∉ s, Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) = 0) ∧
      ∑ a ∈ s, Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) =
        Nat.card {l : X →+ ℤ // P.grassmannianPoint l ∈ closure (P.arcOrbit μ)} := by
  classical
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨hfin, o, S, m, d, hcell, hdim, hle, -, -, hS⟩ := exists_cellStrata hG P ρ N
  obtain ⟨T, hT, hmem⟩ := hS μ hμ hne
  have := Fintype.ofFinite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}
  have h : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z), S.closedUnion T = Z → ∀ a,
      FiniteDimensional k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) ∧
      Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) =
        Nat.card {b // b ∈ T ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
    rintro Z hZ rfl a
    exact finrank_closedCohomology_cells S hcell hdim T a
  refine ⟨fun a => (h hZ hT a).1,
    (Finset.univ.filter (· ∈ T)).image fun b => 2 * (d b - m b), fun a ha => ?_, ?_⟩
  · rw [(h hZ hT a).2]
    have : IsEmpty {b // b ∈ T ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := ⟨fun b =>
      ha (Finset.mem_image.2 ⟨b.1, by simp [b.2.1], by
        have := b.2.2
        have := hle b.1
        omega⟩)⟩
    exact Nat.card_of_isEmpty
  · refine (Finset.sum_congr rfl fun a _ => (h hZ hT a).2.trans ?_).trans
      ((Finset.card_eq_sum_card_image _ _).symm.trans ?_)
    · refine (Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)).trans
        (Nat.card_eq_finsetCard _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hle b
      exact and_congr_right fun _ => by omega
    · refine (Nat.card_eq_finsetCard _).symm.trans (Nat.card_congr ?_)
      refine
        { toFun := fun b => ⟨b.1.1, (hmem b.1).1 (Finset.mem_filter.1 b.2).2⟩
          invFun := fun l => ⟨⟨l.1, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 l.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P hne l.2
      exact ρ.isBounded_of_class_eq hG P he hg

end SatakePackage.SatakeTheory

end
