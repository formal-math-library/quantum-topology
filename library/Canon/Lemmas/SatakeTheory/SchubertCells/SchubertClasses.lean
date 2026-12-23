import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.SchubertCells.ClosedUnionRestriction
import Canon.Lemmas.SatakeTheory.SchubertCells.CodimensionUnions
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# Classes of a level and classes of its Schubert varieties

On the part of level `N` of the affine Grassmannian every family of classes on finitely many
Schubert varieties without common translations is the restriction of one class, and Schubert
varieties that contain all translations of the level detect classes.

## Main results

* `SatakeTheory.exists_natural_closedRestriction`: the natural restrictions.
* `SatakeTheory.exists_classes_restr_schubertVarieties`: surjectivity.
* `SatakeTheory.classes_eq_zero_of_restr_schubertVarieties`: detection.
* `SatakeTheory.exists_surjective_restr_of_codimension`: classes of one codimension.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open HopfAlgebra TopologicalSpace

namespace SatakeTheory

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints sectionsAlgebra SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- Restriction to a smaller closed subset is natural. -/
theorem exists_natural_closedRestriction {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {Z Z' : Set T} (hZ : IsClosed Z)
    (hZ' : IsClosed Z') (h : Z' ⊆ Z) :
    ∃ η : extendByZero (R := R) hZ.isLocallyClosed ⟶ extendByZero hZ'.isLocallyClosed,
      ∀ M, IsCanonical (η.app M) :=
  have hc : coborder Z ⊆ coborder Z' := by
    rw [coborder_eq_univ_iff.2 hZ, coborder_eq_univ_iff.2 hZ']
  ⟨extendByZeroTrans _ _ hc (closure_mono h), fun _ => isCanonical_extendByZeroTrans hc _⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {ι : Type*}
  (μ : ι → X →+ ℤ) (hμ : ∀ i, P.IsDominant (μ i))
  (hne : ∀ i, (ρ.schubertPoints P N (μ i)).Nonempty)

include hG hμ hne in
/-- The cells of a level and the closed unions of them that are the given Schubert varieties. -/
theorem exists_cells_schubertVarieties :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (m d : {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)} → ℕ)
      (C : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (E : ι → LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}),
      (∀ a, IsCellChart (ρ.latticeAmbient N k) (S.stratum a) (m a)) ∧
      (∀ a, S.stratum a ⊆ dimensionLocus (ρ.latticeAmbient N k) (d a)) ∧
      S.closedUnion C = grassmannianPart ρ N ∧ (∀ a, a ∈ C) ∧
      (∀ i, S.closedUnion (E i) = ρ.schubertVariety P N (μ i)) ∧
      ∀ i a, a ∈ E i ↔ P.grassmannianPoint a.1 ∈ closure (P.arcOrbit (μ i)) := by
  obtain ⟨hfin, o, S, m, d, hcell, hdim, -, -, ⟨C, hC, hall⟩, hS⟩ := exists_cellStrata hG P ρ N
  choose E hE hmem using fun i => hS (μ i) (hμ i) (hne i)
  exact ⟨hfin, o, S, m, d, C, E, hcell, hdim, hC, hall, hE, hmem⟩

include hG hμ hne in
/-- **Classes of a level restrict onto the families of classes of Schubert varieties without
common translations.** -/
theorem exists_classes_restr_schubertVarieties [Finite ι]
    (hdisj : ∀ i j l, P.grassmannianPoint l ∈ closure (P.arcOrbit (μ i)) →
      P.grassmannianPoint l ∈ closure (P.arcOrbit (μ j)) → i = j)
    (η : ∀ i, extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
        (isClosed_grassmannianPart ρ N).isLocallyClosed ⟶
      extendByZero (isClosed_closure (s := ρ.schubertPoints P N (μ i))).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))) {a : ℕ}
    (x : ∀ i, Paired.closedCohomology (ρ.latticeAmbient N k)
      (isClosed_closure (s := ρ.schubertPoints P N (μ i))) a) :
    ∃ y : Paired.closedCohomology (ρ.latticeAmbient N k) (isClosed_grassmannianPart ρ N) a, ∀ i n c,
      (y n).1 (IntExt.precomp (k := k)
        ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))
        (structureModuleOfDim (ρ.latticeAmbient N k) n) _ c) = (x i n).1 c := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨hfin, o, S, m, d, C, E, hcell, hdim, hC, hall, hE, hmem⟩ :=
    exists_cells_schubertVarieties hG P ρ μ hμ hne
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z)
      {Z' : ι → Set (ρ.latticeAmbient N k).left} (hZ' : ∀ i, IsClosed (Z' i)),
      S.closedUnion C = Z → (∀ i, S.closedUnion (E i) = Z' i) →
      ∀ (η : ∀ i, extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
          hZ.isLocallyClosed ⟶ extendByZero (hZ' i).isLocallyClosed),
      (∀ i n, IsCanonical ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))) →
      ∀ x : ∀ i, Paired.closedCohomology (ρ.latticeAmbient N k) (hZ' i) a,
      ∃ y : Paired.closedCohomology (ρ.latticeAmbient N k) hZ a, ∀ i n c,
        (y n).1 (IntExt.precomp (k := k)
          ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))
          (structureModuleOfDim (ρ.latticeAmbient N k) n) _ c) = (x i n).1 c := by
    rintro Z hZ Z' hZ' rfl hE'
    obtain rfl : (fun i => S.closedUnion (E i)) = Z' := funext hE'
    intro η hη x
    exact exists_closedCohomology_restr_cells S hcell hdim E (fun i b _ => hall b)
      (fun i j b hi hj => hdisj i j b.1 ((hmem i b).1 hi) ((hmem j b).1 hj)) η hη x
  exact key (isClosed_grassmannianPart ρ N) (fun _ => isClosed_closure) hC hE η hη x

include hG hμ hne in
/-- **Schubert varieties with all translations of a level detect its classes.** -/
theorem classes_eq_zero_of_restr_schubertVarieties
    (hcov : ∀ l, ρ.IsBounded N (P.loopPoint l) →
      ∃ i, P.grassmannianPoint l ∈ closure (P.arcOrbit (μ i)))
    (η : ∀ i, extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
        (isClosed_grassmannianPart ρ N).isLocallyClosed ⟶
      extendByZero (isClosed_closure (s := ρ.schubertPoints P N (μ i))).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))) {a : ℕ}
    (x : Paired.closedCohomology (ρ.latticeAmbient N k) (isClosed_grassmannianPart ρ N) a)
    (hx : ∀ i n c, (x n).1 (IntExt.precomp (k := k)
      ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))
      (structureModuleOfDim (ρ.latticeAmbient N k) n) _ c) = 0) : x = 0 := by
  obtain ⟨hfin, o, S, m, d, C, E, hcell, hdim, hC, hall, hE, hmem⟩ :=
    exists_cells_schubertVarieties hG P ρ μ hμ hne
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z)
      {Z' : ι → Set (ρ.latticeAmbient N k).left} (hZ' : ∀ i, IsClosed (Z' i)),
      S.closedUnion C = Z → (∀ i, S.closedUnion (E i) = Z' i) →
      ∀ (η : ∀ i, extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
          hZ.isLocallyClosed ⟶ extendByZero (hZ' i).isLocallyClosed),
      (∀ i n, IsCanonical ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))) →
      ∀ x : Paired.closedCohomology (ρ.latticeAmbient N k) hZ a,
      (∀ i n c, (x n).1 (IntExt.precomp (k := k)
        ((η i).app (structureModuleOfDim (ρ.latticeAmbient N k) n))
        (structureModuleOfDim (ρ.latticeAmbient N k) n) _ c) = 0) → x = 0 := by
    rintro Z hZ Z' hZ' rfl hE'
    obtain rfl : (fun i => S.closedUnion (E i)) = Z' := funext hE'
    intro η hη x hx
    exact closedCohomology_eq_zero_of_restr S hcell hdim E (fun i b _ => hall b)
      (fun b _ => (hcov b.1 b.2).imp fun i hi => (hmem i b).2 hi) η hη x
      fun i n => Subtype.ext (LinearMap.ext fun c => hx i n c)
  exact key (isClosed_grassmannianPart ρ N) (fun _ => isClosed_closure) hC hE η hη x hx

end SatakeTheory

namespace SatakeTheory

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints sectionsAlgebra SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG P in
/-- **The classes of degree `2 q` with supports in the part of a level** come from a closed subset
of it in the part of dimension `n` of dimension at most `n - q`. -/
theorem exists_surjective_restr_of_codimension (N n q : ℕ) :
    ∃ (D : Set (ρ.latticeAmbient N k).left) (hD : IsClosed D), D ⊆ grassmannianPart ρ N ∧
      D ⊆ dimensionLocus (ρ.latticeAmbient N k) n ∧
      topologicalKrullDim ↥D ≤ ((n - q : ℕ) : WithBot ℕ∞) ∧
      ∀ η : extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
          (isClosed_grassmannianPart ρ N).isLocallyClosed ⟶ extendByZero hD.isLocallyClosed,
        IsCanonical (η.app (structureModuleOfDim (ρ.latticeAmbient N k) n)) →
        Function.Surjective fun y : Abelian.Ext.{u}
            ((extendByZero hD.isLocallyClosed).obj
              (structureModuleOfDim (ρ.latticeAmbient N k) n))
            (structureModuleOfDim (ρ.latticeAmbient N k) n) (2 * q) =>
          (Abelian.Ext.mk₀ (η.app (structureModuleOfDim (ρ.latticeAmbient N k) n))).comp y
            (zero_add (2 * q)) := by
  obtain ⟨hfin, o, S, m, d, hcell, hdim, -, horder, ⟨C, hC, -⟩, -⟩ := exists_cellStrata hG P ρ N
  obtain ⟨D, hDC, hDn, hDdim, hsurj⟩ :=
    exists_restr_eq_of_codimension S hcell hdim horder n q C
  have key : ∀ {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z), S.closedUnion C = Z →
      ∀ η : extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
          hZ.isLocallyClosed ⟶ extendByZero (S.isClosed_closedUnion D).isLocallyClosed,
        IsCanonical (η.app (structureModuleOfDim (ρ.latticeAmbient N k) n)) →
        Function.Surjective fun y : Abelian.Ext.{u}
            ((extendByZero (S.isClosed_closedUnion D).isLocallyClosed).obj
              (structureModuleOfDim (ρ.latticeAmbient N k) n))
            (structureModuleOfDim (ρ.latticeAmbient N k) n) (2 * q) =>
          (Abelian.Ext.mk₀ (η.app (structureModuleOfDim (ρ.latticeAmbient N k) n))).comp y
            (zero_add (2 * q)) := by
    rintro Z hZ rfl η hη
    rw [hη.eq (S.isCanonical_restr _ hDC)]
    exact hsurj
  exact ⟨_, S.isClosed_closedUnion D, hC ▸ S.closedUnion_mono hDC, hDn, hDdim,
    fun η hη => key (isClosed_grassmannianPart ρ N) hC η hη⟩

end SatakeTheory

end
