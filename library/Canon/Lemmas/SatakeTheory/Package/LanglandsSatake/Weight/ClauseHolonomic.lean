import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.PointDualCommutes
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.DeRhamDualityHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.DeRhamStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellVanishing

/-!
# The weight clauses from the operations on holonomic complexes

With the six operations on holonomic complexes Poincaré duality holds on a smooth proper variety,
so the vanishing of the cohomology of a Satake module on each semi-infinite cell off one degree
gives the bijections to the closures and the splitting of cohomology by weights.

## Main results

* `LanglandsSatake.hasNatDuality_structureModuleOfDim`: Poincaré duality for each dimension.
* `LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim`: the shifts are holonomic.
* `LanglandsSatake.weightClauses`: vanishing, the bijections and the splitting.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory DirectSum LanglandsStatement
  SatakePackage.LanglandsStatement

universe w u

namespace SatakePackage.LanglandsSatake

open SatakePackage

section

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

omit [IsAlgClosed k] in
/-- The shifts of the part of the structure module of each dimension are holonomic. -/
theorem holonomicComplexes_shift_structureModuleOfDim (n : ℕ) (a : ℤ) :
    holonomicComplexes X (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧) :=
  (holonomicComplexes X).le_shift a _
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) n))

omit [IsAlgClosed k] [IsProper X.hom] in
/-- The shifts of a holonomic module are holonomic. -/
theorem holonomicComplexes_shift_single {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) (a : ℤ) :
    holonomicComplexes X (((singleFunctor _ 0).obj M)⟦a⟧) :=
  (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)

/-- Poincaré duality of the parts on a scheme equal to that of a smooth proper variety. -/
theorem hasNatDuality_structureModuleOfDim_of_obj_eq (V : SmoothVariety k)
    {Y : Over (Spec (CommRingCat.of k))}
    (hY : V.obj = Y) [Smooth Y.hom] [IsProper Y.hom] (n : ℕ) :
    HasNatDuality (holonomicComplexes Y) k ((singleFunctor _ 0).obj (structureModuleOfDim Y n))
      (((singleFunctor _ 0).obj (structureModuleOfDim Y n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  subst hY
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation (k := k))
  obtain ⟨hcomm⟩ :=
    holonomicPreservation.nonempty_pointDual nonempty_holDual_derivedInverseImage_iso V
  exact hasNatDuality_structureModuleOfDim_of_operations holonomicPreservation V I
    (I.nonempty_bang_iso_push_line fun U W =>
      holonomicPreservation.nonempty_projectionDual U W nonempty_holDual_derivedInverseImage_iso)
    hcomm n

/-- **Poincaré duality** on a smooth proper variety, for each dimension. -/
theorem hasNatDuality_structureModuleOfDim (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) :=
  hasNatDuality_structureModuleOfDim_of_obj_eq ⟨X, ‹_›, inferInstance, inferInstance⟩ (Y := X) rfl n

end

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- A Satake module vanishes outside the cells. -/
theorem isZero_stalkAb_of_notMem_semiInfiniteCell
    (hcover : ∀ m, ρ.schubertVariety P N m ⊆ ⋃ l, ρ.semiInfiniteCell P N l)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) (x) (hx : x ∉ ⋃ l, ρ.semiInfiniteCell P N l) : Limits.IsZero
      ((SheafOfModules.stalkAb (differentialOperatorSheaf (ρ.latticeAmbient N k)) x).obj A) := by
  obtain ⟨S, hS⟩ := hA.2.1
  exact Semipurity.isZero_stalkAb_of_isZeroOn
    (hS ⟨_, ((Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun l _ =>
      isClosed_closure).isOpen_compl⟩ disjoint_compl_left)
    fun h => hx (Set.iUnion₂_subset (fun l _ => hcover l) h)

include hG in
/-- **The weight functors of a Satake module**: their vanishing off one degree, the bijections to
the closures and the splitting of cohomology. -/
theorem weightClauses
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) :
    (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
      Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
        (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) ∧
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let _ : PartialOrder (X →+ ℤ) := P.dominanceOrder hG
  exact exists_split_of_cells (t := P.twoRho) (holonomicComplexes (ρ.latticeAmbient N k))
    (fun n a => holonomicComplexes_shift_structureModuleOfDim (ρ.latticeAmbient N k) n a)
    (fun n => hasNatDuality_structureModuleOfDim (ρ.latticeAmbient N k) n)
    (fun a => holonomicComplexes_shift_single hA.1 a) (ρ.isLocallyClosed_semiInfiniteCell P N)
    (ρ.isClosed_semiInfiniteClosure P N) (ρ.isClosed_semiInfiniteClosure_diff_cell P N)
    (ρ.disjoint_semiInfiniteCell hG P) (ρ.semiInfiniteClosure_eq_iUnion_cells hG P)
    (ρ.finite_setOf_semiInfiniteCell_nonempty hG P)
    (fun l m h => P.twoRho_ne_of_dominanceLE hG h.le h.ne)
    (fun l j hj => MatrixRealisation.subsingleton_compactDeRham_semiInfiniteCell hG P ρ hA l hj)
    (isZero_stalkAb_of_notMem_semiInfiniteCell ρ P N (ρ.schubertVariety_subset_iUnion_cells hG P)
        hA)
    fun _ => rfl

end SatakePackage.LanglandsSatake

end
