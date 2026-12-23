import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagLocusCells
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightOutside

/-!
# The weight subspaces are classes supported on the flag closures

The flag closure of `l` contains the closure of the opposite semi-infinite orbit of `l` and misses
the closures of the other cocharacters of its degree, so the classes of weight `l` of a Satake
module are supported on it.

## Main results

* `LanglandsSatake.mem_classesOutside_flagClosure`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsStatement

namespace SatakePackage.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- **Classes of weight `l` are supported on the flag closure of `l`.** -/
theorem mem_classesOutside_flagClosure (hA : ρ.IsSatakeModule P N A) {l : X →+ ℤ}
    {w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A}
    (hw : w ∈ ρ.closureWeights P N l A) (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + l P.twoRho}) :
    w n m ∈ classesOutside ⟨(flagClosure F N l)ᶜ, (isClosed_flagClosure F hG l).isOpen_compl⟩
      (structureModuleOfDim (ρ.latticeAmbient N k) n) A m.1 := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨P', htorus, hroots, hneg, -, -, -, -⟩ := exists_oppositeBorel hG P
  have hsub := fun q => semiInfiniteClosure_subset_flagClosure F hG P' htorus hroots (N := N) q
  exact classesOutside_mono (Set.compl_subset_compl.2 (hsub l)) _ _ _
    (mem_classesOutside_of_mem_closureWeights hG ρ htorus hneg
      (fun q p hpq hd => Set.disjoint_of_subset_left (hsub q)
        (disjoint_flagClosure_semiInfiniteClosure F hG hpq hd.le)) hA hw n m)

end SatakePackage.LanglandsSatake

end
