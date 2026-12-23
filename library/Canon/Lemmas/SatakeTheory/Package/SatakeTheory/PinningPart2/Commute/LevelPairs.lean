import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairDetection
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.CupPairs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Unique
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.Parts

/-!
# The classes of a level and of their cup products are cup pairs

On a smooth proper variety the classes out of the structure module of an element of the total
pushforward of a holonomic module zero off a closed subset, and those of its cup product with a
class of the subset, are cup pairs on the components of each dimension, and the latter vanish below
the degree of the class.

## Main results

* `SatakeTheory.exists_areCupPairs_levelClasses`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry DerivedCategory
  TopologicalSpace ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {a : ℕ}
      {x : Paired.closedCohomology X hZ a}

omit [IsAlgClosed k] [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- Elements with the same image under two maps of products of functors, the first of them
injective, are zero in the same components. The functors are variables, so that they are not
compared by unfolding. -/
private theorem apply_eq_zero_of_heq {C : Type*} [Category* C] {R : Type u} [Ring R]
    {F F' G : ℕ → C ⥤ ModuleCat.{u} R} (η : ∀ n, F n ⟶ G n) (ζ : ∀ n, F' n ⟶ G n)
    {P P' Q : C ⥤ ModuleCat.{u} R} {d : P ⟶ Q} {c : P' ⟶ Q} (hP : P = moduleProduct F)
    (hP' : P' = moduleProduct F') (hQ : Q = moduleProduct G) (hd : d ≍ moduleProductMap η)
    (hc : c ≍ moduleProductMap ζ) {M : C} (hi : Function.Injective (d.app M).hom) {h : P'.obj M}
    {h' : P.obj M} (e : (d.app M).hom h' = (c.app M).hom h) {u : ∀ n, (F' n).obj M}
    {u' : ∀ n, (F n).obj M} (hu : h ≍ u) (hu' : h' ≍ u') {n : ℕ} (hn : u n = 0) : u' n = 0 := by
  subst hP hP' hQ
  cases hd
  cases hc
  cases hu
  cases hu'
  have hr : Function.Injective (Pi.map fun n => ((η n).app M).hom) := hi
  refine Pi.map_injective.1 hr n ?_
  rw [map_zero]
  exact (congrFun e n).trans ((congrArg ((ζ n).app M).hom hn).trans (map_zero _))

/-- A cup product is zero in the dimensions in which the class is. -/
theorem Paired.IsCupProduct.apply_eq_zero {e : ℤ} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (hcup : Paired.IsCupProduct x h h')
    (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) {n : ℕ}
    (hn : h n = 0) : h' n = 0 :=
  apply_eq_zero_of_heq (P := pointPushforward X (e + a)) (P' := pointPushforward X e)
    (Q := compactDeRham X hZ.isLocallyClosed (e + a)) (d := deRhamRestriction X hZ (e + a))
    (c := Paired.closedCup x e)
    (F := fun m => IntExt.functor (C := SheafOfModules.{u} (differentialOperatorSheaf X)) k
      (structureModuleOfDim X m) ((m : ℤ) + (e + a)))
    (F' := fun m => IntExt.functor (C := SheafOfModules.{u} (differentialOperatorSheaf X)) k
      (structureModuleOfDim X m) ((m : ℤ) + e))
    (fun m => SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
      (structureModuleOfDim X m) hZ m (e + a))
    (fun m => supportCupMap hZ.isLocallyClosed (structureModuleOfDim X m) m e (x m)) rfl rfl rfl
    HEq.rfl HEq.rfl (bijective_deRhamRestriction_of_isZeroOff hZ hM hsupp (e + a)).1 hcup HEq.rfl
    HEq.rfl hn

variable [QuasiCompact X.hom]

/-- The inclusion of the part of the structure module on the components of dimension `n`. -/
def structureModuleOfDimι (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] (n : ℕ) :
    structureModuleOfDim X n ⟶ structureModule X :=
  sectionsSupportedInι (structureModule X) (dimensionLocus X n)

omit [IsAlgClosed k] [IsProper X.hom] in
/-- The class on the components of dimension `n` of an element of one degree. -/
theorem gradedPre_levelClasses {e : ℤ} {h : (pointPushforward X e).obj M}
    {y : (totalPointPushforward X).obj M}
    (hy : y = DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h) (n q : ℕ) :
    gradedPre (structureModuleOfDimι X n) (levelClasses X y) q =
      if hq : (q : ℤ) = n + e then h n ⟨q, hq⟩ else 0 := by
  refine (sectionsSupportedInι_comp_classesEquiv X y n ((q : ℤ) - n) ⟨q, by omega⟩).trans ?_
  subst hy
  by_cases hq : (q : ℤ) = n + e
  · obtain rfl : e = (q : ℤ) - n := by omega
    rw [dif_pos hq]
    exact componentPart_lof X n _ _ h
  · rw [dif_neg hq]
    exact componentPart_lof_of_ne X n (by omega) _ h

variable [∀ T : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]

/-- **The classes of an element and of its cup product are cup pairs** on the components of each
dimension, and those of the product vanish below the degree of the class. -/
theorem exists_areCupPairs_levelClasses (x : Paired.closedCohomology X hZ a) (n : ℕ) :
    ∃ χ : ShiftedHom
          ((singleFunctor _ 0).obj
            ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X n)))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) (((2 * n : ℕ) : ℤ) - a) →+
        ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n))
          ((singleFunctor _ 0).obj (structureModuleOfDim X n)) ((2 * n : ℕ) : ℤ),
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)), IsHolonomicDModule M →
        (∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) →
        ∀ (e : ℤ) (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M),
          Paired.IsCupProduct x h h' → ∀ y y' : (totalPointPushforward X).obj M,
          y = DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h →
          y' = DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a) h' →
          AreCupPairs (restrictToClosed (structureModuleOfDim X n) hZ) χ a
            (gradedPre (structureModuleOfDimι X n) (levelClasses X y))
            (gradedPre (structureModuleOfDimι X n) (levelClasses X y')) := by
  obtain ⟨χ, hχ⟩ := exists_isCupPair_of_isCupProduct x n
  refine ⟨χ, fun M hM hsupp e h h' hcup y y' hy hy' => ?_⟩
  have : IsIso (restrictToClosed M hZ) := isIso_restrictToClosed hZ fun y hy =>
    Semipurity.isZero_stalkAb_of_isZeroOn
      (hsupp ⟨Zᶜ, hZ.isOpen_compl⟩ disjoint_compl_left) (x := y) hy
  exact areCupPairs_of_intExt (by ring) (h n) (h' n) (fun q hq hq' => hχ M e h h' q hq hq' hcup)
    (hcup.apply_eq_zero hM hsupp) (gradedPre_levelClasses hy n) (gradedPre_levelClasses hy' n)

end SatakePackage.SatakeTheory

end
