import Canon.Lemmas.MainEquivalence.TStructure.Proofs.TupleValues
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorBounds
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.BoundedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects

/-!
# Maps from compact sheaves to crystals at the lines of divisors

Out of a compact sheaf there are only zero maps to sheaves that are low enough at all points. So a
crystal on the stack of lines that is bounded above, far enough, near the lines of degree `d` has
only zero maps from a given compact sheaf at the lines of `d` points, wherever the points are.

## Main results

* `MainEquivalence.exists_forall_homologyVanishes_hom_eq_zero`: sheaves that are low at all points.
* `MainEquivalence.exists_forall_isLENearDegree_hom_eq_zero`: crystals at the lines of divisors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Simplicial
open ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor.Joint
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The values of an inverse image along a composite, from one inverse image. -/
theorem valueTuple_pullback_comp {U V W : Prestack k} (f : U ⟶ V) (g : V ⟶ W)
    (M : (QCoh W : SSet.{u + 1}) _⦋0⦌) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    valueTuple U ((underlyingPullback (f ≫ g)).app _ M) y =
      valueTuple V ((underlyingPullback g).app _ M) ((dgPointsMap f).app _ y) := by
  rw [valueTuple_pullback, valueTuple_pullback, dgPointsMap_comp]
  rfl

/-- **Maps from a compact sheaf** to sheaves of low degrees at all points are zero. -/
theorem exists_forall_homologyVanishes_hom_eq_zero {W : Prestack k}
    {N : StableHomotopy (isStableCategory_qcoh W)} (hN : factorsFiniteSums.{u} _ N) :
    ∃ b : ℤ, ∀ M : StableHomotopy (isStableCategory_qcoh W),
      (∀ y, ∀ n < b, ∀ a, ((valueTuple W M.as.as y).obj a).toDGModule.HomologyVanishes n) →
        ∀ f : N ⟶ M, f = 0 := by
  obtain ⟨b, hb⟩ := exists_forall_subsingleton_hom_of_sparse
    ((StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh W) N.as.as).2 hN)
    (P := fun b => {M | ∀ y, ∀ n < (b : ℤ), ∀ a,
      ((valueTuple W M y).obj a).toDGModule.HomologyVanishes n})
    fun y m => ⟨(m + 1).toNat, fun b hb M hM => hM y m (by omega)⟩
  exact ⟨b, fun M hM f => (hb M.as.as hM).elim _ _⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Compact sheaves and crystals near the lines of a degree**: out of a compact sheaf `N` there
are only zero maps to the values at the lines of divisors of a crystal that is low enough near the
lines of their degree. The bound depends on `N` alone. -/
theorem exists_forall_isLENearDegree_hom_eq_zero {W : Prestack k}
    {N : StableHomotopy (isStableCategory_qcoh W)} (hN : factorsFiniteSums.{u} _ N) :
    ∃ b : ℤ, ∀ {κ : Type u} [Fintype κ] (s : W ⟶ tuplesDeRham X κ)
      {P : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)},
        IsLENearDegree P (Fintype.card κ) b →
          Subsingleton (N ⟶ (sheafPullback (s ≫ divisorOfTuple X κ)).obj P) := by
  obtain ⟨b, hb⟩ := exists_forall_homologyVanishes_hom_eq_zero hN
  refine ⟨-b, fun {κ} _ s {P} hP => ?_⟩
  have := isIso_stackTuples X κ
  let M : StableHomotopy (isStableCategory_qcoh W) :=
    (sheafPullback (s ≫ divisorOfTuple X κ)).obj P
  let M' := (sheafPullback (divisorOfTuple X κ)).obj P
  have h₀ : stackTuples X κ ≫ divisorOfTuple X κ =
      ClassicalPrestack.deRhamMap (divisorMap X κ) := by
    rw [divisorOfTuple, IsIso.hom_inv_id_assoc]
  have e : (sheafPullback (stackTuples X κ)).obj M' =
      (sheafPullback (ClassicalPrestack.deRhamMap (divisorMap X κ))).obj P :=
    (congrArg (fun F : _ ⥤ _ => F.obj P) (sheafPullback_comp _ _)).symm.trans
      (congrArg (fun f => (sheafPullback f).obj P) h₀)
  have h (y) (n) (hn : n < b) (a) :
      ((valueTuple W M.as.as y).obj a).toDGModule.HomologyVanishes n := by
    have h := homologyVanishes_of_isLE_chartComplex (M := M') (b := -b) (fun w _ =>
      (congrArg (fun M => ((chartComplex w).obj M).IsLE (-b)) e).mpr
        (isLE_chartComplex_divisorMap hP w)) ((dgPointsMap s).app _ y) (n := n) (by omega)
    have h' : valueTuple W M.as.as y = valueTuple _ M'.as.as ((dgPointsMap s).app _ y) :=
      valueTuple_pullback_comp s (divisorOfTuple X κ) P.as.as y
    exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      h').mpr h a
  exact ⟨fun f g => (hb M h f).trans (hb M h g).symm⟩

end MainEquivalence

end
