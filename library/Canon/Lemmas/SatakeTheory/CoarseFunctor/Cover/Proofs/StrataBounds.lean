import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.DecidedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Diagonals

/-!
# Compact sheaves and sheaves that are connective on the strata

The tuples of points of a proper curve `X` indexed by a finite set `J` are stratified by which
points coincide.  From a compact sheaf on `B_{X^J}` there are only zero maps to the sheaves whose
restrictions to all strata are in very low degrees.

## Main results

* `SatakeTheory.CoarseFunctor.exists_distinctSpread_of_decided`: points over the strata.
* `SatakeTheory.CoarseFunctor.exists_forall_isLE_hom_eq_zero`: maps out of a compact sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral
  SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {J : Type u}
  [Finite J]

/-- **A point that decides every diagonal** lies over the stratum of one. -/
theorem exists_distinctSpread_of_decided {y : (dgPoints (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ r : Setoid J,
      y ∈ dgPointsIn ((Hom.points (spreadProj X B J ≫ tuplesToPower X J)).app _ ⁻¹'
        deRhamSet _ (constantOn X r)) ∨
      y ∈ dgPointsIn ((Hom.points (spreadProj X B J ≫ tuplesToPower X J)).app _ ⁻¹'
        deRhamSet _ (avoidingOn X J r))) :
    ∃ (r : Setoid J) (z : _), (dgPointsMap (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : J → Quotient r))).app _ z = y := by
  let a : (ofFunctor (powerPoints X J)).obj := nerveEquiv ((deRhamPoints _).app _
    ((Hom.points (spreadProj X B J ≫ tuplesToPower X J)).app _ y.1.1))
  let r := Setoid.ker (AlgebraicGeometry.BeilinsonDrinfeld.coord (I := J) a.2)
  exact ⟨r, exists_distinctSpread_of_mem_exactPart B r
    ⟨le_refl r, Set.mem_iInter₂.2 fun s hs => (hy s).resolve_left hs⟩⟩

variable [CharZero k] [IsProper X.hom]

/-- **From a compact sheaf there are only zero maps** to the sheaves in very low degrees, for a
t-structure whose connective sheaves are connective on the strata. -/
theorem exists_forall_isLE_hom_eq_zero
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)))}
    (ht : ∀ Z : qcohHo.obj (op (spreadPrestack X B J)), t.le 0 Z →
      ∀ (K : Type u) [Finite K] (f : J → K), Function.Surjective f → connectiveHo _
        ((sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)).obj Z))
    {x : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J))}
    (hx : factorsFiniteSums.{u} _ x) : ∃ a, ∀ Z, t.IsLE Z a → ∀ f : x ⟶ Z, f = 0 := by
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have := Fintype.ofFinite (Setoid J)
  obtain ⟨n, hn⟩ := exists_forall_subsingleton_hom_of_decided
    (spreadProj X B J ≫ tuplesToPower X J) Finset.univ (fun r _ => cutOut_constantOn (X := X) r)
    ((StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh _) x.as.as).2 hx)
  refine ⟨-n, fun Z hZ f => ?_⟩
  have : Subsingleton (x ⟶ Z) := hn Z.as.as fun y hy m hm => by
    obtain ⟨r, z, rfl⟩ := exists_distinctSpread_of_decided fun r => hy r (Finset.mem_univ r)
    have hle : t.le 0 (Z⟦-(n : ℤ)⟧) := (t.isLE_shift Z (-n) (-n) 0).le
    let := suspensionHasShift (isStableCategory_qcoh (spreadPrestack X B J))
    have h := (homologyVanishes_valueTuple_shift_iff
      (suspensionShiftIso (isStableCategory_qcoh (spreadPrestack X B J))) Z _ (-n) (m - n)).1 <|
        (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes (m - n))
          (valueTuple_pullback _ _ z)).mp fun a =>
            ht _ hle _ _ (Quotient.mk_surjective (s := r)) z a _ (by lia)
    rwa [sub_neg_eq_add, sub_add_cancel] at h
  exact Subsingleton.elim _ _

end SatakeTheory.CoarseFunctor

end
