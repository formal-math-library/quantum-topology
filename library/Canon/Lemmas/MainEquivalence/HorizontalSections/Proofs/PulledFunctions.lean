import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues

/-!
# Maps of algebras at points, from functions that are pulled back

If every function on `Y'` is the pullback of a function on `Y` along `g : Y' ⟶ Y`, and `y'` is an
initial point of `Y'`, then the map of algebras under an edge of points from `y` to `g y'` is onto
on `π₀`: the functions on `Y'` are the elements of the algebra of `y'`, and the value at `y'` of a
function that is pulled back is the image of its value at `y`.

## Main results

* `MainEquivalence.surjective_piZeroMap_of_pullFunction`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k} {g : Y' ⟶ Y}
  (h : ∀ b : End (unitObject Y'), ∃ a, pullFunction g a = b)

include h in
/-- If all functions are pulled back, then every element of the algebra of an initial point comes
from the value of the structure sheaf at a point that maps to it. -/
theorem surjective_sheafValueMap_of_pullFunction {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (hv' : IsStronglyInitial v')
    (E : Edge v ((dgPointsMap g).app _ v')) :
    Function.Surjective (sheafValueMap (unitObject Y) E).ring.hom := by
  intro r
  have e := sheafValue_pullback g (unitObject Y) v'
  obtain ⟨r', rfl⟩ : ∃ r', (eqToHom e).ring.hom r' = r := by
    have : IsIso (eqToHom e).ring :=
      inferInstanceAs (IsIso (RingModule.ringFunctor.map (eqToHom e)))
    exact (ConcreteCategory.bijective_of_isIso (eqToHom e).ring).2 r
  obtain ⟨b, rfl⟩ := (bijective_functionValue ((hoPull g).obj (unitObject Y)) hv').2 r'
  obtain ⟨a, rfl⟩ := h b
  exact ⟨functionValue (unitObject Y) v a, (sheafValueMap_functionValue _ E a).trans
    (functionValue_pullFunction g (unitObject Y) v' a).symm⟩

include h in
/-- If all functions are pulled back, then every element of the algebra of an initial point comes
from the algebra of a point that maps to it. -/
theorem surjective_pointMap_of_pullFunction {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (hv' : IsStronglyInitial v')
    (E : Edge v ((dgPointsMap g).app _ v')) :
    Function.Surjective (pointMap (animatedAlgebras.piZero k) Y.proj
      (E.map (dgPoints.point Y))).hom := by
  let F := (unitObject Y).as.as
  have hn : pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y)) ≫
      (sheafPointRing F ((dgPointsMap g).app _ v')).hom =
      (sheafPointRing F v).hom ≫ (sheafValueMap (unitObject Y) E).ring :=
    (congrArg (· ≫ _) (pointRingFunctor_map_homMk _ _ _)).symm.trans
      ((sheafPointRingIso F).hom.naturality (HomotopyCategory.homMk E.toTruncated))
  have h₁ := (ConcreteCategory.bijective_of_isIso
    (sheafPointRing F ((dgPointsMap g).app _ v')).hom).1
  intro b
  obtain ⟨a', ha'⟩ := surjective_sheafValueMap_of_pullFunction h hv' E
    ((sheafPointRing F ((dgPointsMap g).app _ v')).hom.hom b)
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (sheafPointRing F v).hom).2 a'
  exact ⟨a, h₁ ((congrArg (fun q => q.hom a) hn).trans ha')⟩

omit [CharZero k] in
/-- The last edge but an invertible one of a composite that is onto on algebras is onto on
algebras. -/
theorem surjective_piZeroMap_of_compStruct {X : SSet.{u + 1}}
    (q : X ⟶ (animatedAlgebras k : SSet.{u + 1})) {w x y z : X _⦋0⦌} {i : Edge w x} {e : Edge x y}
    {j : Edge y z} {c : Edge x z} {E : Edge w z} (J : j.InvStruct) (s : Edge.CompStruct e j c)
    (t : Edge.CompStruct i c E)
    (hE : Function.Surjective (pointMap (animatedAlgebras.piZero k) q E).hom) :
    Function.Surjective (animatedAlgebras.piZeroMap (q.app _ e.edge)) := by
  have hc : pointMap (animatedAlgebras.piZero k) q i ≫ pointMap (animatedAlgebras.piZero k) q e ≫
      pointMap (animatedAlgebras.piZero k) q j = pointMap (animatedAlgebras.piZero k) q E :=
    (congrArg (_ ≫ ·) (pointMap_compStruct _ q s)).trans (pointMap_compStruct _ q t)
  have hJ := (pointMap_compStruct (animatedAlgebras.piZero k) q J.homInvId).trans
    (pointMap_edge_id (animatedAlgebras.piZero k) q _)
  have hj : Function.Injective (pointMap (animatedAlgebras.piZero k) q j).hom :=
    Function.LeftInverse.injective (g := (pointMap (animatedAlgebras.piZero k) q J.inv).hom)
      fun b => congrArg (fun m => m.hom b) hJ
  refine (animatedAlgebras.homEquiv_map_piZero_iff RingHom.surjective_respectsIso
    (e.map q)).1 fun b => ?_
  obtain ⟨a, ha⟩ := hE ((pointMap (animatedAlgebras.piZero k) q j).hom b)
  exact ⟨(pointMap (animatedAlgebras.piZero k) q i).hom a,
    hj ((congrArg (fun m => m.hom a) hc).trans ha)⟩

include h in
/-- If all functions on `Y'` are pulled back from `Y`, then the algebra of an initial point of `Y'`
is a quotient on `π₀` of the algebra of every point of `Y` that maps to its image. -/
theorem surjective_piZeroMap_of_pullFunction {y' : Y'.points _⦋0⦌} (hy' : IsStronglyInitial y')
    {y : Y.points _⦋0⦌} (e : Edge y ((Hom.points g).app _ y')) :
    Function.Surjective (animatedAlgebras.piZeroMap (Y.proj.app _ e.edge)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  have hT := isEquivalence_toAnimated k
  obtain ⟨v', κ, hκ⟩ := (isEquivalence_dgPoints_fst hT Y').exists_edge_to_app y'
  obtain ⟨J⟩ := hκ.nonempty_invStruct
  have hv' := (isEquivalence_dgPoints_fst hT Y').isStronglyInitial_of_app (hy'.of_invStruct J)
  obtain ⟨v, i, hi⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_to_app y
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk (κ.map (Hom.points g)).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm
  obtain ⟨E, ⟨t⟩⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_lift
    (x' := (dgPointsMap g).app _ v') I.inv c
  exact surjective_piZeroMap_of_compStruct Y.proj (J.map (Hom.points g)) s t
    (surjective_pointMap_of_pullFunction h hv' E)

end MainEquivalence
