import Canon.Other.Proofs.Lemmas.Algebra.ComparisonLattice.Hom
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.HomInverse
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Basic

/-!
# The comparison datum of an action

The comparison `σ`, counit, unit and dots of one colour of an action, seen through a functor, form
a comparison datum, with comparison map the comparison of the action.

## Main definitions

* `Canon.TwoKacMoody.Action.homDatum`: the datum.

## Main statements

* `Canon.TwoKacMoody.Action.homDatum_comparisonMap`: the two comparison maps agree.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex ComparisonLattice

universe u v w v' w' z

variable {k : Type z} [Field k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} (A : Action k D I) {Q : I → I → MvPolynomial (Fin 2) k} {E : Type v'}
  [Category.{w'} E] [Preadditive E] [Linear k E] (Φ : D ⥤ E)

/-- The nilHecke relation moves a dot through the comparison of one colour. -/
lemma IsQuiverHecke.dot_sigma {A : Action k D I} (hA : A.IsQuiverHecke Q) (i : I) (M : D) :
    (A.dot i).app ((A.G (neg i)).obj M) ≫ A.sigma i i M =
      A.sigma i i M ≫ (A.G (neg i)).map ((A.dot i).app M) -
        A.counitApp i M ≫ A.unitApp i M := by
  have h₁ : (A.G (pos i)).map ((A.dot i).app ((A.G (neg i)).obj M)) ≫
      A.crossApp i i ((A.G (neg i)).obj M) =
      A.crossApp i i ((A.G (neg i)).obj M) ≫ (A.dot i).app _ - 𝟙 _ := by
    rw [← hA.nilHecke_right i ((A.G (neg i)).obj M), sub_sub_cancel]
  simp only [sigma, Category.assoc, unitApp_naturality_assoc, ← Functor.map_comp]
  rw [reassoc_of% h₁, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (A.dot i).naturality, Functor.map_sub, Preadditive.comp_sub,
    A.unitApp_naturality i (A.counitApp i M)]

variable [Φ.Additive]

/-- The maps of the comparison of one colour after a functor. -/
def homDatum (hA : A.IsQuiverHecke Q) (i : I) (M : D) :
    HomDatum (Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M)))
      (Φ.obj ((A.G (neg i)).obj ((A.G (pos i)).obj M))) (Φ.obj M) where
  sigma := Φ.map (A.sigma i i M)
  counit := Φ.map (A.counitApp i M)
  unit := Φ.map (A.unitApp i M)
  x := Φ.map ((A.dot i).app ((A.G (neg i)).obj M))
  y := Φ.map ((A.G (neg i)).map ((A.dot i).app M))
  sigma_x := by rw [← Φ.map_comp, hA.dot_sigma, Φ.map_sub, Φ.map_comp, Φ.map_comp]

variable {A} (hA : A.IsQuiverHecke Q) (i : I) (M : D) (T : E)

/-- The powers of the dot followed by the counit are the dotted counits. -/
lemma homDatum_counit_x_pow (m : ℕ)
    (a : T ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M))) :
    ((A.homDatum Φ hA i M).datum (k := k) T).counit
      ((((A.homDatum Φ hA i M).datum (k := k) T).x ^ m) a) =
      a ≫ Φ.map (A.dottedCounit i m M) := by
  rw [dottedCounit, Φ.map_comp, ← Category.assoc]
  refine congrArg (· ≫ Φ.map (A.counitApp i M)) ?_
  induction m with
  | zero => rw [dotPow_zero, NatTrans.id_app, Φ.map_id, Category.comp_id]; rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, dotPow_succ_app, Φ.map_comp, ← Category.assoc]
    rfl

/-- The powers of the dot after the unit are the dotted units. -/
lemma homDatum_y_pow_unit (m : ℕ) (c : T ⟶ Φ.obj M) :
    (((A.homDatum Φ hA i M).datum (k := k) T).y ^ m)
      (((A.homDatum Φ hA i M).datum (k := k) T).unit c) =
      c ≫ Φ.map (A.dottedUnit i m M) := by
  induction m with
  | zero =>
    rw [dottedUnit, dotPow_zero, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show (c ≫ Φ.map (A.dottedUnit i m M)) ≫ Φ.map ((A.G (neg i)).map ((A.dot i).app M)) = _
    simp only [dottedUnit, dotPow_succ_app, Functor.map_comp, Category.assoc]

/-- The delta of the datum on a tuple. -/
lemma homDatum_delta_tuple (d : ℕ) (t : Fin d → (T ⟶ Φ.obj M)) :
    ((A.homDatum Φ hA i M).datum (k := k) T).delta (tuple k _ d t) =
      ∑ m, t m ≫ Φ.map (A.dottedUnit i m M) := by
  rw [tuple_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ =>
    (Datum.delta_single _ _ _).trans (homDatum_y_pow_unit Φ hA i M T m (t m))

/-- The comparison map of the datum is that of the action. -/
lemma homDatum_comparisonMap (n : ℤ) :
    ((A.homDatum Φ hA i M).datum (k := k) T).comparisonMap n = A.comparisonMap Φ n i M T := by
  refine LinearMap.ext fun p => ?_
  rw [Datum.comparisonMap_apply, A.comparisonMap_apply Φ n i M T p.1 p.2, homDatum_delta_tuple]
  exact Prod.ext rfl (funext fun m => homDatum_counit_x_pow Φ hA i M T m p.1)

end Canon.TwoKacMoody.Action

end
