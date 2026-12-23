/-
Every module over an A-infinity category comes from one with actions on all marked intervals.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.GluingSquare
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.ModuleRestriction

/-!
# Modules: extension to all marked intervals

Every module over an A∞ `1`-category is the restriction of one in which the families of
homeomorphisms and of collar maps act on all marked intervals, and it determines these actions up to
homotopy.

## Main results

* `PLBlob.IntervalRightModule.exists_rightModule_restrict_eq`: right modules.
* `PLBlob.IntervalLeftModule.exists_leftModule_restrict_eq`: left modules.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : IntervalCategory hom}

section RightModule

variable {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- The extension of the action on the unit interval to all marked intervals. -/
def AInfinityCategory.RightModule.extend (R : A.restrict.RightModule M) :
    IntervalRightModule A M where
  act := R.act
  act_natural := R.act_natural
  act_assoc := R.act_assoc
  families x := extendedAction (M x) (R.families x)
  families_coherent x := isCoherentAction_extendedAction (R.families_coherent x)
  families_homeo := R.extendedAction_homeo
  families_collar := R.extendedAction_collar
  families_act x y _ _ _ _ _ _ hab hbc hab' hbc' _ _ i j k _ :=
    have h (x) {J J'} (f : J ⟶ J') := (intervalEmbeddings.exists_vertex (by simp) f).imp fun φ =>
      R.extendedAction_homeo x f φ
    GluingMap.nonempty_homotopy_families (R.act_natural x y) (h x)
      (fun f => (intervalEmbeddings.exists_vertex (empty_subset _) f).imp fun φ =>
        A.families_homeo x y f φ) (h y) hab hbc hab' hbc' i j k

theorem AInfinityCategory.RightModule.restrict_extend (R : A.restrict.RightModule M) :
    R.extend.restrict = R := by
  have h : R.extend.unitFamilies = R.families := funext fun x => ofUnitChains_extendedAction
  cases R
  exact (AInfinityCategory.RightModule.mk.injEq ..).mpr ⟨rfl, h⟩

/-- The actions on all marked intervals are unique up to homotopy. -/
theorem IntervalRightModule.nonempty_homotopy (D D' : IntervalRightModule A M) (x : Obj)
    (J J' : OneBall) : Nonempty (Homotopy (D.families x J J') (D'.families x J J')) := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J J'
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_vertex (T := {0}) (by simp) f
  exact nonempty_homotopy_of_vertex_eq (intervalEmbeddings.contraction _ J J')
    ((D.families_homeo x f φ hφ).trans (D'.families_homeo x f φ hφ).symm)

/-- Every **right module** over an A∞ `1`-category is the restriction of one in which the families of
homeomorphisms and of collar maps act on all marked intervals.  The category acts on both in the
same way, and the actions of the families are unique up to homotopy. -/
theorem IntervalRightModule.exists_rightModule_restrict_eq (R : A.restrict.RightModule M) :
    ∃ D : IntervalRightModule A M, D.restrict = R ∧
      ∀ D' : IntervalRightModule A M, D'.restrict = R → D'.act = D.act ∧
        ∀ x J J', Nonempty (Homotopy (D'.families x J J') (D.families x J J')) :=
  ⟨R.extend, R.restrict_extend, fun D' h =>
    ⟨congrArg AInfinityCategory.RightModule.act h, D'.nonempty_homotopy R.extend⟩⟩

end RightModule

section LeftModule

variable {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- The extension of the action on the unit interval to all marked intervals. -/
def AInfinityCategory.LeftModule.extend (L : A.restrict.LeftModule N) :
    IntervalLeftModule A N where
  act := L.act
  act_natural := L.act_natural
  act_assoc := L.act_assoc
  families x := extendedAction (N x) (L.families x)
  families_coherent x := isCoherentAction_extendedAction (L.families_coherent x)
  families_homeo := L.extendedAction_homeo
  families_collar := L.extendedAction_collar
  families_act x y _ _ _ _ _ _ hab hbc hab' hbc' _ _ i j k _ :=
    have h (x) {J J'} (f : J ⟶ J') := (intervalEmbeddings.exists_vertex (by simp) f).imp fun φ =>
      L.extendedAction_homeo x f φ
    GluingMap.nonempty_homotopy_families (L.act_natural x y)
      (fun f => (intervalEmbeddings.exists_vertex (empty_subset _) f).imp fun φ =>
        A.families_homeo x y f φ) (h y) (h x) hab hbc hab' hbc' i j k

theorem AInfinityCategory.LeftModule.restrict_extend (L : A.restrict.LeftModule N) :
    L.extend.restrict = L := by
  have h : L.extend.unitFamilies = L.families := funext fun x => ofUnitChains_extendedAction
  cases L
  exact (AInfinityCategory.LeftModule.mk.injEq ..).mpr ⟨rfl, h⟩

/-- The actions on all marked intervals are unique up to homotopy. -/
theorem IntervalLeftModule.nonempty_homotopy (D D' : IntervalLeftModule A N) (x : Obj)
    (J J' : OneBall) : Nonempty (Homotopy (D.families x J J') (D'.families x J J')) := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J J'
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_vertex (T := {1}) (by simp) f
  exact nonempty_homotopy_of_vertex_eq (intervalEmbeddings.contraction _ J J')
    ((D.families_homeo x f φ hφ).trans (D'.families_homeo x f φ hφ).symm)

/-- Every **left module** over an A∞ `1`-category is the restriction of one in which the families of
homeomorphisms and of collar maps act on all marked intervals.  The category acts on both in the
same way, and the actions of the families are unique up to homotopy. -/
theorem IntervalLeftModule.exists_leftModule_restrict_eq (L : A.restrict.LeftModule N) :
    ∃ D : IntervalLeftModule A N, D.restrict = L ∧
      ∀ D' : IntervalLeftModule A N, D'.restrict = L → D'.act = D.act ∧
        ∀ x J J', Nonempty (Homotopy (D'.families x J J') (D.families x J J')) :=
  ⟨L.extend, L.restrict_extend, fun D' h =>
    ⟨congrArg AInfinityCategory.LeftModule.act h, D'.nonempty_homotopy L.extend⟩⟩

end LeftModule

end PLBlob

end
