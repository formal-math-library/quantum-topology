import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.EmptinessTheory
import Canon.Lemmas.CobordismProgram.MonotoneSquareAdjoint
import Canon.Lemmas.StandardForms.AnySize.FamilyValues

/-!
# The theory that records where the bordisms are empty, on round discs

## Main definitions

* `StandardForms.AnySize.emptinessLifted E`: this theory, on the lifted surfaces.

## Main results

* `StandardForms.AnySize.occurs_disc_iff`: where a round disc is not empty.
* `StandardForms.AnySize.emptinessLifted_end`: the values at the ends of the round discs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The theory that records where the bordisms are empty, on the lifted surfaces. -/
def emptinessLifted : liftGamma.{0} (ncPart E) ⟶ monotoneSquareGamma true :=
  { app := fun _ => { app := fun _ => { app := fun _ => ↾ULift.down } } } ≫
    emptinessTrans (EuclideanSpace ℝ (Fin 2)) E

variable {E}

/-- A round disc is not empty between the cuts of the first direction at the lower cut of the second
one, and empty at the upper cut. -/
theorem occurs_disc_iff (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (u : Fin 2) :
    Occurs k.1.1 (placesBetween (0 : Fin 2) 1) 0 1 u u ↔ u = 0 := by
  constructor
  · rintro ⟨β, -, z, hz, -, h1, -⟩
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨v, c, x, b, -, -, -, hiff⟩ := k.2.2 z.1.1.2.2
    obtain ⟨w, a, -, he⟩ := (hiff z rfl).1 hz
    have ht : z.1.1.2.1 1 = -(w 0 ^ 2 + w 1 ^ 2) := congrArg (·.1.1.2.1 1) he
    by_contra hu
    have h2 := (k.2.1 1 u z.1.1.2.2).1.symm.trans_lt h1
    rw [if_neg (Fin.val_ne_zero_iff.2 hu), ht] at h2
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · rintro rfl
    obtain ⟨v, c, x, b, -, hc, -, hiff⟩ := k.2.2 (ExtSimplex.vertex 0)
    have hbd : (c 0 * (3 / 2) + c 1 * (3 / 4)) ^ 2 < 4 := by
      nlinarith [sq_nonneg (c 0 * (3 / 4) - c 1 * (3 / 2))]
    refine ⟨(0 : Fin 1), ⟨by decide, le_rfl⟩,
      roundPoint E v c x b (ExtSimplex.vertex 0) ![3 / 2, 3 / 4] 0,
      (hiff _ rfl).2 ⟨![3 / 2, 3 / 4], 0, by simp; norm_num, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine (k.2.1 0 _ _).1.trans_lt ?_
      show -4 < c 0 * (3 / 2) + c 1 * (3 / 4)
      nlinarith
    · refine lt_of_lt_of_eq ?_ (k.2.1 0 _ _).2.symm
      show c 0 * (3 / 2) + c 1 * (3 / 4) < 4
      nlinarith
    · refine (k.2.1 1 _ _).1.trans_lt ?_
      show (-4 : ℝ) < -((3 / 2) ^ 2 + (3 / 4) ^ 2)
      norm_num
    · refine lt_of_lt_of_eq ?_ (k.2.1 1 _ _).2.symm
      show -((3 / 2 : ℝ) ^ 2 + (3 / 4) ^ 2) < -2
      norm_num

/-- The value of this theory on a round disc goes from an endomorphism of the unit other than the
identity to the identity. -/
theorem emptinessLifted_disc (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (u : Fin 2) :
    (monotoneSquareNerve.square (up := true) (i := 1) (j := 1)
      ((((emptinessLifted E).app (1 : ℕ)).app cellTop.2).app (op ⦋0⦌) (ULift.up k.1))).val 0 1 u u =
        decide (u = 1) := by
  refine (emptySquare_val k.1 _ (by decide) le_rfl).trans ?_
  exact decide_eq_decide.2 ((not_congr (occurs_disc_iff k u)).trans (by omega))

/-- At the boundary circle of a disc it is not the identity, at the empty target it is. -/
theorem emptinessLifted_end (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (j : Fin 2) :
    (monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
      ((((emptinessLifted E).app (1 : ℕ)).app ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋1⦌))).app
        (op ⦋0⦌) (ULift.up (discArrow E j k)))).val 0 1 0 0 = decide (j = 1) := by
  refine Eq.trans ?_ (emptinessLifted_disc k j)
  have hd : discArrow E j k =
      ((Functor.uncurry.obj (ncPart E)).map (topHom (discEnd j))).app (op ⦋0⦌) k.1 :=
    congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (((Functor.uncurry.obj (ncPart E)).map (topHom (discEnd j))).app (op ⦋0⦌) k.1))
        ((Functor.uncurry.obj (ncPart E)).map_id _)
  rw [uncurry_map_topHom_discEnd] at hd
  have h := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (ULift.up k.1))
    (((emptinessLifted E).app (1 : ℕ)).naturality (topHom (discEnd j)).2)
  refine (congrArg (fun p => (monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
    ((((emptinessLifted E).app (1 : ℕ)).app ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋1⦌))).app
        (op ⦋0⦌) (ULift.up p))).val 0 1 0 0) hd).trans ?_
  refine (congrArg (fun p => (monotoneSquareNerve.square (up := true) (i := 1) (j := 0) p).val 0 1 0 0)
    h).trans ?_
  fin_cases j <;> rfl

end StandardForms.AnySize
