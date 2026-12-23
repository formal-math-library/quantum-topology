import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The affine line over the rational numbers

The affine line with the closed points `0` and `1`, the line without the origin, and the structure
sheaf as a module over itself.
-/

open AlgebraicGeometry Polynomial

noncomputable section

namespace LanglandsStatement

/-- The affine line over the rational numbers. -/
abbrev coordinateLine : Scheme.{0} := Spec (CommRingCat.of ℚ[X])

/-- The origin of the affine line. -/
def coordinateOrigin : coordinateLine :=
  (⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩ : PrimeSpectrum ℚ[X])

/-- The origin is a closed point. -/
theorem isClosed_coordinateOrigin : IsClosed {coordinateOrigin} :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (PrincipalIdealRing.isMaximal_of_irreducible irreducible_X)

/-- The point `1` of the affine line. -/
def coordinateOne : coordinateLine :=
  (⟨Ideal.span {X - C 1}, (Ideal.span_singleton_prime (X_sub_C_ne_zero 1)).2 (prime_X_sub_C 1)⟩ :
    PrimeSpectrum ℚ[X])

/-- The point `1` is closed. -/
theorem isClosed_coordinateOne : IsClosed {coordinateOne} :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C 1))

/-- The point `1` is not the origin. -/
theorem coordinateOne_ne_coordinateOrigin : coordinateOne ≠ coordinateOrigin := fun h => by
  have h1 : X - C 1 ∈ Ideal.span {(X : ℚ[X])} :=
    (congrArg (fun p : PrimeSpectrum ℚ[X] => X - C 1 ∈ p.asIdeal) h).mp
      (Ideal.mem_span_singleton_self _)
  have h2 := eval_dvd (x := 0) (Ideal.mem_span_singleton.1 h1)
  simp at h2

/-- The two points `0` and `1` of the affine line. -/
def coordinatePair : Set coordinateLine := {coordinateOrigin, coordinateOne}

/-- The two points form a closed subset. -/
theorem isClosed_coordinatePair : IsClosed coordinatePair :=
  isClosed_coordinateOrigin.union isClosed_coordinateOne

/-- The rest of the two points is closed. -/
theorem isClosed_coordinatePair_diff : IsClosed (coordinatePair \ {coordinateOne}) := by
  rw [show coordinatePair \ {coordinateOne} = {coordinateOrigin} from
    Set.pair_sdiff_right coordinateOne_ne_coordinateOrigin.symm]
  exact isClosed_coordinateOrigin

/-- The coborders of closed subsets are everything. -/
theorem coborder_coordinatePair_subset : coborder coordinatePair ⊆ coborder {coordinateOne} :=
  fun _ _ => by simp [coborder_eq_univ_iff.2 isClosed_coordinateOne]

/-- The closure of one point lies in that of both. -/
theorem closure_coordinateOne_subset : closure {coordinateOne} ⊆ closure coordinatePair :=
  closure_mono (by simp [coordinatePair])

/-- The affine line without its origin. -/
def coordinatePuncturedLine : coordinateLine.Opens :=
  ⟨{coordinateOrigin}ᶜ, isClosed_coordinateOrigin.isOpen_compl⟩

/-- The complement of the punctured line is closed. -/
theorem isClosed_diff_coordinatePuncturedLine :
    IsClosed (Set.univ \ (coordinatePuncturedLine : Set coordinateLine)) := by
  simpa [coordinatePuncturedLine] using isClosed_coordinateOrigin

/-- The line without its origin is dense. -/
theorem dense_coordinatePuncturedLine : Dense (coordinatePuncturedLine : Set coordinateLine) :=
  coordinatePuncturedLine.2.dense ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]), fun h =>
    X_ne_zero (R := ℚ) (Ideal.mem_bot.1 ((congrArg (fun p : PrimeSpectrum ℚ[X] => X ∈ p.asIdeal)
      h).mpr (Ideal.mem_span_singleton_self _)))⟩

/-- The structure sheaf of the affine line as a module over itself. -/
abbrev coordinateLineUnit : SheafOfModules.{0} coordinateLine.ringCatSheaf :=
  SheafOfModules.unit _

/-- A function on the affine line is determined by its germ at a point. -/
theorem injective_stalkGerm_coordinateLineUnit (x : coordinateLine) :
    Function.Injective (SheafOfModules.stalkGerm coordinateLineUnit ⊤ x trivial) := by
  intro f g h
  obtain ⟨V, hxV, i, j, e⟩ := TopCat.Presheaf.germ_eq coordinateLineUnit.val.presheaf
    (U := ⊤) (V := ⊤) x trivial trivial f g h
  let V : coordinateLine.Opens := V
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  exact map_injective_of_isIntegral coordinateLine i e

/-- The stalks of the structure sheaf of the affine line are not zero. -/
theorem not_isZero_stalkAb_coordinateLineUnit (x : coordinateLine) :
    ¬ CategoryTheory.Limits.IsZero ((SheafOfModules.stalkAb _ x).obj coordinateLineUnit) :=
  fun h => one_ne_zero (α := Γ(coordinateLine, ⊤)) (injective_stalkGerm_coordinateLineUnit x
    ((AddCommGrpCat.subsingleton_of_isZero h).elim _ _))

end LanglandsStatement
