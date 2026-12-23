import Canon.Lemmas.Soergel.Singular.Base.Maps

/-!
# The negative crossing of colours `a` and one as a retract of two smaller crossings

For the negative crossings the arrows of the square are reversed and every differential is a
quotient map, with the Koszul sign of the first crossing on the arrow from `Snd`.  The maps into
the composite and onto the crossing are those of the positive crossing.

## Main results

* `Soergel.Singular.Base.quotLowHigh_comp_toLow`: the projection is a chain map.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular.Base

variable {Q : Type*} [CommRing Q] (γ δ : Q) (D : Q[X])

/-- The evaluation of the root between the two crossings at `γ`. -/
def evalMiddle : TwoValued γ δ →ₐ[Q[X]] Q[X] :=
  AdjoinRoot.liftAlgHom (middlePoly γ δ) (Algebra.ofId Q[X] Q[X]) (C γ) (by
    simp [middlePoly])

theorem evalMiddle_middle : evalMiddle γ δ (middle γ δ) = C γ :=
  AdjoinRoot.liftAlgHom_root (middlePoly γ δ) (Algebra.ofId Q[X] Q[X]) (C γ) _

theorem evalMiddle_algebraMap (s : Q[X]) : evalMiddle γ δ (algebraMap Q[X] _ s) = s :=
  (evalMiddle γ δ).commutes s

theorem evalMiddle_middle' : evalMiddle γ δ (middle' γ δ) = C δ := by
  rw [middle', map_sub, evalMiddle_algebraMap, evalMiddle_middle]
  ring

theorem exists_eq_algebraMap_add_mul_middle (x : TwoValued γ δ) :
    ∃ p q : Q[X], x = algebraMap Q[X] _ p + algebraMap Q[X] _ q * middle γ δ := by
  rcases subsingleton_or_nontrivial Q with _ | _
  · have : Subsingleton (TwoValued γ δ) := Module.subsingleton Q[X] _
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    have h : (f %ₘ middlePoly γ δ).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f (monic_middlePoly γ δ) (fun h => by
        have := natDegree_middlePoly γ δ
        rw [h, natDegree_one] at this
        omega)
      rw [natDegree_middlePoly] at this
      omega
    refine ⟨(f %ₘ middlePoly γ δ).coeff 0, (f %ₘ middlePoly γ δ).coeff 1, ?_⟩
    have hmk : AdjoinRoot.mk (middlePoly γ δ) f =
        AdjoinRoot.mk _ (f %ₘ middlePoly γ δ) :=
      (AdjoinRoot.mk_eq_mk).2 ⟨f /ₘ middlePoly γ δ, by
        linear_combination -modByMonic_add_div f (middlePoly γ δ)⟩
    rw [hmk, eq_X_add_C_of_natDegree_le_one h]
    simp [middle, AdjoinRoot.algebraMap_eq, add_comm]

/-- The two projections and the evaluation: `r ((α - β) x) = x(γ) + (δ - β) r x`. -/
theorem fstCoeff_middle_sub_outer_mul_eq (x : TwoValued γ δ) :
    fstCoeff γ δ ((middle γ δ - outer γ δ) * x) =
      evalMiddle γ δ x + (C δ - X) * fstCoeff γ δ x := by
  obtain ⟨p, q, rfl⟩ := exists_eq_algebraMap_add_mul_middle γ δ x
  have h : (middle γ δ - outer γ δ) *
      (algebraMap Q[X] _ p + algebraMap Q[X] _ q * middle γ δ) =
      algebraMap Q[X] _ (p + q * (C γ + C δ) - q * X) * middle γ δ -
        algebraMap Q[X] _ (p * X + q * (C γ * C δ)) := by
    simp only [outer, map_add, map_sub, map_mul]
    linear_combination algebraMap Q[X] _ q * middle_sub_mul_middle_sub γ δ
  rw [h, map_sub (fstCoeff γ δ), map_add (fstCoeff γ δ)]
  simp only [fstCoeff_algebraMap_mul, fstCoeff_middle, fstCoeff_algebraMap, map_add, map_mul,
    evalMiddle_middle, evalMiddle_algebraMap]
  ring

/-! ### The differentials -/

/-- The differential of the negative crossing of colours `a` and one. -/
def quotLowHigh : Low γ δ D →ₗ[Q[X]] High δ D :=
  descend (lowTarget γ δ D) (Ideal.Quotient.mkₐ Q[X] _).toLinearMap fun c => by
    exact mk_eq_zero_of_dvd ⟨c * (X - C γ), by rw [lowTarget]; ring⟩

/-- From neither to the second only: the root between the crossings becomes `γ`. -/
def evalFst : Neither γ δ D →ₗ[Q[X]] Fst δ D :=
  descend ((outer γ δ - middle' γ δ) * algebraMap Q[X] (TwoValued γ δ) D)
    ((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ (evalMiddle γ δ).toLinearMap) fun c => by
    exact mk_eq_zero_of_dvd ⟨evalMiddle γ δ c, by
      rw [AlgHom.toLinearMap_apply, map_mul, map_mul, map_sub, outer, evalMiddle_algebraMap,
        evalMiddle_algebraMap, evalMiddle_middle', highTarget]
      ring⟩

/-- From neither to the first only. -/
def quotSnd : Neither γ δ D →ₗ[Q[X]] Snd γ δ D :=
  descend ((outer γ δ - middle' γ δ) * algebraMap Q[X] (TwoValued γ δ) D) (sndMk γ δ D) fun c => by
    exact sndMk_eq_zero_of_dvd γ δ D (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

/-- From the second only to both. -/
def quotFstBoth : Fst δ D →ₗ[Q[X]] Both D :=
  descend (highTarget δ D) (Ideal.Quotient.mkₐ Q[X] _).toLinearMap fun c => by
    exact mk_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

/-- From the first only to both, with the Koszul sign: minus the evaluation at `γ`. -/
def quotSndBoth : Snd γ δ D →ₗ[Q[X]] Both D :=
  descend (algebraMap Q[X] (TwoValued γ δ) D)
    (-((Ideal.Quotient.mkₐ Q[X] _).toLinearMap ∘ₗ (evalMiddle γ δ).toLinearMap)) fun c => by
    rw [LinearMap.neg_apply, neg_eq_zero]
    exact mk_eq_zero_of_dvd ⟨evalMiddle γ δ c, by
      rw [AlgHom.toLinearMap_apply, map_mul, evalMiddle_algebraMap, mul_comm]⟩

@[simp]
theorem quotLowHigh_mk (x : Q[X]) :
    quotLowHigh γ δ D (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

@[simp]
theorem evalFst_mk (x : TwoValued γ δ) :
    evalFst γ δ D (neitherMk γ δ D x) = Ideal.Quotient.mk _ (evalMiddle γ δ x) := rfl

@[simp]
theorem quotSnd_mk (x : TwoValued γ δ) : quotSnd γ δ D (neitherMk γ δ D x) = sndMk γ δ D x := rfl

@[simp]
theorem quotFstBoth_mk (x : Q[X]) :
    quotFstBoth δ D (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

@[simp]
theorem quotSndBoth_mk (x : TwoValued γ δ) :
    quotSndBoth γ δ D (sndMk γ δ D x) = -Ideal.Quotient.mk _ (evalMiddle γ δ x) := rfl

/-! ### The identities -/

/-- The projection is a chain map. -/
theorem quotLowHigh_comp_toLow :
    quotLowHigh γ δ D ∘ₗ toLow γ δ D = evalFst γ δ D + toHighSnd γ δ D ∘ₗ quotSnd γ δ D := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, neitherMk γ δ D x = y := Ideal.Quotient.mk_surjective y
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, toLow_mk, quotLowHigh_mk,
    evalFst_mk, quotSnd_mk, toHighSnd_mk, ← map_add, fstCoeff_middle_sub_outer_mul_eq]

end Soergel.Singular.Base
