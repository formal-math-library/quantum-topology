import Canon.ChainFactorization.CalabiYau.Extended
import Canon.Lemmas.ChainFactorization.CalabiYau.ThickenedIntervals

/-!
# An extended Calabi–Yau category with a contractible part

Over the rationals, every sequence of intervals gets the rationals with a contractible square-zero
ideal adjoined.  The product, the units, the pairing and the copairing are the identity and the
higher operations vanish.  It is quasi-isomorphic, not isomorphic, to the category whose values
are the rationals.

## Main definitions

* `ChainFactorization.Thickening.thickened`: the extended category of dimension zero.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace ChainFactorization.Thickening

open OnePoint (Triple tripleDeg tripleD tripleMul)

noncomputable section

variable {Λ : Type u}

/-- One for the product, the units, the pairing and the copairing, zero for the higher
operations. -/
def scalar : Disc Λ → ℚ
  | .mult L _ => if L.length = 3 then 1 else 0
  | .unit _ => 1
  | .pairing _ _ => 1
  | .copairing _ _ => 1

/-- A disc multiplies by its scalar. -/
def act (g : Disc Λ) (α : List (Λ × Λ)) :
    (intervals Λ).obj (α ++ g.source) →ₗ[ℚ] (intervals Λ).obj (α ++ g.target) :=
  scalar g • (LinearMap.id : Triple →ₗ[ℚ] Triple)

theorem act_apply (g : Disc Λ) (α : List (Λ × Λ)) (x : Triple) :
    (act g α x : Triple) = scalar g • x := rfl

/-- The nested operations cancel. -/
theorem relationSum_eq_zero (L : List Λ) (h : 2 ≤ L.length) (α : List (Λ × Λ)) :
    (intervals Λ).relationSum act L h α = 0 := by
  apply LinearMap.ext
  intro x
  simp only [IntervalFunctor.relationSum, LinearMap.sum_apply]
  have term : ∀ r s hrs hs hs', ((intervals Λ).relationTerm act L h r s hrs hs hs' α x : Triple) =
      scalar (.mult (outer L r s) (length_outer L r s hrs hs')) •
        scalar (.mult (block L r s) (length_block L r s hrs hs)) • (x : Triple) :=
    fun _ _ _ _ _ => rfl
  by_cases h4 : L.length = 4
  · simp only [h4, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [term, scalar, outer, block, h4]
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hrs
    · rw [LinearMap.smul_apply]
      refine (congrArg _ ?_).trans (smul_zero _)
      rw [term, smul_smul]
      refine (congrArg (· • (x : Triple)) ?_).trans (zero_smul ℚ _)
      simp [scalar, outer, block]
      omega
    · rfl

variable (Λ) in
/-- The thickened category of dimension zero. -/
def thickened : UnitalExtendedCalabiYau.{0, u, 0} ℚ Λ 0 where
  toIntervalFunctor := intervals Λ
  act := act
  act_mem g α {p x} hx := by
    change (scalar g • (x : Triple)) ∈ tripleDeg (p + g.deg 0)
    by_cases hg : scalar g = 0
    · rw [hg, zero_smul]; exact zero_mem _
    · have hd : g.deg 0 = 0 := by
        cases g with
        | mult L h =>
          by_cases h3 : L.length = 3
          · simp [Disc.deg, h3]
          · simp [scalar, h3] at hg
        | _ => simp [Disc.deg]
      rw [hd, add_zero]
      exact Submodule.smul_mem _ _ hx
  d_act g α x := by
    have key : ∀ y : Triple, tripleD (scalar g • y) =
        (g.deg 0).negOnePow • (scalar g • tripleD y) := fun y => by
      cases g with
      | mult L h =>
        by_cases h3 : L.length = 3 <;> simp [scalar, Disc.deg, h3]
      | _ => simp [scalar, Disc.deg]
    have h0 : (intervals Λ).discBoundary act g α = 0 := by
      cases g with
      | mult L h => simp [IntervalFunctor.discBoundary, relationSum_eq_zero]
      | _ => rfl
    refine (key x).trans ?_
    rw [h0]
    exact (add_zero _).symm
  act_perm _ _ _ _ _ := rfl
  act_comparison g γ α {p x} y hx := by
    have key : ∀ a b : Triple, tripleMul a (scalar g • b) =
        (p * g.deg 0).negOnePow • (scalar g • tripleMul a b) := fun a b => by
      cases g with
      | mult L h =>
        by_cases h3 : L.length = 3 <;> simp [scalar, Disc.deg, h3]
      | _ => simp [scalar, Disc.deg]
    exact key x y
  act_act g h α x := by
    have key : ∀ y : Triple, scalar h • scalar g • y =
        (g.deg 0 * h.deg 0).negOnePow • (scalar g • scalar h • y) := fun y => by
      cases g <;> cases h <;> simp [scalar, Disc.deg] <;> split_ifs <;> simp_all
    exact key x
  mult_unit_right a b α x := (show ∀ y : Triple, (1 : ℚ) • (1 : ℚ) • y = y from
    fun y => by simp) x
  mult_unit_left a b α x := (show ∀ y : Triple, (1 : ℚ) • (1 : ℚ) • y = y from
    fun y => by simp) x
  mult_unit_higher L h4 i hi e α x := by
    have key : ∀ y : Triple, scalar (.mult L (by omega)) • (1 : ℚ) • y = 0 := fun y => by
      simp [scalar, show L.length ≠ 3 by omega]
    exact key x
  pairing_symm a b α x := rfl
  zigzag a b α x := (show ∀ y : Triple, (1 : ℚ) • (1 : ℚ) • y = y from fun y => by simp) x
  cyclic a c M h h' α x := by
    have key : ∀ y : Triple, (1 : ℚ) • scalar (.mult (a :: c :: M) h) • y =
        ((M.length : ℤ) + 1).negOnePow • ((1 : ℚ) • scalar (.mult ((c :: M) ++ [a]) h') • y) :=
      fun y => by
        rcases M with _ | ⟨e, _ | ⟨f, M⟩⟩ <;>
          simp [scalar, Int.negOnePow_even 2 even_two] at *
    exact key x

end

end ChainFactorization.Thickening
