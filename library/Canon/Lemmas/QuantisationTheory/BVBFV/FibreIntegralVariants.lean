/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic

/-!
# A shear mixing form degrees, and a single even line

On the residual fields `t`, `dt` of the mixed interval the shear `t ↦ t + c dt`, with the inverse
transpose on the dual forms, keeps the pairing, commutes with the differentials and moves no class,
as there is none; for `c ≠ 0` it does not keep the form degree.

One conjugate pair of coordinates of degrees `0` and `-1` splits into one even line and its
conjugate, and in no other way with a nondegenerate form of degree zero: the number of even lines
is then odd.

## Main results

* `QuantisationTheory.FibreIntegralVariants.shear_pairing` and its companions: the laws of the shear.
* `QuantisationTheory.FibreIntegralVariants.exists_lineFrame`: the splitting by one even line.
* `QuantisationTheory.FibreIntegralVariants.not_even_card_of_lineFrame`: it is the only one.
* `QuantisationTheory.FibreIntegralVariants.exists_comap_eq`: functions pulled back along an
  injection of vectors.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.FibreIntegralVariants

open BVBFV FieldTheoryResults.BVBFV BVBFV.IntervalModel BVBFV.IntervalPropagator

/-! ### The shear on the acyclic interval -/

/-- The matrices of `t ↦ t + c dt` and of its inverse transpose on the dual forms. -/
def shear (c : ℝ) : Bool → IntervalWitness.residual.Res → IntervalWitness.residual.Res → ℝ :=
  fun b (t r : Fin 2) => bif b then !![1, c; 0, 1] t r else !![1, 0; -c, 1] t r

/-- The shear keeps the pairing. -/
theorem shear_pairing (c : ℝ) (t t' : Fin 2) :
    ∑ r : IntervalWitness.residual.Res, shear c true t r * shear c false t' r =
      if t = t' then 1 else 0 := by
  refine (Fin.sum_univ_two (fun r : Fin 2 => shear c true t r * shear c false t' r)).trans ?_
  fin_cases t <;> fin_cases t' <;> simp [shear]

/-- The shear commutes with the differential of the forms. -/
theorem shear_differential (c : ℝ) (t s : Fin 2) :
    ∑ r : IntervalWitness.residual.Res,
        shear c true t r * IntervalWitness.residual.differential r s =
      ∑ u : IntervalWitness.residual.Res,
        IntervalWitness.residual.differential t u * shear c true u s := by
  refine (Fin.sum_univ_two (fun r : Fin 2 =>
    shear c true t r * IntervalWitness.residualDifferential r s)).trans
      (Eq.trans ?_ (Fin.sum_univ_two (fun u : Fin 2 =>
        IntervalWitness.residualDifferential t u * shear c true u s)).symm)
  fin_cases t <;> fin_cases s <;>
    simp [shear, IntervalWitness.residualDifferential_zero.1,
      IntervalWitness.residualDifferential_zero.2, IntervalWitness.residualDifferential_one]

/-- The shear commutes with the differential of the dual forms. -/
theorem shear_differential_dual (c : ℝ) (u s : Fin 2) :
    ∑ r : IntervalWitness.residual.Res,
        shear c false u r * IntervalWitness.residual.differential s r =
      ∑ t : IntervalWitness.residual.Res,
        IntervalWitness.residual.differential t u * shear c false t s := by
  refine (Fin.sum_univ_two (fun r : Fin 2 =>
    shear c false u r * IntervalWitness.residualDifferential s r)).trans
      (Eq.trans ?_ (Fin.sum_univ_two (fun t : Fin 2 =>
        IntervalWitness.residualDifferential t u * shear c false t s)).symm)
  fin_cases u <;> fin_cases s <;>
    simp [shear, IntervalWitness.residualDifferential_zero.1,
      IntervalWitness.residualDifferential_zero.2, IntervalWitness.residualDifferential_one]

/-- The mixed interval has no class relative to either end, so all closed forms have the same. -/
theorem classA_eq_interval (q : ℕ) (β β' : (interval leftEnd).closedA q) :
    (interval leftEnd).classA q β = (interval leftEnd).classA q β' :=
  have := (subsingleton_left q).1
  Subsingleton.elim _ _

/-- The same for the dual forms. -/
theorem classB_eq_interval (q : ℕ) (β β' : (interval leftEnd).closedB q) :
    (interval leftEnd).classB q β = (interval leftEnd).classB q β' :=
  have := (subsingleton_left q).2
  Subsingleton.elim _ _

/-- For `c ≠ 0` the shear sends the function `t` partly to the one-form `dt`. -/
theorem exists_shear_mixes_degree {c : ℝ} (hc : c ≠ 0) :
    ∃ t r : IntervalWitness.residual.Res,
      IntervalWitness.residual.deg r ≠ IntervalWitness.residual.deg t ∧ shear c true t r ≠ 0 :=
  ⟨(0 : Fin 2), (1 : Fin 2), Nat.one_ne_zero, by simpa [shear] using hc⟩

/-! ### One even line -/

/-- One line of degree zero and its conjugate split the two coordinates of a single field of form
degree one in dimension one; no coordinate is left for the smaller space. -/
theorem exists_lineFrame :
    ∃ (e f : Fin 1 → Bool × Unit × Unit → ℝ)
      (σ : (Bool × Unit × Empty) ⊕ Fin 1 ⊕ Fin 1 ≃ Bool × Unit × Unit),
      e 0 = Pi.single (true, (), ()) 1 ∧
      (∀ r y, (coordinateDegree (fun _ : Unit => 1) y ≠ 0 → e r y = 0) ∧
        (coordinateDegree (fun _ : Unit => 1) y ≠ -1 - 0 → f r y = 0)) ∧
      (∀ r s, coordinatePairing 0 (fun _ : Unit => 1) (e r) (e s) = 0 ∧
        coordinatePairing 0 (fun _ : Unit => 1) (e r) (f s) = if r = s then 1 else 0) ∧
      Submodule.span ℝ (Set.range e ∪ Set.range f) = ⊤ ∧
      ∀ x, Even (coordinateDegree (fun _ : Unit => 1) (σ x)) ↔
        Even (Sum.elim (fun y => y.2.2.elim) (Sum.elim (fun _ => (0 : ℤ)) fun _ => -1 - 0) x) := by
  let σ : (Bool × Unit × Empty) ⊕ Fin 1 ⊕ Fin 1 ≃ Bool × Unit × Unit :=
    { toFun := Sum.elim (fun y => y.2.2.elim)
        (Sum.elim (fun _ => (true, (), ())) fun _ => (false, (), ()))
      invFun := fun y => bif y.1 then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr 0)
      left_inv := by
        rintro (y | r | r)
        · exact y.2.2.elim
        · simp [Subsingleton.elim r 0]
        · simp [Subsingleton.elim r 0]
      right_inv := by rintro ⟨_ | _, ⟨⟩, ⟨⟩⟩ <;> rfl }
  refine ⟨fun _ => Pi.single (true, (), ()) 1, fun _ => Pi.single (false, (), ()) (-1), σ, rfl,
    ?_, ?_, ?_, ?_⟩
  · rintro r ⟨_ | _, ⟨⟩, ⟨⟩⟩ <;> simp [coordinateDegree]
  · intro r s
    simp [coordinatePairing, koszulSign, Subsingleton.elim r s]
  · rw [eq_top_iff]
    intro v _
    have hv : v = v (true, (), ()) • Pi.single (true, (), ()) (1 : ℝ) +
        (-v (false, (), ())) • Pi.single (false, (), ()) (-1 : ℝ) := by
      funext y
      rcases y with ⟨_ | _, ⟨⟩, ⟨⟩⟩ <;> simp
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩)))
  · rintro (y | r | r)
    · exact y.2.2.elim
    · simp [σ, coordinateDegree]
    · simp [σ, coordinateDegree]

/-- However one pair of coordinates of degrees `0` and `-1` is split by lines with conjugates and
a nondegenerate form of degree zero on them, the number of even lines is odd. -/
theorem not_even_card_of_lineFrame {ρ' : Type} [IsEmpty ρ'] {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × Unit × Unit → ℝ}
    (σ : (Bool × Unit × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × Unit × Unit)
    (hhom : ∀ r y, coordinateDegree (fun _ : Unit => 1) y ≠ de r → e r y = 0)
    (hdual : ∀ r, coordinatePairing 0 (fun _ : Unit => 1) (e r) (f r) = 1)
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hdet : q.det ≠ 0) :
    ¬ Even (Fintype.card {r // Even (de r)}) := by
  obtain rfl : m = 1 := by
    have := Nat.card_congr σ
    rw [Nat.card_sum, Nat.card_sum] at this
    simp at this
    omega
  have h0 : de 0 = 0 := by
    by_contra h
    refine hdet ((Matrix.det_fin_one q).trans (hq 0 0 ?_))
    omega
  have hall : ∀ r, Even (de r) := fun r => by
    rw [Subsingleton.elim r 0, h0]
    exact Even.zero
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), Fintype.card_fin]
  exact Nat.not_even_one

/-- Every function of the lists of the source is pulled back from some function along a map that
sends each vector to one vector, injectively. -/
theorem exists_comap_eq {W' W : GradedSpace} {R : Type} [CommRing R] [Algebra ℝ R]
    (L : GradedMap W' W 0) (φ : W'.Point → W.Point) (hL : ∀ x, L.apply x = [φ x])
    (hφ : Function.Injective φ) (f : List W'.Point → R) :
    ∃ F : List W.Point → R, comap L F = f := by
  have hc : ∀ l, L.choices l = [l.map φ] := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp [GradedMap.choices, hL, ih]
  refine ⟨Function.extend (List.map φ) f 0, funext fun l => ?_⟩
  simp only [comap, hc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact (List.map_injective_iff.2 hφ).extend_apply f 0 l

/-- The Gaussian average of the constant one over one line is one. -/
theorem isSeriesExpectation_one_line (q : Matrix (Fin 1) (Fin 1) ℝ) (W : GradedSpace.{0}) :
    IsSeriesExpectation (fun _ => 0) q W one one := by
  have hstep : seriesContraction (fun _ => (0 : ℤ)) q W one = 0 := by
    funext l
    simp [seriesContraction, one]
  have hzero : ∀ i : ℕ, (seriesContraction (fun _ => (0 : ℤ)) q W)^[i] 0 = 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      funext l
      simp [seriesContraction]
  have hone : ∀ j : ℕ, j ≠ 0 → (seriesContraction (fun _ => (0 : ℤ)) q W)^[j] one = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply, hstep, hzero]
  refine fun l K => ⟨(Set.finite_singleton 0).subset fun j hj => ?_, ?_⟩
  · by_contra h
    exact hj (by simp [hone j h])
  · rw [finsum_eq_single _ 0 fun j hj => by simp [hone j hj]]
    simp [one, hbarMonomial]

end QuantisationTheory.FibreIntegralVariants

end
