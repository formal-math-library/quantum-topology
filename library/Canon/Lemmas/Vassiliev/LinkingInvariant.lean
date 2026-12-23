/-
The linking number of two components of a link is a Vassiliev invariant of order at most one.
-/
import Canon.Knot.FiniteType
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Vassiliev.LinkingOrder

/-!
# The linking number as a Vassiliev invariant

* `Knot.MarkedSingularLink.IsUnfolding.sum_linkingIntegral_eq_zero`: the alternating sum of the
  Gauss linking integral of two different components over the corners of an unfolding of a singular
  link of `ℝ³` with at least two double points vanishes.
* `Knot.MarkedSingularLink.IsUnfolding.linkingIntegral_sub_of_mixed`: at the two corners of an
  unfolding of a singular link with one double point, where two different components meet, the Gauss
  linking integrals of these components differ by `4π` times the sign of the triple product of the
  two velocities and the velocity of separation;
  `Knot.MarkedSingularLink.IsUnfolding.linkingIntegral_eq_of_not_mixed`: they are equal if the
  double point does not join the two components.
* `Knot.Link.isVassilievOfOrderLE_one_linkingIntegral`,
  `Knot.Link.isVassilievOfOrderLE_one_linkingNumber`: the Gauss linking integral and the linking
  number of two components are Vassiliev invariants of order at most `1` of links in `ℝ³`.
* `Knot.Link.isVassilievOfOrderLE_eval_linkingIntegral`: the value of a real polynomial of degree
  at most `d` at the Gauss linking integral of two components is a Vassiliev invariant of order
  at most `d`.
* `Knot.MarkedSingularLink.IsUnfolding.linkingNumber_sub_of_mixed`: the linking number of the
  positive resolution of a double point between two components exceeds that of the negative one by
  `1`; `Knot.MarkedSingularLink.IsUnfolding.linkingNumber_eq_of_not_mixed`: the two resolutions of a
  double point that does not join two components give these the same linking number.
-/

open Function Finset
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n k : ℕ}

namespace MarkedSingularLink.IsUnfolding

/-- The alternating sum of the Gauss linking integral of two different components over the
corners `(± 1, …, ± 1)` of an unfolding of a singular link of `ℝ³` with at least two double points
vanishes. -/
theorem sum_linkingIntegral_eq_zero
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : K.IsUnfolding F)
    {i i' : Fin n} (hi : i ≠ i') (hk : 1 < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
      linkingIntegral (F (fun j => if ε j then 1 else -1) i)
        (F (fun j => if ε j then 1 else -1) i') = 0 := by
  refine Vassiliev.sum_linkingIntegral_corner_eq_zero (br := K.branch)
    (fun i => contMDiff_pi_prod_iff_contDiff.1 (hF.contMDiff_uncurry i)) hF.eq_iff
    (fun u j hu => ?_) hi hk
  have h := hF.linearIndependent u j hu
  simp only [velocity_eq_deriv] at h
  exact h

variable {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1}
  {F : (Fin 1 → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- In an unfolding of a singular link of `ℝ³` with one double point, where the different
components `i` and `i'` meet, the Gauss linking integral of these components at the corner `1`
exceeds that at the corner `-1` by `4π` times the sign of the triple product of the velocities of
the two branches through the double point and the velocity at which the first branch moves away
from the second one. -/
theorem linkingIntegral_sub_of_mixed (hF : K.IsUnfolding F) {i i' : Fin n} (hi : i ≠ i')
    (c : Bool) (hc : (K.branch 0 c).1 = i) (hc' : (K.branch 0 !c).1 = i') :
    linkingIntegral (F (fun _ => 1) i) (F (fun _ => 1) i') -
        linkingIntegral (F (fun _ => -1) i) (F (fun _ => -1) i') =
      4 * Real.pi * Real.sign (tripleProduct
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F 0 (K.branch 0 true).1) (K.branch 0 true).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F 0 (K.branch 0 false).1) (K.branch 0 false).2)
        (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update 0 0 s) (K.branch 0 true).1 (K.branch 0 true).2) 0 -
          velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun s => F (update 0 0 s) (K.branch 0 false).1 (K.branch 0 false).2) 0)) := by
  have h := hF.linearIndependent 0 0 rfl
  simp only [velocity_eq_deriv] at h ⊢
  exact Vassiliev.linkingIntegral_corner_sub_of_mixed (br := K.branch)
    (fun i => contMDiff_pi_prod_iff_contDiff.1 (hF.contMDiff_uncurry i)) hF.eq_iff hi c hc hc'
    (Vassiliev.tripleProduct_ne_zero_of_linearIndependent h)

/-- In an unfolding of a singular link of `ℝ³` with one double point that does not join the
different components `i` and `i'`, the Gauss linking integrals of these components at the two
corners are equal. -/
theorem linkingIntegral_eq_of_not_mixed (hF : K.IsUnfolding F) {i i' : Fin n} (hi : i ≠ i')
    (hj : ∀ c : Bool, ¬ ((K.branch 0 c).1 = i ∧ (K.branch 0 !c).1 = i')) :
    linkingIntegral (F (fun _ => 1) i) (F (fun _ => 1) i') =
      linkingIntegral (F (fun _ => -1) i) (F (fun _ => -1) i') :=
  Vassiliev.linkingIntegral_corner_eq_of_not_mixed (br := K.branch)
    (fun i => contMDiff_pi_prod_iff_contDiff.1 (hF.contMDiff_uncurry i)) hF.eq_iff hi hj

/-- **The linking number across a double point.**  Let a family of links be given by the corners
of an unfolding of a singular link of `ℝ³` with one double point, where the different components
`i` and `i'` meet, and suppose that the velocities of the two branches and the velocity at which
the first branch moves away from the second one form a positively oriented basis.  Then the
linking number of the two components in the link at the corner `1`, where the crossing is
positive, exceeds that in the link at the corner `-1`, where it is negative, by `1`. -/
theorem linkingNumber_sub_of_mixed (hF : K.IsUnfolding F)
    (hpos : 0 < tripleProduct
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F 0 (K.branch 0 true).1) (K.branch 0 true).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F 0 (K.branch 0 false).1) (K.branch 0 false).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (update 0 0 s) (K.branch 0 true).1 (K.branch 0 true).2) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (update 0 0 s) (K.branch 0 false).1 (K.branch 0 false).2) 0))
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : ∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) {i i' : Fin n}
    (hi : i ≠ i') (c : Bool) (hc : (K.branch 0 c).1 = i) (hc' : (K.branch 0 !c).1 = i') :
    (T fun _ => true).linkingNumber i i' - (T fun _ => false).linkingNumber i i' = 1 := by
  have e1 : ∀ l, (T (fun _ => true) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => 1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have e2 : ∀ l, (T (fun _ => false) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => -1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have h := hF.linkingIntegral_sub_of_mixed hi c hc hc'
  rw [Real.sign_of_pos hpos, mul_one, ← e1, ← e1, ← e2, ← e2] at h
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h2 : (((T fun _ => true).linkingNumber i i' - (T fun _ => false).linkingNumber i i' : ℤ)
      : ℝ) = 1 := by
    rw [Int.cast_sub, Link.linkingNumber_cast _ hi, Link.linkingNumber_cast _ hi, ← sub_div, h,
      div_self hpi]
  exact_mod_cast h2

/-- Let a family of links be given by the corners of an unfolding of a singular link of `ℝ³` with
one double point.  If the double point does not join the components `i` and `i'`, these have the
same linking number in the two links. -/
theorem linkingNumber_eq_of_not_mixed (hF : K.IsUnfolding F)
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : ∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t) {i i' : Fin n}
    (hj : ∀ c : Bool, ¬ ((K.branch 0 c).1 = i ∧ (K.branch 0 !c).1 = i')) :
    (T fun _ => true).linkingNumber i i' = (T fun _ => false).linkingNumber i i' := by
  by_cases hi : i = i'
  · subst hi
    simp
  have e1 : ∀ l, (T (fun _ => true) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => 1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have e2 : ∀ l, (T (fun _ => false) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => -1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have h := hF.linkingIntegral_eq_of_not_mixed hi hj
  rw [← e1, ← e1, ← e2, ← e2] at h
  rw [Link.linkingNumber_of_ne _ hi, Link.linkingNumber_of_ne _ hi, h]

end MarkedSingularLink.IsUnfolding

namespace Link

/-- **The linking number is a Vassiliev invariant of order at most one**, in the form of the
Gauss linking integral of two different components of a link in `ℝ³`. -/
theorem isVassilievOfOrderLE_one_linkingIntegral {i i' : Fin n} (hi : i ≠ i') :
    IsVassilievOfOrderLE 1
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        linkingIntegral (L i) (L i') := by
  refine ⟨fun L L' h => h.linkingIntegral_eq hi, ?_⟩
  rintro k K T hk ⟨F, hF, hT⟩
  have e : ∀ ε l, (T ε l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun j => if ε j then 1 else -1) l :=
    fun ε l => funext fun t => hT ε l t
  simp only [e]
  exact hF.sum_linkingIntegral_eq_zero hi hk

/-- **Polynomials in the linking number are Vassiliev invariants.**  For two different components
of links in `ℝ³` and a real polynomial `p` of degree at most `d`, the value of `p` at the Gauss
linking integral of the two components is a Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_eval_linkingIntegral {i i' : Fin n} (hi : i ≠ i') {d : ℕ}
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    IsVassilievOfOrderLE d
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        p.eval (linkingIntegral (L i) (L i')) := by
  refine ⟨fun L L' h => congrArg (fun x => p.eval x) (h.linkingIntegral_eq hi), ?_⟩
  rintro k K T hk ⟨F, hF, hT⟩
  have e : ∀ ε l, (T ε l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun j => if ε j then 1 else -1) l :=
    fun ε l => funext fun t => hT ε l t
  simp only [e]
  refine Vassiliev.sum_eval_linkingIntegral_corner_eq_zero (br := K.branch)
    (fun i => contMDiff_pi_prod_iff_contDiff.1 (hF.contMDiff_uncurry i)) hF.eq_iff
    (fun u j hu => ?_) hi p (lt_of_le_of_lt hp hk)
  have h := hF.linearIndependent u j hu
  simp only [velocity_eq_deriv] at h
  exact h

/-- **The linking number is a Vassiliev invariant of order at most one**: for links with `n`
components in `ℝ³` and any two components. -/
theorem isVassilievOfOrderLE_one_linkingNumber (i i' : Fin n) :
    IsVassilievOfOrderLE 1
      fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
        L.linkingNumber i i' := by
  refine ⟨fun L L' h => h.linkingNumber_eq i i', fun k K T hk hT => ?_⟩
  by_cases hi : i = i'
  · subst hi
    simp
  · have h := (isVassilievOfOrderLE_one_linkingIntegral hi).2 k K T hk hT
    have h2 : ((∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
        (T ε).linkingNumber i i' : ℤ) : ℝ) =
        (∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
          linkingIntegral (T ε i) (T ε i')) / (4 * Real.pi) := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [smul_eq_mul, Int.cast_mul, (T ε).linkingNumber_cast hi, zsmul_eq_mul, mul_div_assoc]
    rw [h, zero_div] at h2
    exact_mod_cast h2

end Link

end Knot
