import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Colouring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Module

/-!
# The solutions of the surgered matrix are the colourings

Along a component of degree zero the colour changes by powers of the variable only, with total
exponent the number of passages under the component of degree one, and in a planar diagram the
relations of all the visits are dependent with unit coefficients. So when no component passes
algebraically under another, the relations omitted from the surgered matrix follow from the rows.

## Main definitions

* `Canon.LinkDiagram.knotLevel`

## Main results

* `Canon.LinkDiagram.upperProduct_visitColouring`
* `Canon.LinkDiagram.isWirtingerLabelling_of_sum_smul_eq_zero`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Function Finset

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {K : D.Component} {Q : Type} [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q]

variable (D K) in
/-- The degree gathered in the first `j` visits after `v` from the arcs of `K` passed under. -/
def knotLevel (v : Fin D.numCrossings × Bool) (j : ℕ) : ℤ :=
  ∑ i ∈ range j, D.levelStep K (D.nextVisit^[i + 1] v)

theorem knotLevel_succ (v : Fin D.numCrossings × Bool) (j : ℕ) :
    D.knotLevel K v (j + 1) = D.knotLevel K v j + D.levelStep K (D.nextVisit^[j + 1] v) :=
  sum_range_succ _ _

/-- The product of upper colours along a component. -/
theorem upperProduct_visitColouring (X : Fin D.numCrossings × Bool → Q)
    (v : Fin D.numCrossings × Bool) (j : ℕ) :
    D.upperProduct (D.visitColouring K X) v j =
      degreeColour (∑ i ∈ range j, (T (D.knotLevel K v j - D.knotLevel K v (i + 1)) *
        D.upperCoeff K (D.nextVisit^[i + 1] v) : ℤ[T;T⁻¹]) •
          X (D.upperStart (D.nextVisit^[i + 1] v).1)) (D.knotLevel K v j) := by
  induction j with
  | zero => rw [upperProduct_zero, sum_range_zero, knotLevel, sum_range_zero, degreeColour_zero]
  | succ j ih =>
    rw [upperProduct_succ, ih, zpow_longitudeExponent_visitColouring, degreeColour_mul,
      degreeColour_inj,
      sum_range_succ _ j, knotLevel_succ, sub_self, LaurentPolynomial.T_zero, one_mul, smul_sum,
      add_comm]
    refine ⟨congrArg (· + _) (sum_congr rfl fun i _ => ?_), add_comm _ _⟩
    rw [smul_smul, ← mul_assoc, ← LaurentPolynomial.T_add]
    congr 3
    ring

/-- A component that does not pass algebraically under `K` comes back at level zero. -/
theorem knotLevel_minimalPeriod (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    {v : Fin D.numCrossings × Bool} (hv : D.componentAt v ≠ K) :
    D.knotLevel K v (minimalPeriod D.nextVisit v) = 0 := by
  let m : D.Component → Multiplicative ℤ := fun d =>
    Multiplicative.ofAdd (if d = K then 1 else 0)
  let g : Fin D.numCrossings × Fin 4 → Multiplicative ℤ := fun x =>
    (D.visitColouring K (fun _ => (0 : ℤ[T;T⁻¹])) x).right
  have hg : ∀ x, g x = m (D.componentOf x) := fun x => by
    show Multiplicative.ofAdd (D.knotDegree K (D.edgeStart x)) = _
    rw [knotDegree, componentAt_edgeStart]
  have h := D.map_upperProduct (SemidirectProduct.rightHom (φ := BraidWord.unitAction
    variablePower ℤ[T;T⁻¹])) (D.visitColouring K fun _ => (0 : ℤ[T;T⁻¹])) v
    (minimalPeriod D.nextVisit v)
  rw [upperProduct_visitColouring] at h
  change Multiplicative.ofAdd (D.knotLevel K v _) = D.upperProduct g v _ at h
  rw [upperProduct_minimalPeriod_eq_prod hg, prod_eq_single K
    (fun d _ hd => by simp [m, hd]) (fun h => absurd (mem_univ _) h), hlk _ _ hv, zpow_zero] at h
  exact congrArg Multiplicative.toAdd h

/-- The framed longitude of a component other than `K`, in the module. -/
theorem framedLongitude_visitColouring (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (X : Fin D.numCrossings × Bool → Q) (f : D.Component → ℤ)
    {v : Fin D.numCrossings × Bool} (hv : D.componentAt v ≠ K) :
    D.framedLongitude (D.visitColouring K X) f v =
      degreeColour ((f (D.componentAt v) - D.selfWrithe (D.componentAt v)) • X v +
        ∑ i ∈ range (minimalPeriod D.nextVisit v),
          (T (-D.knotLevel K v (i + 1)) * D.upperCoeff K (D.nextVisit^[i + 1] v) : ℤ[T;T⁻¹]) •
            X (D.upperStart (D.nextVisit^[i + 1] v).1)) 0 := by
  have hdeg : D.knotDegree K v = 0 := if_neg hv
  rw [framedLongitude, upperProduct_visitColouring, visitColouring, edgeStart_outSlot, hdeg,
    degreeColour_zpow_zero, degreeColour_mul, LaurentPolynomial.T_zero, one_smul,
    knotLevel_minimalPeriod hlk hv, add_zero]
  simp only [zero_sub]

/-- Along a component other than `K` the colour is that at the start moved by the level. -/
theorem apply_iterate_nextVisit_eq {X : Fin D.numCrossings × Bool → Q}
    {v : Fin D.numCrossings × Bool} (hv : D.componentAt v ≠ K)
    (h : ∀ j, j + 1 < minimalPeriod D.nextVisit v →
      D.relationDefect (D.visitColouring K X) (D.nextVisit^[j + 1] v) = 0)
    (j : ℕ) (hj : j < minimalPeriod D.nextVisit v) :
    X (D.nextVisit^[j] v) = (T (D.knotLevel K v j) : ℤ[T;T⁻¹]) • X v := by
  induction j with
  | zero => rw [knotLevel, sum_range_zero, LaurentPolynomial.T_zero, one_smul]; rfl
  | succ j ih =>
    have e := h j hj
    have hdeg : D.knotDegree K (D.nextVisit^[j + 1] v) = 0 :=
      if_neg (by rwa [componentAt_iterate_nextVisit])
    rw [relationDefect_visitColouring, hdeg, LaurentPolynomial.T_zero, sub_self, mul_zero,
      zero_smul, sub_zero, sub_eq_zero] at e
    rw [e, knotLevel_succ, iterate_succ_apply', Equiv.symm_apply_apply, ih (Nat.lt_of_succ_lt hj),
      smul_smul, ← LaurentPolynomial.T_add, add_comm]

/-- The relations of all the visits of a planar diagram are dependent with unit coefficients, so
that any one of them follows from the others. -/
theorem relationDefect_eq_zero_of_others (hD : D.IsPlanar) (X : Fin D.numCrossings × Bool → Q)
    (w₀ : Fin D.numCrossings × Bool)
    (h : ∀ w ≠ w₀, D.relationDefect (D.visitColouring K X) w = 0) :
    D.relationDefect (D.visitColouring K X) w₀ = 0 := by
  obtain ⟨φ, hφ, hφstep⟩ := exists_potential hD (z := D.knotDegree K) fun v => by
    rw [knotDegree, knotDegree, componentAt_nextVisit]
  let ψ : Fin D.numCrossings × Fin 4 → ℤ := fun x => ⌊φ x⌋
  have hface : ∀ x, ψ (D.turn (D.edge x)) = ψ x := fun x => congrArg Int.floor (hφ x)
  have hstep : ∀ x, ψ (D.turn x) = ψ x +
      if D.isOutgoing x then D.knotDegree K (D.visitOfSlot x)
      else -D.knotDegree K (D.visitOfSlot x) := fun x => by
    simp only [ψ, hφstep x]
    cases D.isOutgoing x
    · simp only [Bool.false_eq_true, if_false, ← Int.cast_neg, Int.floor_add_intCast]
    · simp only [if_true, Int.floor_add_intCast]
  let Wout : Fin D.numCrossings × Bool → ℤ := fun w => -ψ (D.turn (w.1, D.outSlot w.1 w.2))
  let Win : Fin D.numCrossings × Bool → ℤ := fun w => -ψ (w.1, D.inSlot w.1 w.2)
  have hW : ∀ w, Win (D.nextVisit w) = Wout w := fun w => by
    have e : ((D.nextVisit w).1, D.inSlot (D.nextVisit w).1 (D.nextVisit w).2) =
        D.edge (w.1, D.outSlot w.1 w.2) := (D.edge_outSlot w.1 w.2).symm
    simp only [Win, Wout]
    rw [e, ← hface, D.edge_edge]
  let ω : Fin D.numCrossings × Bool → ℤ := fun w =>
    if w.2 then -ψ (w.1, if D.isPositive w.1 then 3 else 0) else Wout w
  have hcross : ∀ c,
      (T (ω (c, true)) : ℤ[T;T⁻¹]) • D.relationDefect (D.visitColouring K X) (c, true) +
        (T (ω (c, false)) : ℤ[T;T⁻¹]) • D.relationDefect (D.visitColouring K X) (c, false) =
      ((T (Wout (c, true)) : ℤ[T;T⁻¹]) • X (c, true) -
          (T (Win (c, true)) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm (c, true))) +
        ((T (Wout (c, false)) : ℤ[T;T⁻¹]) • X (c, false) -
          (T (Win (c, false)) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm (c, false))) := by
    intro c
    have h0 := hstep (c, 0)
    have h2 := hstep (c, 2)
    have h1 := hstep (c, 1)
    have h3 := hstep (c, 3)
    cases hp : D.isPositive c <;>
      simp [isOutgoing, visitOfSlot, UnorientedDiagram.turn, hp] at h0 h1 h2 h3
    · have hu : D.upperStart c = D.nextVisit.symm (c, true) := by
        rw [upperStart, show (1 : Fin 4) = D.inSlot c true by simp [inSlot, hp]]
        exact D.edgeStart_inSlot (c, true)
      simp only [relationDefect_visitColouring, ω, Wout, Win, upperCoeff, levelStep,
        longitudeExponent, sign, outSlot, inSlot, UnorientedDiagram.turn, hp, hu, if_true,
        if_false, Bool.false_eq_true, zero_mul, neg_one_mul, LaurentPolynomial.T_zero, one_smul,
        zero_smul, sub_zero, Fin.reduceAdd]
      simp only [h2, h1, h0]
      match_scalars <;> simp only [mul_one, mul_neg, neg_mul, mul_sub, neg_sub,
        ← LaurentPolynomial.T_add]
      all_goals ring_nf
    · have hu : D.upperStart c = (c, true) := by
        rw [upperStart, show (1 : Fin 4) = D.outSlot c true by simp [outSlot, hp]]
        exact D.edgeStart_outSlot (c, true)
      simp only [relationDefect_visitColouring, ω, Wout, Win, upperCoeff, levelStep,
        longitudeExponent, sign, outSlot, inSlot, UnorientedDiagram.turn, hp, hu, if_true,
        if_false, Bool.false_eq_true, zero_mul, one_mul, LaurentPolynomial.T_zero, one_smul,
        zero_smul, sub_zero, Fin.reduceAdd]
      simp only [h2, h1, h0]
      match_scalars <;> simp only [mul_one, mul_neg, mul_sub, neg_sub,
        ← LaurentPolynomial.T_add]
      all_goals ring_nf
  have htot : ∑ w, (T (ω w) : ℤ[T;T⁻¹]) • D.relationDefect (D.visitColouring K X) w = 0 := by
    have e : ∑ w, (T (Win w) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm w) =
        ∑ w, (T (Wout w) : ℤ[T;T⁻¹]) • X w := by
      refine (Equiv.sum_comp D.nextVisit
        fun w => (T (Win w) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm w)).symm.trans ?_
      simp only [hW, Equiv.symm_apply_apply]
    rw [← sub_self (∑ w, (T (Wout w) : ℤ[T;T⁻¹]) • X w)]
    conv_rhs => arg 2; rw [← e]
    rw [← sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hcross]
  rw [sum_eq_single w₀ (fun w _ hw => by rw [h w hw, smul_zero])
    fun hw => absurd (mem_univ _) hw] at htot
  exact (LaurentPolynomial.isUnit_T (ω w₀)).smul_eq_zero.1 htot

/-- A solution of the surgered matrix is a colouring in which the framed longitudes are trivial. -/
theorem isWirtingerLabelling_of_sum_smul_eq_zero (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0) {f : D.Component → ℤ}
    {b : D.Component → Fin D.numCrossings × Bool}
    (hb : ∀ v, D.componentAt (b (D.componentAt v)) = D.componentAt v)
    {X : Fin D.numCrossings × Bool → Q}
    (hX : ∀ w, ∑ j, D.surgeredMatrix K f b {K} w j • X j = 0) :
    D.IsWirtingerLabelling (D.visitColouring K X) ∧
      ∀ v, D.componentAt v ≠ K → D.framedLongitude (D.visitColouring K X) f v = 1 := by
  have hord : ∀ w, b (D.componentAt w) ≠ w →
      D.relationDefect (D.visitColouring K X) w = 0 := fun w hw => by
    rw [← sum_relationRow_smul, ← D.surgeredMatrix_apply_of_ne K f b {K} hw]
    exact hX w
  have hlong : ∀ w, b (D.componentAt w) = w → D.componentAt w ≠ K →
      D.framedLongitude (D.visitColouring K X) f w = 1 := fun w hw hK => by
    have e := hX w
    rw [D.surgeredMatrix_apply_of_notMem K f b {K} hw (by simpa using hK),
      sum_longitudeRow_smul, framedLongitude_visitColouring hlk X f hK, degreeColour_left] at e
    rw [framedLongitude_visitColouring hlk X f hK, e, degreeColour_zero]
  have hoff : ∀ w, D.componentAt w ≠ K → D.relationDefect (D.visitColouring K X) w = 0 := by
    intro w hK
    by_cases hw : b (D.componentAt w) = w
    swap
    · exact hord w hw
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (D.minimalPeriod_nextVisit_pos w).ne'
    have hchain := apply_iterate_nextVisit_eq hK (X := X) fun j hj => hord _ fun e => by
      rw [componentAt_iterate_nextVisit, hw] at e
      exact D.iterate_nextVisit_ne j.succ_ne_zero hj e.symm
    have hlast : D.nextVisit^[m + 1] w = w := by rw [← hm]; exact iterate_minimalPeriod
    have hprev : D.nextVisit.symm w = D.nextVisit^[m] w := by
      rw [Equiv.symm_apply_eq]
      exact hlast.symm.trans (iterate_succ_apply' _ _ _)
    have hlev := knotLevel_minimalPeriod hlk hK (v := w)
    rw [hm, knotLevel_succ, hlast] at hlev
    rw [relationDefect_visitColouring, show D.knotDegree K w = 0 from if_neg hK,
      LaurentPolynomial.T_zero, sub_self, mul_zero, zero_smul, sub_zero, hprev,
      hchain m (by omega), smul_smul, ← LaurentPolynomial.T_add, add_comm, hlev,
      LaurentPolynomial.T_zero, one_smul, sub_self]
  have hall : ∀ w, D.relationDefect (D.visitColouring K X) w = 0 := by
    intro w
    by_cases hw : b (D.componentAt w) = w
    swap
    · exact hord w hw
    by_cases hK : D.componentAt w = K
    swap
    · exact hoff w hK
    refine relationDefect_eq_zero_of_others hD X w fun u hu => ?_
    by_cases hu' : D.componentAt u = K
    · exact hord u fun e => hu (by rw [← e, hu', ← hK, hw])
    · exact hoff u hu'
  have hlab := (D.isWirtingerLabelling_visitColouring_iff K X).2 hall
  refine ⟨hlab, fun v hv => ?_⟩
  have hbv := hb v
  rw [framedLongitude_eq_one_iff hlab f hbv.symm]
  exact hlong _ (by rw [hbv]) (by rwa [hbv])

end LinkDiagram

end Canon
