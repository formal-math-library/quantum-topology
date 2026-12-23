import Canon.Other.Proofs.Lemmas.Braid.Closure.Writhe
import Canon.Other.Proofs.Lemmas.Braid.Word.CycleParity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Clauses
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureKnot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.WordCommute
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableBracket
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegatedParameter

/-!
# The reduced coloured Jones polynomial of a closed braid as a cut state sum

When the brackets of the cables of a closed braid are state sums over letters, turned on the edges
round the axis, the coloured Jones polynomial is the state sum on an irreducible module. The braid
commutes with the lowering operator, so cut at one edge round the axis it is a scalar, and that
scalar, in labels counted from the lowest weight, is the cut state sum in the variable colour.

## Main results

* `Canon.MelvinMorton.stateWeightSum_eq_circleTrace_mul`
* `Canon.MelvinMorton.coloredJones_closureDiagram`
* `Canon.MelvinMorton.reducedColoredJonesSeries_eq_spec`
-/

noncomputable section

open Finset

namespace Canon.MelvinMorton

open BraidWord QHolonomicity LaurentPolynomial

section Field

variable {K : Type*} [Field K] (A : Kˣ)

/-- The crossing weights of strands of one colour. -/
abbrev irreducibleWeight (N : ℕ) (pos : Bool) : Fin N → Fin N → Fin N → Fin N → K :=
  WeightModule.braiding A pos (WeightModule.irreducible A N) (WeightModule.irreducible A N)

/-- The weight of an edge round the axis. -/
def closingWeight (N : ℕ) (a : Fin N) : K :=
  (((-A ^ 2) ^ (-(WeightModule.irreducible A N).wt a) : Kˣ) : K)

variable {m : ℕ} (w : BraidWord (m + 1))

/-- The state sum of a closed braid on one irreducible module is the quantum dimension times the
state sum cut on the first position at any label. -/
theorem stateWeightSum_eq_circleTrace_mul (hA : ∀ k : ℕ, k ≠ 0 → (A : K) ^ k ≠ 1)
    (hw : ∀ p, IsTouched w p) (N : ℕ) (a : Fin N) :
    w.closureDiagram.stateWeightSum (irreducibleWeight A N) (axisWeight w (closingWeight A N)) =
      (WeightModule.irreducible A N).circleTrace A * w.closureDiagram.cutWeightSum
        (irreducibleWeight A N) (axisWeight w (closingWeight A N)) (edgeAt hw 0 0) a := by
  set M := WeightModule.irreducible A N
  set X := (wordMatrix w (irreducibleWeight A N)).transpose
  have hX := preservesWeight_transpose_wordMatrix A M w
  have hc := commute_transpose_wordMatrix hA
    (WeightModule.hasCommutatorRelation_irreducible A N) w
  have hprod : ∀ {k : ℕ} (t : Fin k → Fin N),
      ∏ q, closingWeight A N (t q) = (((-A ^ 2) ^ (-(M.power A k).wt t) : Kˣ) : K) := fun t => by
    rw [WeightModule.wt_power, ← sum_neg_distrib, ← prod_val_zpow]
    rfl
  rw [stateWeightSum_closureDiagram w hw, cutWeightSum_closureDiagram w hw]
  calc ∑ t : Fin (m + 1) → Fin N, (∏ q, closingWeight A N (t q)) * X t t
      = M.circleTrace A * M.cutEntry A X a := by
        simp only [hprod]
        exact WeightModule.sum_eq_circleTrace_mul_cutEntry hX hc a
    _ = _ := congrArg _ <| sum_nbij' (fun t => Fin.cons a t) Fin.tail
        (fun t _ => mem_filter.2 ⟨mem_univ _, Fin.cons_zero _ _⟩) (fun _ _ => mem_univ _)
        (fun t _ => Fin.tail_cons _ _)
        (fun f hf => by rw [← (mem_filter.1 hf).2, Fin.cons_self_tail])
        fun t _ => by
          have he : univ.erase (0 : Fin (m + 1)) = univ.map (Fin.succEmb m) := by
            ext q
            simp [Fin.exists_succ_eq]
          rw [he, prod_map, ← hprod]
          exact congrArg₂ _ (prod_congr rfl fun q _ => by simp) rfl

section Gauge

variable {A} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)

/-- The gauge between the braiding and the entries in a variable colour. -/
def gauge (A : Kˣ) (N : ℕ) (x : ℕ) : K :=
  qFactorial (quantumUnit A) x * (qFactorial (quantumUnit A) (N - 1 - x))⁻¹

include hA

/-- The gauge never vanishes. -/
theorem gauge_ne_zero (N x : ℕ) : gauge A N x ≠ 0 :=
  mul_ne_zero (qFactorial_quantumUnit_ne_zero hA x)
    (inv_ne_zero (qFactorial_quantumUnit_ne_zero hA _))

/-- In labels from the lowest weight the braiding is the entry in a variable colour, with the
framing factor and a gauge. -/
theorem irreducibleWeight_rev (N : ℕ) (pos : Bool) (u l u' l' : Fin N) :
    irreducibleWeight A N pos u.rev l.rev u'.rev l'.rev * (gauge A N u * gauge A N l) =
      ((A ^ ((if pos then 1 else -1 : ℤ) * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        colourWeight A (A ^ (N : ℤ)) pos u l u' l' * (gauge A N u' * gauge A N l') := by
  have hN : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by have := u.isLt; omega
  have hrev : ∀ x : Fin N, ((x.rev : ℕ) : ℤ) = (N : ℤ) - 1 - (x : ℕ) := fun x => by
    rw [Fin.val_rev]; omega
  rw [irreducibleWeight, WeightModule.braiding_irreducible hA, transitionEntry]
  by_cases h : (l' : ℕ) + u' = l + u
  swap
  · have h0 : colourWeight A (A ^ (N : ℤ)) pos (u : ℕ) l u' l' = 0 := if_neg fun h' => h h'.2
    rw [h0, if_neg (by simp only [hrev]; omega), zero_mul, mul_zero, zero_mul]
  have hAA : ((A ^ ((if pos then 1 else -1 : ℤ) * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
      ((A ^ ((if pos then -1 else 1 : ℤ) * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← zpow_add, ← add_mul,
      show (if pos then 1 else -1 : ℤ) + (if pos then -1 else 1) = 0 by cases pos <;> simp,
      zero_mul, zpow_zero, Units.val_one]
  rw [if_pos (by simp only [hrev]; omega),
    colourWeight_eq_irreducibleEntry hA l.isLt u'.isLt h,
    show ((u.rev : ℕ) : ℤ) - (u'.rev : ℕ) = (l : ℤ) - (l' : ℕ) by simp only [hrev]; omega]
  have hAA' : ∀ z : K, ((A ^ ((if pos then 1 else -1 : ℤ) * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
      (((A ^ ((if pos then -1 else 1 : ℤ) * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) * z) = z := fun z => by
    rw [← mul_assoc, hAA, one_mul]
  rw [hAA']
  rcases lt_or_ge (l : ℕ) l' with hlt | hle
  · have h0 : ∀ a b : ℤ, irreducibleEntry A pos ((N : ℤ) - 1) ((N : ℤ) - 1) a b
        ((l : ℤ) - (l' : ℕ)) = 0 := fun a b => by
      rw [irreducibleEntry, cutOff_of_neg (fun j => raisingScalar A pos ^ j) (by omega)]
      simp
    rw [h0, h0, zero_mul, zero_mul]
  obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) = l' + k := ⟨(l : ℕ) - l', by omega⟩
  have hu : (u' : ℕ) = u + k := by omega
  have hl := l.isLt
  have hu' := u'.isLt
  rw [show (l : ℤ) - (l' : ℕ) = (k : ℤ) by omega, ← hN,
    irreducibleEntry_natCast A (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
      (by simp [Fin.val_rev]; omega),
    irreducibleEntry_natCast A (by omega) (by omega) (by omega),
    show entryExponent pos ((N - 1 : ℕ) : ℤ) ((N - 1 : ℕ) : ℤ) ((u.rev : ℕ) : ℤ)
        ((l.rev : ℕ) : ℤ) (k : ℤ) =
      entryExponent pos ((N - 1 : ℕ) : ℤ) ((N - 1 : ℕ) : ℤ) (l : ℕ) (u : ℕ) (k : ℤ) by
        rw [hrev, hrev, hN]
        cases pos <;> simp [entryExponent] <;> ring,
    show (u.rev : ℕ) - k = N - 1 - u' by simp [Fin.val_rev]; omega,
    show N - 1 - (u.rev : ℕ) + k = u' by simp [Fin.val_rev]; omega,
    show N - 1 - (u.rev : ℕ) = u by simp [Fin.val_rev]; omega,
    show (u.rev : ℕ) = N - 1 - u by simp [Fin.val_rev]; omega,
    show (l : ℕ) - k = l' by omega, show N - 1 - (l : ℕ) + k = N - 1 - l' by omega]
  have h0 := qFactorial_quantumUnit_ne_zero hA
  have := h0 (N - 1 - u); have := h0 (N - 1 - u'); have := h0 (N - 1 - l)
  have := h0 (N - 1 - l'); have := h0 l; have := h0 l'; have := h0 u; have := h0 u'
  simp only [gauge]
  field_simp

variable (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
  (v₀ : Fin D.numCrossings × Bool)

omit hA in
/-- An edge weight of an irreducible module, in labels from the lowest weight, is that in a
variable colour up to sign. -/
theorem zpow_wt_rev (N : ℕ) (r : ℤ) (a : Fin N) :
    (((-A ^ 2) ^ (r * (WeightModule.irreducible A N).wt a.rev) : Kˣ) : K) =
      (((-1 : Kˣ) ^ (((N : ℤ) - 1) * r) : Kˣ) : K) *
        edgeWeight A (A ^ (N : ℤ)) r (a : ℕ) := by
  have ha : ((a.rev : ℕ) : ℤ) = (N : ℤ) - 1 - (a : ℕ) := by rw [Fin.val_rev]; omega
  rw [edgeWeight, ← Units.val_mul]
  congr 1
  rw [show (-A ^ 2 : Kˣ) = (-1) * A ^ (2 : ℤ) by rw [neg_one_mul, zpow_ofNat], mul_zpow,
    ← zpow_mul, ← zpow_mul, ← zpow_add]
  simp only [WeightModule.irreducible, ha]
  refine congrArg₂ _ ?_ (congrArg (A ^ ·) (by ring))
  have hev : ∀ z : ℤ, (-1 : Kˣ) ^ (2 * z) = 1 := fun z => by simp [zpow_mul]
  rw [show r * ((N : ℤ) - 1 - 2 * ((N : ℤ) - 1 - (a : ℕ))) =
    ((N : ℤ) - 1) * r + 2 * (r * ((a : ℕ) - ((N : ℤ) - 1))) by ring, zpow_add, hev, mul_one]

/-- The state weight on an irreducible module, in labels from the lowest weight, is that in a
variable colour times the framing factor and a sign. -/
theorem stateWeight_rev (N : ℕ) (l : Fin D.numCrossings × Bool → Fin N) :
    D.stateWeight (irreducibleWeight A N) (Function.update
        (fun v a => (((-A ^ 2) ^ (s v * (WeightModule.irreducible A N).wt a) : Kˣ) : K)) v₀ 1)
        (fun v => (l v).rev) =
      ((A ^ (D.writhe * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        (((-1 : Kˣ) ^ (((N : ℤ) - 1) * ∑ v ∈ univ.erase v₀, s v) : Kˣ) : K) *
        colourStateWeight D A (A ^ (N : ℤ)) s v₀ fun v => (l v : ℕ) := by
  set g : Fin D.numCrossings × Bool → K := fun v => gauge A N (l v) with hg
  have hpair : ∀ f : Fin D.numCrossings × Bool → K,
      ∏ v, f v = ∏ c, (f (c, true) * f (c, false)) := fun f => by
    rw [Fintype.prod_prod_type]; simp
  have hcross : ∏ c, irreducibleWeight A N (D.isPositive c) (l (c, true)).rev (l (c, false)).rev
        (l (D.nextVisit (c, true))).rev (l (D.nextVisit (c, false))).rev =
      ((A ^ (D.writhe * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        ∏ c, colourWeight A (A ^ (N : ℤ)) (D.isPositive c) (l (c, true) : ℕ) (l (c, false))
          (l (D.nextVisit (c, true))) (l (D.nextVisit (c, false))) := by
    refine mul_right_cancel₀ (b := ∏ v, g v)
      (prod_ne_zero_iff.2 fun v _ => gauge_ne_zero hA _ _) ?_
    conv_lhs => rw [hpair g, ← prod_mul_distrib]
    simp only [hg]
    rw [prod_congr rfl fun c _ => irreducibleWeight_rev hA N (D.isPositive c) (l (c, true))
      (l (c, false)) (l (D.nextVisit (c, true))) (l (D.nextVisit (c, false)))]
    rw [prod_mul_distrib, prod_mul_distrib,
      ← hpair fun v => gauge A N (l (D.nextVisit v)),
      Equiv.prod_comp D.nextVisit fun v => gauge A N (l v), prod_val_zpow, ← Finset.sum_mul]
    rfl
  have hedge : ∏ v, Function.update
        (fun v a => (((-A ^ 2) ^ (s v * (WeightModule.irreducible A N).wt a) : Kˣ) : K)) v₀ 1
          v (l v).rev =
      (((-1 : Kˣ) ^ (((N : ℤ) - 1) * ∑ v ∈ univ.erase v₀, s v) : Kˣ) : K) *
        ∏ v, Function.update (fun v => edgeWeight A (A ^ (N : ℤ)) (s v)) v₀ 1 v (l v : ℕ) := by
    rw [← mul_prod_erase univ _ (mem_univ v₀), Function.update_self, Pi.one_apply, one_mul,
      mul_sum, ← prod_val_zpow, ← mul_prod_erase univ (fun v => Function.update
        (fun v => edgeWeight A (A ^ (N : ℤ)) (s v)) v₀ 1 v (l v : ℕ)) (mem_univ v₀),
      Function.update_self, Pi.one_apply, one_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hv), Function.update_of_ne (ne_of_mem_erase hv),
      zpow_wt_rev]
  rw [colourStateWeight]
  unfold LinkDiagram.stateWeight
  rw [hcross, hedge]
  ring

/-- The cut state sum on an irreducible module at the label of the lowest weight is the cut state
sum in a variable colour, up to framing and sign. -/
theorem cutWeightSum_rev (N : ℕ) (a : Fin N) :
    D.cutWeightSum (irreducibleWeight A N)
        (fun v a => (((-A ^ 2) ^ (s v * (WeightModule.irreducible A N).wt a) : Kˣ) : K)) v₀
        a.rev =
      ((A ^ (D.writhe * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) *
        (((-1 : Kˣ) ^ (((N : ℤ) - 1) * ∑ v ∈ univ.erase v₀, s v) : Kˣ) : K) *
        ∑ l ∈ labelBox D v₀ a N, colourStateWeight D A (A ^ (N : ℤ)) s v₀ l := by
  rw [sum_labelBox_eq_cutWeightSum]
  unfold LinkDiagram.cutWeightSum
  rw [mul_sum]
  refine sum_nbij' (fun l v => (l v).rev) (fun l v => (l v).rev)
    (fun l hl => ?_) (fun l hl => ?_) (fun l _ => funext fun v => Fin.rev_rev _)
    (fun l _ => funext fun v => Fin.rev_rev _) fun l _ => ?_
  · simp [(mem_filter.1 hl).2]
  · simp [(mem_filter.1 hl).2]
  · have h := stateWeight_rev hA D s v₀ N fun v => (l v).rev
    simp only [Fin.rev_rev] at h
    refine h.trans (congrArg _ ?_)
    refine congrArg₂ _ rfl (prod_congr rfl fun v _ => ?_)
    rcases eq_or_ne v v₀ with rfl | hv
    · simp
    · simp [hv]

end Gauge

/-- The turnings of the edges round the axis, the first position left out, add up to minus the
number of the other positions. -/
theorem sum_erase_axisTurning (hw : ∀ p, IsTouched w p) :
    ∑ v ∈ univ.erase (edgeAt hw 0 0), axisTurning w v = -(m : ℤ) := by
  classical
  have hc : (univ.filter fun v => IsFirst w v.1 (visitPos w v)).card = m + 1 := by
    refine (card_nbij' (visitPos w) (edgeAt hw 0) (fun _ _ => mem_univ _)
      (fun q _ => mem_filter.2 ⟨mem_univ _, ?_⟩) (fun v hv => ?_)
      (fun q _ => visitPos_edgeAt hw 0 q)).trans (Fintype.card_fin (m + 1))
    · rw [isFirst_iff hw, visitPos_edgeAt]
    · exact (isFirst_iff hw v).1 (mem_filter.1 hv).2
  have htot : ∑ v, axisTurning w v = -((m : ℤ) + 1) := by
    simp only [axisTurning]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, hc]
    simp
  have h0 : axisTurning w (edgeAt hw 0 0) = -1 :=
    if_pos ((isFirst_iff hw _).2 (by rw [visitPos_edgeAt]))
  have h := add_sum_erase univ (axisTurning w) (mem_univ (edgeAt hw 0 0))
  omega

/-- The weights on the edges round the axis as powers of `-A²`. -/
theorem axisWeight_closingWeight (N : ℕ) :
    axisWeight w (closingWeight A N) = fun v a =>
      (((-A ^ 2) ^ (axisTurning w v * (WeightModule.irreducible A N).wt a) : Kˣ) : K) := by
  funext v a
  by_cases hf : IsFirst w v.1 (visitPos w v) <;>
    simp [axisWeight, axisTurning, closingWeight, hf]

end Field

section Diagram

open KnotPolynomial (expSubst expUnit)

/-- The quantum integer as a rational function of the bracket variable. -/
theorem intLaurentToRatFunc_bracketQInt (N : ℤ) :
    intLaurentToRatFunc (bracketQInt N) = qInt (QHolonomicity.bracketUnit ^ 2) N := by
  have h : Units.map intLaurentToRatFunc.toMonoidHom (isUnit_T (R := ℤ) 2).unit =
      QHolonomicity.bracketUnit ^ 2 :=
    Units.ext ((intLaurentToRatFunc_T 2).trans (by rw [zpow_ofNat]))
  simp only [bracketQInt, qInt, apply_ite intLaurentToRatFunc, map_neg, map_qNat]
  erw [h]

variable {D : LinkDiagram} {s : Fin D.numCrossings × Bool → ℤ}
  {v₀ : Fin D.numCrossings × Bool} {N : ℕ}

/-- When the brackets of the cables of a diagram without free circles are state sums over letters
and its state sum on an irreducible module is a scalar cut at one edge, its coloured bracket is the
quantum integer times the cut state sum, framed by the writhe, with the sign of the turnings. -/
theorem coloredBracket_eq_bracketQInt_mul (a : Fin N)
    (hcable : ∀ j : D.Component → ℕ, (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D s j)
    (hfree : D.numFreeCircles = 0)
    (hscalar : D.stateWeightSum (irreducibleWeight QHolonomicity.bracketUnit N)
        (fun v a => (((-QHolonomicity.bracketUnit ^ 2) ^
          (s v * (WeightModule.irreducible QHolonomicity.bracketUnit N).wt a) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ)) =
      (WeightModule.irreducible QHolonomicity.bracketUnit N).circleTrace
          QHolonomicity.bracketUnit *
        D.cutWeightSum (irreducibleWeight QHolonomicity.bracketUnit N)
          (fun v a => (((-QHolonomicity.bracketUnit ^ 2) ^
            (s v * (WeightModule.irreducible QHolonomicity.bracketUnit N).wt a) : (RatFunc ℚ)ˣ) :
              RatFunc ℚ)) v₀ a.rev) :
    (D.coloredBracket fun _ => (N : ℤ) - 1) =
      C ((((N : ℤ) - 1) * (1 + ∑ v ∈ univ.erase v₀, s v)).negOnePow : ℤ) *
        T (((N : ℤ) ^ 2 - 1) * D.writhe) * (bracketQInt N * ∑ l ∈ labelBox D v₀ a N,
          colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l) := by
  have hA := bracketUnit_zpow_inj
  have hN : 1 ≤ N := a.pos
  apply intLaurentToRatFunc_injective
  have hnet : intLaurentToRatFunc (D.coloredBracket fun _ => (N : ℤ) - 1) = _ :=
    intLaurentToRatFunc_coloredBracket D s hcable fun _ => N
  rw [network_const, hfree, pow_zero, mul_one] at hnet
  rw [hnet, hscalar, circleTrace_irreducible, map_mul, map_mul, map_mul, intLaurentToRatFunc_T,
    cutWeightSum_rev hA D s v₀ N a, qInt_neg_unit, intLaurentToRatFunc_bracketQInt, map_sum]
  simp only [map_colourStateWeight, map_zpow]
  rw [show Units.map intLaurentToRatFunc.toMonoidHom laurentVariable = QHolonomicity.bracketUnit
    from map_laurentVariable, eq_intCast, map_intCast]
  set S := ∑ l ∈ labelBox D v₀ a N, colourStateWeight D QHolonomicity.bracketUnit
    (QHolonomicity.bracketUnit ^ (N : ℤ)) s v₀ l
  have hcast : ∀ z : ℤ, (((z.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) = (-1) ^ z := fun z => by
    rcases Int.even_or_odd z with hev | hodd
    · rw [Int.negOnePow_even _ hev, Even.neg_one_zpow hev]; simp
    · rw [Int.negOnePow_odd _ hodd, Odd.neg_one_zpow hodd]; simp
  set σ := ∑ v ∈ univ.erase v₀, s v
  have hsign : (-1 : RatFunc ℚ) ^ (((N : ℤ) - 1) * (1 + σ)) = (-1) ^ (N - 1) *
      (((-1 : (RatFunc ℚ)ˣ) ^ (((N : ℤ) - 1) * σ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, ← zpow_natCast,
      ← zpow_add₀ (by norm_num), show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]
    ring_nf
  rw [hcast, hsign, mul_comm ((N : ℤ) ^ 2 - 1)]
  ring

/-- When the brackets of the cables of a diagram without free circles are state sums over letters
and its state sum on an irreducible module is a scalar cut at one edge, the coloured Jones
polynomial is the quantum integer times the cut state sum. -/
theorem coloredJones_eq_bracketQInt_mul (a : Fin N)
    (hcable : ∀ j : D.Component → ℕ, (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D s j)
    (hfree : D.numFreeCircles = 0)
    (hscalar : D.stateWeightSum (irreducibleWeight QHolonomicity.bracketUnit N)
        (fun v a => (((-QHolonomicity.bracketUnit ^ 2) ^
          (s v * (WeightModule.irreducible QHolonomicity.bracketUnit N).wt a) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ)) =
      (WeightModule.irreducible QHolonomicity.bracketUnit N).circleTrace
          QHolonomicity.bracketUnit *
        D.cutWeightSum (irreducibleWeight QHolonomicity.bracketUnit N)
          (fun v a => (((-QHolonomicity.bracketUnit ^ 2) ^
            (s v * (WeightModule.irreducible QHolonomicity.bracketUnit N).wt a) : (RatFunc ℚ)ˣ) :
              RatFunc ℚ)) v₀ a.rev)
    (hpar : Even (D.writhe + ∑ v ∈ univ.erase v₀, s v)) :
    D.coloredJones N = bracketQInt N * ∑ l ∈ labelBox D v₀ a N,
      colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l := by
  have hsign : ((((N : ℤ) - 1) * (1 + D.writhe)).negOnePow : ℤ) *
      ((((N : ℤ) - 1) * (1 + ∑ v ∈ univ.erase v₀, s v)).negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even]
    · rfl
    rw [show ((N : ℤ) - 1) * (1 + D.writhe) + ((N : ℤ) - 1) * (1 + ∑ v ∈ univ.erase v₀, s v) =
      ((N : ℤ) - 1) * (D.writhe + ∑ v ∈ univ.erase v₀, s v + 2) by ring]
    exact (hpar.add even_two).mul_left _
  have hC := congrArg (C : ℤ →+* ℤ[T;T⁻¹]) hsign
  rw [map_mul, map_one] at hC
  have hT : (T (-(((N : ℤ) ^ 2 - 1) * D.writhe)) : ℤ[T;T⁻¹]) * T (((N : ℤ) ^ 2 - 1) * D.writhe) =
      1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  rw [LinkDiagram.coloredJones, coloredBracket_eq_bracketQInt_mul a hcable hfree hscalar]
  set S := ∑ l ∈ labelBox D v₀ a N,
    colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l
  linear_combination (bracketQInt N * S *
    (T (-(((N : ℤ) ^ 2 - 1) * D.writhe)) * T (((N : ℤ) ^ 2 - 1) * D.writhe))) * hC +
      bracketQInt N * S * hT

/-- The series of a reduced coloured Jones polynomial that is a cut state sum. -/
theorem reducedColoredJonesSeries_eq_spec (hK : D.IsKnotDiagram) (hN : 1 ≤ N)
    (h : D.coloredJones N = bracketQInt N * ∑ l ∈ cutBox D v₀ N,
      colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l) :
    D.reducedColoredJonesSeries N = spec N (cutSeries D s v₀) := by
  have hu : Units.map (expSubst (1 / 4)).toMonoidHom laurentVariable = expUnit (1 / 4) :=
    Units.ext <| by
      show expSubst (1 / 4) (laurentVariable : ℤ[T;T⁻¹]) = _
      rw [laurentVariable, IsUnit.unit_spec, expSubst, eval₂_T, zpow_one]
  rw [spec_cutSeries _ _ _ (exists_iterate_nextVisit_eq hK _) hN,
    LinkDiagram.reducedColoredJonesSeries, LinkDiagram.coloredJonesSeries, h, map_mul,
    mul_right_comm, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_expSubst_bracketQInt]; exact Nat.cast_ne_zero.2 (by omega)),
    one_mul, map_sum]
  simp only [map_colourStateWeight, map_zpow, hu]

end Diagram

section Closure

variable {n : ℕ} {w : BraidWord n}

/-- A one-cycle braid has writhe of the parity of one less than its number of strands. -/
theorem even_writhe_sub {m : ℕ} {w : BraidWord (m + 1)} (hK : w.closureDiagram.IsKnotDiagram) :
    Even (w.closureDiagram.writhe + -(m : ℤ)) := by
  have h := BraidGroup.neg_one_pow_strands _ (Nat.succ_pos m)
    (sameCycle_toPerm_of_isKnotDiagram hK)
  rw [writhe_closureDiagram]
  set e := Multiplicative.toAdd (BraidGroup.exponentSum (BraidGroup.ofWord w))
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have h1 : (-1 : ℤˣ) ^ (e + -(m : ℤ)) = -1 := Odd.neg_one_zpow hodd
  have h2 : (-1 : ℤˣ) ^ m = (-1) ^ e := by
    rw [pow_succ, mul_neg_one] at h
    exact neg_injective h
  rw [zpow_add, zpow_neg, zpow_natCast, h2, mul_inv_cancel] at h1
  exact absurd h1 (by decide)

/-- When the brackets of its cables are state sums over letters, the coloured Jones polynomial of
a closed braid that is a knot is the quantum integer times its state sum cut at any label. -/
theorem coloredJones_closureDiagram (hn : 2 ≤ n) (hK : w.closureDiagram.IsKnotDiagram)
    (hcable : ∀ j : w.closureDiagram.Component → ℕ,
      (w.closureDiagram.cable j).kauffmanBracket = circleValue ^ (∑ k, j (Sum.inr k)) *
        cableStateSum laurentVariable w.closureDiagram (axisTurning w) j)
    {N : ℕ} (a : Fin N) :
    w.closureDiagram.coloredJones N = bracketQInt N *
      ∑ l ∈ labelBox w.closureDiagram
          (edgeAt (isTouched_of_isKnotDiagram hn hK) 0 ⟨0, by omega⟩) a N,
        colourStateWeight w.closureDiagram laurentVariable (laurentVariable ^ (N : ℤ))
          (axisTurning w) (edgeAt (isTouched_of_isKnotDiagram hn hK) 0 ⟨0, by omega⟩) l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hw := isTouched_of_isKnotDiagram hn hK
  refine @coloredJones_eq_bracketQInt_mul w.closureDiagram (axisTurning w)
    (edgeAt hw 0 (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))) N a hcable
    (numFreeCircles_eq_zero hn hK) ?_ ?_
  · have h := stateWeightSum_eq_circleTrace_mul _ w (forall_pow_ne_one bracketUnit_zpow_inj) hw N
      a.rev
    rw [axisWeight_closingWeight] at h
    exact h
  · have h := sum_erase_axisTurning w hw
    exact h ▸ even_writhe_sub hK

end Closure

end Canon.MelvinMorton

end
