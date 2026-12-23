/-
A fibre integral over the complementary pair of two glued intervals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PointContraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Torsion
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.CutInterval
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# The complementary pair of two glued intervals

The free interval glued to the one with two `A`-ends has no residual fields, and the constants of
the pieces are two odd lines in the complement.  A pairing of the product of these constants, with
one vertex, has fibre integrals; their constant has one inverse power of `ħ`, their average one
power, and the product of the two is a sign.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing.ComplementPair

/-- The value of a residual coordinate. -/
def residualValue {W : GradedSpace.{0}} (j : W.Index) (val : W.space j →ₗ[ℝ] ℝ) :
    List W.Point → StateRing
  | [⟨i, v⟩] => by
      classical
      exact if h : i = j then algebraMap ℝ StateRing (val (h ▸ v)) else 0
  | _ => 0

/-- It is a formal functional. -/
theorem residualValue_mem {W : GradedSpace.{0}} (j : W.Index) (val : W.space j →ₗ[ℝ] ℝ) :
    residualValue j val ∈ formalFunctionals W StateRing := by
  classical
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · rcases eq_or_ne i j with rfl | h
      · simp [residualValue]
      · simp [residualValue, h]
    all_goals simp [residualValue]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · rcases eq_or_ne i j with rfl | h
      · simp [residualValue, Algebra.smul_def]
      · simp [residualValue, h]
    all_goals simp [residualValue]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [residualValue]

/-- Its coefficients have no power of the vertex variable or of `ħ`. -/
theorem coeff_residualValue {W : GradedSpace.{0}} (j : W.Index) (val : W.space j →ₗ[ℝ] ℝ)
    (l : List W.Point) {K : ℕ} {e : ℤ} (h : K ≠ 0 ∨ e ≠ 0) :
    (PowerSeries.coeff K (residualValue j val l)).coeff e = 0 := by
  classical
  have h0 : ∀ t : ℝ, (PowerSeries.coeff K (algebraMap ℝ StateRing t)).coeff e = 0 := fun t => by
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul_stateRing, PowerSeries.coeff_one]
    rcases h with h | h
    · simp [if_neg h]
    · split_ifs
      · simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne h, mul_zero]
      · simp
  match l with
  | [] => simp [residualValue]
  | [⟨i, v⟩] =>
    simp only [residualValue]
    split_ifs
    · exact h0 _
    · simp
  | _ :: _ :: _ => simp [residualValue]

/-- The gluing of the free interval to the one with two `A`-ends. -/
abbrev gluing : BoundaryGluing (interval (∅ : Set Ends)) (interval (univ : Set Ends))
    (interval (gluedPart ∅ univ)) :=
  QuantisationTheory.CutInterval.cutBetween ∅ univ (notMem_empty _) (mem_univ _)

/-- The bases of the free interval. -/
abbrev left : ResidualBases IntervalModel.gauge := IntervalWitness.bases 1

/-- The bases of the interval with two `A`-ends. -/
abbrev right : ResidualBases IntervalPropagator.gaugeA := IntervalWitness.basesTwo

/-- The constant of the first piece. -/
abbrev leftIndex : (left.gaugeData.variables Unit).Index :=
  Sum.inl (true, (), ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

/-- The constant of the second piece. -/
abbrev rightIndex : (right.gaugeData.variables Unit).Index :=
  Sum.inl (false, (), ⟨(1 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

/-- The first functional: the constant, with one vertex. -/
def leftValue : List (left.gaugeData.variables Unit).Point → StateRing :=
  (PowerSeries.X : StateRing) • residualValue leftIndex (LinearMap.id (R := ℝ) (M := ℝ))

/-- The second functional: the constant. -/
def rightValue : List (right.gaugeData.variables Unit).Point → StateRing :=
  residualValue rightIndex (LinearMap.id (R := ℝ) (M := ℝ))

/-- The coefficients of the first functional. -/
theorem coeff_leftValue (l : List (left.gaugeData.variables Unit).Point) (K : ℕ) (e : ℤ)
    (h : K ≠ 1 ∨ e ≠ 0) : (PowerSeries.coeff K (leftValue l)).coeff e = 0 := by
  rw [leftValue, Pi.smul_apply, smul_eq_mul]
  rcases K with _ | K
  · simp
  · rw [PowerSeries.coeff_succ_X_mul]
    exact coeff_residualValue _ _ _ (h.imp (fun h => by simpa using h) id)

/-- They vanish on a boundary field. -/
theorem leftValue_inr (x : (left.gaugeData.variables Unit).Point)
    (hx : (CompositeIndex.block? x.1).isSome) (l : List (left.gaugeData.variables Unit).Point) :
    leftValue (x :: l) = 0 := by
  obtain ⟨r | a, v⟩ := x
  · simp [CompositeIndex.block?] at hx
  · rcases l with _ | ⟨b, l⟩ <;> simp [leftValue, residualValue]

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))} (c : ResidualBases gf)

/-- The glued interval has no residual coordinates. -/
theorem isEmpty_res : IsEmpty c.gaugeData.Res := by
  have h0 : (gluedPart (∅ : Set Ends) univ).Nonempty :=
    ⟨Sum.inr 0, Or.inr ⟨Sum.inr 0, mem_univ _, rfl⟩⟩
  have h1 : gluedPart (∅ : Set Ends) univ ≠ univ := fun h => by
    have hm : (Sum.inl 0 : Ends) ∈ gluedPart (∅ : Set Ends) univ := by rw [h]; exact mem_univ _
    exact hm.elim (fun ⟨_, h, _⟩ => h) fun ⟨_, _, h⟩ => nomatch h
  refine ⟨fun ⟨p, i⟩ => ?_⟩
  have hs : Subsingleton ((interval (gluedPart (∅ : Set Ends) univ)).cohomologyA (p : ℕ)) := by
    obtain ⟨p, hp⟩ := p
    rcases p with _ | _ | p
    · exact Manifold.IntervalForms.subsingleton_cohomology_zero h0
    · exact Manifold.IntervalForms.subsingleton_cohomology_one h1
    · omega
  exact ((c.basisA p).ne_zero i) (Subsingleton.elim _ _)

/-- The two functionals can be paired. -/
theorem exists_pairing :
    ∃ F, IsCompositeSeamPairing gluing leftValue rightValue F := by
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have h₁ : leftValue ∈ formalFunctionals _ StateRing :=
    Submodule.smul_mem _ _ (residualValue_mem _ _)
  have h₂ : rightValue ∈ formalFunctionals _ StateRing := residualValue_mem _ _
  exact exists_isCompositeSeamPairing_of_contractible
    (seamContractible_point gluing (0 : EuclideanSpace ℝ (Fin 0)) h₁ h₂) h₁ h₂

/-- The contraction is the product: nothing sits on the seam. -/
theorem coeff_contraction {a : List (left.gaugeData.variables Unit).Point}
    {b : List (right.gaugeData.variables Unit).Point} {w : StateRing}
    (hw : IsCompositeSeamContraction gluing leftValue rightValue a b w) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K w).coeff e =
      if K = 1 ∧ e = 0 then (PowerSeries.coeff 1 (leftValue a)).coeff 0 *
        (PowerSeries.coeff 0 (rightValue b)).coeff 0 else 0 := by
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have h₁ : leftValue ∈ formalFunctionals _ StateRing :=
    Submodule.smul_mem _ _ (residualValue_mem _ _)
  have h₂ : rightValue ∈ formalFunctionals _ StateRing := residualValue_mem _ _
  have y : gluing.S := (0 : EuclideanSpace ℝ (Fin 0))
  rw [coeff_eq_contractionCoeff (seamContractible_point gluing y h₁ h₂) hw (m := 0)
    (fun k hk K' _ i q β => ?_) e, contractionCoeff]
  · simp only [zero_add, Finset.sum_range_one, pow_zero, Fintype.sum_unique,
      seamTerm_point_zero gluing y]
    have hf : ∀ K', K' ≠ 1 → ∀ e₁, (PowerSeries.coeff K' (leftValue a)).coeff e₁ = 0 :=
      fun K' h e₁ => coeff_leftValue a K' e₁ (Or.inl h)
    have hb : ∀ K' e₁, K' ≠ 0 ∨ e₁ ≠ 0 → (PowerSeries.coeff K' (rightValue b)).coeff e₁ = 0 :=
      fun K' e₁ h => coeff_residualValue _ _ b h
    have hterm : ∀ K' e₁, K' ≠ 1 ∨ e₁ ≠ 0 →
        (PowerSeries.coeff K' (leftValue a)).coeff e₁ = 0 := coeff_leftValue a
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero]
    have hsum : ∀ K', (∑ᶠ e₁ : ℤ, (PowerSeries.coeff K' (leftValue a)).coeff e₁ *
        (PowerSeries.coeff (K - K') (rightValue b)).coeff (e - e₁)) =
        (PowerSeries.coeff K' (leftValue a)).coeff 0 *
          (PowerSeries.coeff (K - K') (rightValue b)).coeff e := fun K' => by
      rw [finsum_eq_single _ 0 fun e₁ h => by rw [hterm K' e₁ (Or.inr h), zero_mul], sub_zero]
    simp only [hsum]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [Finset.sum_eq_single 1 (fun K' _ h => by rw [hf K' h, zero_mul]) (by simp)]
    · refine Finset.sum_eq_zero fun K' hK' => ?_
      rw [Finset.mem_range] at hK'
      rcases eq_or_ne K' 1 with rfl | hne
      · exact mul_eq_zero_of_right _ (hb _ _ (by
          by_cases hK : K = 1
          · exact Or.inr fun he => h ⟨hK, he⟩
          · exact Or.inl (by omega)))
      · rw [hf K' hne, zero_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from hk)
    rw [List.ofFn_succ]
    exact (congrArg (PowerSeries.coeff K') (leftValue_inr _ rfl _)).trans (map_zero _)

/-- The residual coordinates of the pieces. -/
abbrev PairRes : Type := left.gaugeData.Res ⊕ right.gaugeData.Res

/-- Their form degrees. -/
abbrev pairDeg : PairRes → ℕ := Sum.elim left.gaugeData.deg right.gaugeData.deg

/-- The constant of the first piece among them. -/
abbrev leftCoord : Bool × Unit × PairRes :=
  (true, (), Sum.inl ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

/-- The constant of the second piece among them. -/
abbrev rightCoord : Bool × Unit × PairRes :=
  (false, (), Sum.inr ⟨(1 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

/-- The four coordinates and their degrees. -/
theorem coord_cases (y : Bool × Unit × PairRes) :
    (y = leftCoord ∧ coordinateDegree pairDeg y = 1) ∨
      (y = rightCoord ∧ coordinateDegree pairDeg y = -1) ∨
      (y = (false, (), leftCoord.2.2) ∧ coordinateDegree pairDeg y = -2) ∨
      (y = (true, (), rightCoord.2.2) ∧ coordinateDegree pairDeg y = 0) := by
  rcases y with ⟨b, ⟨⟩, ⟨p, i⟩ | ⟨p, i⟩⟩ <;> fin_cases p
  · obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases b
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ⟨rfl, rfl⟩
  · exact (show Fin 0 from i).elim0
  · exact (show Fin 0 from i).elim0
  · obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases b
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- The Koszul sign of a division is an integer. -/
theorem exists_eq_intCast_of_mem_splits {W : GradedSpace.{0}} : ∀ (l : List W.Point),
    ∀ t ∈ splits StateRing l, ∃ u : ℤ, t.2.2 = (u : StateRing)
  | [], t, ht => ⟨1, by rw [List.mem_singleton.1 ht, Int.cast_one]⟩
  | x :: l, t, ht => by
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu⟩ := exists_eq_intCast_of_mem_splits l s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨u, hu⟩
    · exact ⟨(((W.degree x.1 * W.listDegree s.1).negOnePow : ℤˣ) : ℤ) * u, by
        rw [Int.cast_mul, ← hu]; rfl⟩

/-- A residual variable of the pieces. -/
abbrev entry (y : Bool × Unit × PairRes) (v : ℝ) :
    (gluedVariables left right gluing Unit).Point :=
  ⟨Sum.inl y, v⟩

variable {F : List (gluedVariables left right gluing Unit).Point → StateRing}
  (hF : IsCompositeSeamPairing gluing leftValue rightValue F)
include hF

/-- The pairing has one vertex and no power of `ħ`. -/
theorem coeff_pairing (l : List (gluedVariables left right gluing Unit).Point) (K : ℕ) (e : ℤ)
    (h : K ≠ 1 ∨ e ≠ 0 ∨ l.length < 2) : (PowerSeries.coeff K (F l)).coeff e = 0 := by
  obtain ⟨-, r₁, r₂, -, hl⟩ := hF
  obtain ⟨w, hw, hw0, he⟩ := hl l
  have hval : ∀ t ∈ splits StateRing l, (PowerSeries.coeff K (w t.1 t.2.1)).coeff e = 0 := by
    intro t ht
    by_cases hd : (∀ x ∈ t.1, (r₁ x).isSome) ∧ ∀ x ∈ t.2.1, (r₂ x).isSome
    · rw [coeff_contraction (hw t ht hd)]
      split_ifs with hKe
      · have hlen : t.1.length + t.2.1.length < 2 := by
          rw [(length_and_degree_of_mem_splits ht).1]
          exact (h.resolve_left (not_not.2 hKe.1)).resolve_left (not_not.2 hKe.2)
        rcases Nat.eq_zero_or_pos t.1.length with h1 | h1
        · rw [List.length_eq_zero_iff.1 h1]
          simp [leftValue, residualValue]
        · rw [List.length_eq_zero_iff.1 (show t.2.1.length = 0 by omega)]
          simp [rightValue, residualValue]
      · rfl
    · rw [hw0 t ht hd, map_zero]; rfl
  rw [he]
  have hsum : ∀ ts : List (List (gluedVariables left right gluing Unit).Point ×
      List (gluedVariables left right gluing Unit).Point × StateRing),
      (∀ t ∈ ts, t ∈ splits StateRing l) →
      (PowerSeries.coeff K (ts.map fun t => t.2.2 * w t.1 t.2.1).sum).coeff e = 0 := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro hm
      obtain ⟨u, hu⟩ := exists_eq_intCast_of_mem_splits l t (hm t List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih fun t ht => hm t (List.mem_cons_of_mem _ ht), add_zero, hu, ← zsmul_eq_mul, map_zsmul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hval t (hm t List.mem_cons_self),
        smul_zero]
  exact hsum _ fun _ ht => ht

/-- On the two constants it is the product. -/
theorem coeff_pairing_pair (v w : ℝ) :
    (PowerSeries.coeff 1 (F [entry leftCoord v, entry rightCoord w])).coeff 0 = (v : ℂ) * w := by
  obtain ⟨-, r₁, r₂, hr, hl⟩ := hF
  obtain ⟨wt, hw, hw0, he⟩ := hl [entry leftCoord v, entry rightCoord w]
  obtain ⟨ha₁, ha₂⟩ := hr (entry leftCoord v)
  obtain ⟨hb₁, hb₂⟩ := hr (entry rightCoord w)
  have h0 : ∀ t ∈ splits StateRing [entry leftCoord v, entry rightCoord w],
      ¬ ((∀ x ∈ t.1, (r₁ x).isSome) ∧ ∀ x ∈ t.2.1, (r₂ x).isSome) → wt t.1 t.2.1 = 0 := hw0
  simp only [splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append,
    GradedSpace.listDegree, List.sum_nil, add_zero] at he h0 hw
  rw [show wt [entry leftCoord v, entry rightCoord w] [] = 0 from
      h0 (_, _, _) List.mem_cons_self (by simp [hb₁]),
    show wt [entry rightCoord w] [entry leftCoord v] = 0 from
      h0 (_, _, _) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [ha₂]),
    show wt [] [entry leftCoord v, entry rightCoord w] = 0 from
      h0 (_, _, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (by simp [ha₂])] at he
  have hc := hw (_, _, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    ⟨by simp [ha₁], by simp [hb₂]⟩
  simp only [List.filterMap_cons, List.filterMap_nil, ha₁, hb₂] at hc
  have hA : leftValue [⟨leftIndex, v⟩] = PowerSeries.X * algebraMap ℝ StateRing v := by
    rw [leftValue, Pi.smul_apply, smul_eq_mul]
    refine congrArg _ ?_
    simp only [residualValue]
    exact dif_pos trivial
  have hB : rightValue [⟨rightIndex, w⟩] = algebraMap ℝ StateRing w := by
    simp only [rightValue, residualValue]
    exact dif_pos trivial
  have hw1 := coeff_contraction hc 1 0
  rw [if_pos ⟨rfl, rfl⟩] at hw1
  rw [he]
  simp only [mul_zero, zero_add, add_zero, koszulSign, mul_zero, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, mul_one, one_mul]
  refine hw1.trans ?_
  erw [hA, hB]
  have ht : ∀ t : ℝ, (PowerSeries.coeff 0 (algebraMap ℝ StateRing t)).coeff 0 = (t : ℂ) :=
    fun t => by
      rw [Algebra.algebraMap_eq_smul_one, coeff_smul_stateRing, PowerSeries.coeff_one, if_pos rfl,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
  rw [PowerSeries.coeff_succ_X_mul, ht, ht]

omit hF

/-- The pairing of residual vectors is linear in the first. -/
theorem coordinatePairing_smul (t : ℝ) (v w : Bool × Unit × PairRes → ℝ) :
    coordinatePairing 0 pairDeg (t • v) w = t * coordinatePairing 0 pairDeg v w := by
  simp only [coordinatePairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

/-- There is one coordinate in each degree. -/
theorem coord_unique {y y' : Bool × Unit × PairRes}
    (h : coordinateDegree pairDeg y = coordinateDegree pairDeg y') : y = y' := by
  rcases coord_cases y with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ <;>
    rcases coord_cases y' with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ <;>
    first | rfl | omega

section Frame

variable {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × Unit × PairRes → ℝ}
  (hdeg : ∀ r y, (coordinateDegree pairDeg y ≠ de r → e r y = 0))
  (hdual : ∀ r s, coordinatePairing 0 pairDeg (e r) (f s) = if r = s then 1 else 0)
include hdeg hdual

/-- A line has the degree of a coordinate, on which it does not vanish. -/
theorem exists_coord (r : Fin m) :
    ∃ y, coordinateDegree pairDeg y = de r ∧ e r y ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : e r = (0 : ℝ) • e r := funext fun y => by
    by_cases hy : coordinateDegree pairDeg y = de r
    · simp [h y hy]
    · simp [hdeg r y hy]
  have := hdual r r
  rw [h0, coordinatePairing_smul, zero_mul, if_pos rfl] at this
  exact zero_ne_one this

/-- Two lines have different degrees. -/
theorem line_injective : Function.Injective de := fun r s hrs => by
  by_contra hne
  obtain ⟨y, hy, hy0⟩ := exists_coord hdeg hdual s
  have he : e r = (e r y / e s y) • e s := funext fun y' => by
    by_cases h : y' = y
    · subst h; simp [hy0]
    · have h' : coordinateDegree pairDeg y' ≠ de s := fun h'' =>
        h (coord_unique (h''.trans hy.symm))
      simp [hdeg r y' (hrs ▸ h'), hdeg s y' h']
  have h₁ := hdual r r
  rw [he, coordinatePairing_smul, hdual s r, if_neg (Ne.symm hne), mul_zero, if_pos rfl] at h₁
  exact zero_ne_one h₁

/-- A frame has two lines, of degrees `1` and `-1`. -/
theorem exists_lines (σ : (Bool × Unit × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × Unit × PairRes)
    (heven : Even (Fintype.card {r // Even (de r)})) {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hdet : q.det ≠ 0) :
    ∃ a b, de a = 1 ∧ de b = -1 ∧ (∀ r, r = a ∨ r = b) := by
  have := isEmpty_res c
  have hm : m = 2 := by
    have h4 : Fintype.card (Bool × Unit × PairRes) = 4 := rfl
    have h := (Fintype.card_congr σ).trans h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_eq_zero, zero_add] at h
    omega
  subst hm
  have hpartner : ∀ r, ∃ s, de s = -de r := fun r => by
    by_contra h
    push Not at h
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero r fun s => hq r s fun h0 => h s (by omega))
  have hval : ∀ r, de r = 1 ∨ de r = -1 ∨ de r = 0 := fun r => by
    obtain ⟨s, hs⟩ := hpartner r
    obtain ⟨y, hy, -⟩ := exists_coord hdeg hdual r
    obtain ⟨y', hy', -⟩ := exists_coord hdeg hdual s
    rcases coord_cases y with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      rcases coord_cases y' with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega
  have hinj := line_injective hdeg hdual
  have hne : de 0 ≠ de 1 := fun h => absurd (hinj h) (by decide)
  have hodd : ∀ r, de r ≠ 0 := fun r h0 => by
    have h1 : Fintype.card {r // Even (de r)} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨r, by simp [h0]⟩, fun ⟨s, hs⟩ => Subtype.ext (hinj (by
        rw [h0]
        rcases hval s with h | h | h
        · simp [h] at hs
        · simp [h] at hs
        · exact h))⟩
    rw [h1] at heven
    exact Nat.not_even_one heven
  have hv : ∀ r, de r = 1 ∨ de r = -1 := fun r => by
    rcases hval r with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hodd r)
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
  · omega
  · exact ⟨0, 1, h0, h1, fun r => by fin_cases r <;> simp⟩
  · exact ⟨1, 0, h1, h0, fun r => by fin_cases r <;> simp⟩
  · omega

end Frame

section Lines

variable {m : ℕ} {de : Fin m → ℤ} {G : GradedSpace.{0}}

/-- A formal functional vanishes where an odd line is met twice. -/
theorem apply_twice {g : List (G.prod (lineSpace de)).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) {r : Fin m} (hr : Odd (de r))
    (pre post : List (G.prod (lineSpace de)).Point) :
    g (pre ++ unitLine de G r :: unitLine de G r :: post) = 0 := by
  have h := hg.2.2 pre post (unitLine de G r) (unitLine de G r)
  rw [show koszulSign StateRing ((G.prod (lineSpace de)).degree (unitLine de G r).1)
      ((G.prod (lineSpace de)).degree (unitLine de G r).1) = -1 from by
    show koszulSign StateRing (de r) (de r) = -1
    rw [koszulSign, Int.negOnePow_odd _ (hr.mul hr)]; simp, neg_one_mul] at h
  have h2 : (2 : ℝ) • g (pre ++ unitLine de G r :: unitLine de G r :: post) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Two odd lines leave no room for three derivatives. -/
theorem apply_three {g : List (G.prod (lineSpace de)).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) {a b : Fin m}
    (hab : ∀ r, r = a ∨ r = b) (hodd : ∀ r, Odd (de r)) (rs : List (Fin m)) (h3 : 3 ≤ rs.length)
    (post : List (G.prod (lineSpace de)).Point) : g (unitLines de G rs ++ post) = 0 := by
  obtain ⟨x, y, z, t, rfl⟩ : ∃ x y z t, rs = x :: y :: z :: t := by
    match rs, h3 with
    | x :: y :: z :: t, _ => exact ⟨x, y, z, t, rfl⟩
  rcases eq_or_ne x y with rfl | hxy
  · exact apply_twice hg (hodd x) [] _
  rcases eq_or_ne y z with rfl | hyz
  · exact apply_twice hg (hodd y) [unitLine de G x] _
  obtain rfl : x = z := by
    rcases hab x with rfl | rfl <;> rcases hab y with rfl | rfl <;> rcases hab z with rfl | rfl <;>
      first | rfl | contradiction
  show g ([] ++ unitLine de G x :: unitLine de G y :: unitLine de G x :: _) = 0
  rw [hg.2.2]
  exact mul_eq_zero_of_right _ (apply_twice hg (hodd x) [unitLine de G y] _)

end Lines

/-- The variables of the glued interval. -/
abbrev smallSpace : GradedSpace.{0} :=
  compositeSpace 0 (interval (gluedPart (∅ : Set Ends) univ)).N Unit c.gaugeData.Res
    (interval (gluedPart (∅ : Set Ends) univ)).aPart c.gaugeData.deg

/-- The map of the lines into the variables of the pair. -/
abbrev lineMap {m : ℕ} (de : Fin m → ℤ) (e : Fin m → Bool × Unit × PairRes → ℝ)
    (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ) :
    GradedMap ((smallSpace c).prod (lineSpace de))
      (compositeSpace 0 (interval (gluedPart (∅ : Set Ends) univ)).N Unit PairRes
        (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg) 0 :=
  fibreMap 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg c.gaugeData.deg de e M

section Value

include hF

/-- The pairing of fewer than two variables is zero. -/
theorem pairing_short (l : List (gluedVariables left right gluing Unit).Point)
    (h : l.length < 2) : F l = 0 := by
  refine PowerSeries.ext fun K => ?_
  rw [map_zero]
  ext e
  exact coeff_pairing hF l K e (Or.inr (Or.inr h))

variable {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × Unit × PairRes → ℝ}
  (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ)
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- A coefficient of the restriction to lines is a sum of those of the pairing. -/
theorem coeff_comap_lines (rs : List (Fin m)) (K : ℕ) (i : ℤ) (h : K ≠ 1 ∨ i ≠ 0) :
    (PowerSeries.coeff K
      (comap (lineMap c de e M) F (unitLines (G := smallSpace c) (de := de) rs))).coeff
        i = 0 := by
  show (PowerSeries.coeff K (List.map F (GradedMap.choices _ _)).sum).coeff i = 0
  rw [map_list_sum, List.map_map]
  generalize GradedMap.choices _ _ = L
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, add_zero]
    exact coeff_pairing hF k K i (by tauto)

omit hF in
/-- The only coordinate in the degree of one. -/
theorem filter_degree {y : Bool × Unit × PairRes} {d : ℤ} (hy : coordinateDegree pairDeg y = d) :
    (Finset.univ.filter fun y' => coordinateDegree pairDeg y' = d).toList = [y] := by
  have : (Finset.univ.filter fun y' => coordinateDegree pairDeg y' = d) = {y} := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => coord_unique (h.trans hy.symm), fun h => h ▸ hy⟩
  rw [this, Finset.toList_singleton]

/-- The restriction to a pair of lines. -/
theorem coeff_comap_pair {a b : Fin m} (ha : de a = 1) (hb : de b = -1) :
    (PowerSeries.coeff 1 (comap (lineMap c de e M) F
        (unitLines (G := smallSpace c) (de := de) [a, b]))).coeff 0 =
      (e a leftCoord : ℂ) * e b rightCoord := by
  have h₁ : coordinateDegree pairDeg leftCoord = de a := by rw [ha]; rfl
  have h₂ : coordinateDegree pairDeg rightCoord = de b := by rw [hb]; rfl
  have hA : ∀ {r : Fin m} {y}, coordinateDegree pairDeg y = de r →
      (lineMap c de e M).apply (unitLine de _ r) = [entry y (e r y)] := fun {r y} h => by
    show (((Finset.univ.filter fun y' => coordinateDegree pairDeg y' = de r).toList).map fun y' =>
      (⟨Sum.inl y', e r y' • LinearMap.id (R := ℝ) (M := ℝ)⟩ :
        Σ j : (gluedVariables left right gluing Unit).Index,
          ℝ →ₗ[ℝ] (gluedVariables left right gluing Unit).space j)).map
        (fun c => (⟨c.1, c.2 1⟩ : (gluedVariables left right gluing Unit).Point)) = _
    rw [filter_degree h]
    refine congrArg (fun v : ℝ =>
      [(⟨Sum.inl y, v⟩ : (gluedVariables left right gluing Unit).Point)])
      (mul_one (e r y))
  have hL : (lineMap c de e M).choices (unitLines (G := smallSpace c) (de := de) [a, b]) =
      [[entry leftCoord (e a leftCoord), entry rightCoord (e b rightCoord)]] := by
    show ((lineMap c de e M).apply (unitLine de _ a)).flatMap (fun y =>
      (((lineMap c de e M).apply (unitLine de _ b)).flatMap fun z => [[z]]).map (y :: ·)) = _
    rw [hA h₁, hA h₂]
    rfl
  refine (congrArg (fun t : StateRing => (PowerSeries.coeff 1 t).coeff 0) ?_).trans
    (coeff_pairing_pair hF (e a leftCoord) (e b rightCoord))
  show (List.map F ((lineMap c de e M).choices _)).sum = _
  rw [hL]
  simp

variable {g : List ((smallSpace c).prod (lineSpace de)).Point → StateRing}
  (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
  (hg : g = mul (exp (-seriesQuadratic de q (smallSpace c)))
    (comap (lineMap c de e M) F))
include hg

/-- The factor on no variables. -/
theorem factor_nil : g [] = 0 := by
  rw [hg, mul_nil, exp_nil, one_mul]
  simp [comap, GradedMap.choices, pairing_short hF [] (by simp)]

/-- The factor on two lines is the restriction. -/
theorem factor_pair (r s : Fin m) :
    g (unitLines de _ [r, s]) =
      comap (lineMap c de e M) F (unitLines (G := smallSpace c) (de := de) [r, s]) := by
  have hX : ∀ l, l.length < 2 → comap (lineMap c de e M) F l = (0 : StateRing) := fun l hl => by
    match l, hl with
    | [], _ => simp [comap, GradedMap.choices, pairing_short hF [] (by simp)]
    | [x], _ =>
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
      refine pairing_short hF k ?_
      simp only [GradedMap.choices, List.mem_flatMap, List.map_cons, List.map_nil,
        List.mem_singleton] at hk
      obtain ⟨_, _, rfl⟩ := hk
      simp
  rw [hg]
  show mul _ _ [unitLine de _ r, unitLine de _ s] = comap _ F [unitLine de _ r, unitLine de _ s]
  simp only [mul, List.map_cons, List.map_nil, splits, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, add_zero, exp_nil]
  rw [hX [] (by simp), hX [_] (by simp), hX [_] (by simp)]
  simp [GradedSpace.listDegree, koszulSign]

omit hF hg
variable {a b : Fin m} (ha : de a = 1) (hb : de b = -1) (hab : ∀ r, r = a ∨ r = b)
  (hgmem : g ∈ formalFunctionals _ StateRing)
include ha hb hab hgmem

/-- Contractions beyond the first vanish. -/
theorem iterate_contraction {j : ℕ} (hj : 2 ≤ j) (K : ℕ)
    (l : List ((smallSpace c).prod (lineSpace de)).Point) :
    PowerSeries.coeff K ((seriesContraction de q _)^[j] g l) = 0 :=
  coeff_iterate_seriesContraction_eq_zero de q _ g K j fun rs hrs => by
    rw [show g (rs.map (fun r => ⟨Sum.inr r, (1 : ℝ)⟩) ++ l) = 0 from
      apply_three hgmem hab (fun r => by rcases hab r with rfl | rfl <;> simp [ha, hb]) rs
        (by omega) l, map_zero]

include hq in
/-- The single contraction is a multiple of the value on the pair. -/
theorem contraction_nil (hsym : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)
    (hdet : q.det ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ t * q a b = -2 ∧
      seriesContraction de q _ g [] = t • g (unitLines de _ [a, b]) := by
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; omega
  have huniv : (Finset.univ : Finset (Fin m)) = {a, b} := by
    ext r; simp [hab r]
  have ho : ∀ r, Odd (de r) := fun r => by rcases hab r with rfl | rfl <;> simp [ha, hb]
  have hself : ∀ r, g (unitLines de _ [r, r]) = 0 := fun r => apply_twice hgmem (ho r) [] []
  have hswap : g (unitLines de _ [b, a]) = -g (unitLines de _ [a, b]) := by
    refine (hgmem.2.2 [] [] (unitLine de _ b) (unitLine de _ a)).trans ?_
    show koszulSign StateRing (de b) (de a) * g (unitLines de _ [a, b]) = _
    rw [ha, hb, koszulSign, Int.negOnePow_odd _ (by decide)]; simp
  have hqaa : q a a = 0 := hq a a (by omega)
  have hqbb : q b b = 0 := hq b b (by omega)
  have hba : q b a = -q a b := by
    rw [hsym b a, ha, hb, koszulSign, Int.negOnePow_odd _ (by decide)]; simp
  have hi := congrFun (congrFun (Matrix.nonsing_inv_mul q (isUnit_iff_ne_zero.2 hdet)) a) a
  have hj := congrFun (congrFun (Matrix.nonsing_inv_mul q (isUnit_iff_ne_zero.2 hdet)) b) b
  rw [Matrix.mul_apply, huniv, Finset.sum_pair hne, hqaa, hba, Matrix.one_apply_eq] at hi
  rw [Matrix.mul_apply, huniv, Finset.sum_pair hne, hqbb, Matrix.one_apply_eq] at hj
  refine ⟨q⁻¹ a b - q⁻¹ b a, fun h => ?_, by linarith, ?_⟩
  · rw [sub_eq_zero] at h
    rw [h] at hi
    linarith
  show (∑ r, ∑ s, q⁻¹ r s • g (unitLines de _ [r, s])) = _
  rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, hself, hself, hswap,
    smul_zero, smul_zero, zero_add, add_zero, smul_neg, sub_smul, sub_eq_add_neg]

end Value

/-- The determinant of a matrix of two lines that are supported on different points. -/
theorem abs_det_pair {X Y : Type} {_ : Fintype X} {_ : DecidableEq X} {u v : X} (huv : u ≠ v)
    (hX : ∀ x, x = u ∨ x = v) {τ : X → Y} (hτ : Function.Injective τ) {p p' : Y}
    (hY : ∀ x, τ x = p ∨ τ x = p') {R : X → Y → ℝ} (hu : R u p' = 0) (hv : R v p = 0) :
    |(Matrix.of fun x y => R x (τ y)).det| = |R u p * R v p'| := by
  let E : Fin 2 ≃ X := Equiv.ofBijective ![u, v] ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h huv | exact absurd h.symm huv,
    fun x => (hX x).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
  rw [← Matrix.det_submatrix_equiv_self E, Matrix.det_fin_two]
  have e0 : E 0 = u := rfl
  have e1 : E 1 = v := rfl
  simp only [Matrix.submatrix_apply, Matrix.of_apply, e0, e1]
  rcases hY u with h | h <;> rcases hY v with h' | h'
  · exact absurd (hτ (h.trans h'.symm)) huv
  · simp [h, h', hu]
  · simp [h, h', hu, hv]
  · exact absurd (hτ (h.trans h'.symm)) huv

/-- The coordinate pairing on the four coordinates. -/
theorem pairing_four (v w : Bool × Unit × PairRes → ℝ) :
    |coordinatePairing 0 pairDeg v w| =
      |v (false, (), leftCoord.2.2) * w leftCoord + v leftCoord * w (false, (), leftCoord.2.2) +
        (v rightCoord * w (true, (), rightCoord.2.2) +
          v (true, (), rightCoord.2.2) * w rightCoord)| := by
  classical
  have hu : ∀ r : PairRes, r = leftCoord.2.2 ∨ r = rightCoord.2.2 := fun r => by
    rcases coord_cases (true, (), r) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      simp only [Prod.mk.injEq] at h <;> simp_all
  simp only [coordinatePairing, Finset.univ_unique, Finset.sum_singleton]
  rw [show (Finset.univ : Finset PairRes) = {leftCoord.2.2, rightCoord.2.2} from
    Finset.ext fun r => by simpa using hu r, Finset.sum_pair (by simp)]
  simp [koszulSign]
  rw [← abs_neg]
  congr 1
  simp only [leftCoord, rightCoord]
  simp only [Fin.mk_zero]
  ring

/-- The Berezinian of a frame is the inverse square of its lines. -/
theorem sqrt_frameBerezinian {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × Unit × PairRes → ℝ}
    {σ : (Bool × Unit × c.gaugeData.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × Unit × PairRes}
    (hdeg : ∀ r y, (coordinateDegree pairDeg y ≠ de r → e r y = 0) ∧
      (coordinateDegree pairDeg y ≠ -1 - de r → f r y = 0))
    (hdual : ∀ r s, coordinatePairing 0 pairDeg (e r) (f s) = if r = s then 1 else 0)
    (hpar : ∀ x, Even (coordinateDegree pairDeg (σ x)) ↔ Even (frameDegree c.gaugeData.deg de x))
    {a b : Fin m} (ha : de a = 1) (hb : de b = -1) (hab : ∀ r, r = a ∨ r = b)
    (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ) :
    Real.sqrt (frameBerezinian c.gaugeData.deg de σ M e f) * |e a leftCoord * e b rightCoord| =
      1 := by
  have := isEmpty_res c
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; omega
  have z := fun r y h => (hdeg r y).1 h
  have z' := fun r y h => (hdeg r y).2 h
  have ea : ∀ y, y ≠ leftCoord → e a y = 0 := fun y h => z a y fun hd =>
    h (coord_unique (hd.trans ha))
  have eb : ∀ y, y ≠ rightCoord → e b y = 0 := fun y h => z b y fun hd =>
    h (coord_unique (hd.trans hb))
  have fa : ∀ y, y ≠ (false, (), leftCoord.2.2) → f a y = 0 := fun y h => z' a y fun hd =>
    h (coord_unique (hd.trans (by rw [ha]; rfl)))
  have fb : ∀ y, y ≠ (true, (), rightCoord.2.2) → f b y = 0 := fun y h => z' b y fun hd =>
    h (coord_unique (hd.trans (by rw [hb]; rfl)))
  have pa := pairing_four (e a) (f a)
  rw [hdual, if_pos rfl, ea (false, (), leftCoord.2.2) (by simp), ea rightCoord (by simp),
    ea (true, (), rightCoord.2.2) (by simp)] at pa
  have pb := pairing_four (e b) (f b)
  rw [hdual, if_pos rfl, eb (false, (), leftCoord.2.2) (by simp), eb leftCoord (by simp),
    eb (true, (), rightCoord.2.2) (by simp)] at pb
  simp only [zero_mul, zero_add, add_zero, abs_one] at pa pb
  have hE : ∀ x : {x // Even (frameDegree (ι := Unit) c.gaugeData.deg de x)},
      x = ⟨Sum.inr (Sum.inr a), by show Even (-1 - de a); rw [ha]; decide⟩ ∨
        x = ⟨Sum.inr (Sum.inr b), by show Even (-1 - de b); rw [hb]; decide⟩ := by
    rintro ⟨x | r | r, hx⟩
    · exact isEmptyElim x.2.2
    · change Even (de r) at hx
      exfalso
      rcases hab r with rfl | rfl <;> simp [ha, hb] at hx
    · exact (hab r).imp (fun h => by subst h; rfl) fun h => by subst h; rfl
  have hO : ∀ x : {x // Odd (frameDegree (ι := Unit) c.gaugeData.deg de x)},
      x = ⟨Sum.inr (Sum.inl a), by show Odd (de a); rw [ha]; decide⟩ ∨
        x = ⟨Sum.inr (Sum.inl b), by show Odd (de b); rw [hb]; decide⟩ := by
    rintro ⟨x | r | r, hx⟩
    · exact isEmptyElim x.2.2
    · exact (hab r).imp (fun h => by subst h; rfl) fun h => by subst h; rfl
    · change Odd (-1 - de r) at hx
      exfalso
      rcases hab r with rfl | rfl <;> simp [ha, hb, Int.odd_iff] at hx
  have hE' : ∀ x : {x // Even (frameDegree (ι := Unit) c.gaugeData.deg de x)},
      σ x.1 = (false, (), leftCoord.2.2) ∨ σ x.1 = (true, (), rightCoord.2.2) := fun x => by
    have h := (hpar x.1).2 x.2
    rcases coord_cases (σ x.1) with ⟨-, hy⟩ | ⟨-, hy⟩ | ⟨hy, -⟩ | ⟨hy, -⟩
    · rw [hy] at h; simp at h
    · rw [hy] at h; simp at h
    · exact Or.inl hy
    · exact Or.inr hy
  have hO' : ∀ x : {x // Odd (frameDegree (ι := Unit) c.gaugeData.deg de x)},
      σ x.1 = leftCoord ∨ σ x.1 = rightCoord := fun x => by
    have h := mt (hpar x.1).1 (Int.not_even_iff_odd.2 x.2)
    rcases coord_cases (σ x.1) with ⟨hy, -⟩ | ⟨hy, -⟩ | ⟨-, hy⟩ | ⟨-, hy⟩
    · exact Or.inl hy
    · exact Or.inr hy
    · rw [hy] at h; exact absurd (by decide) h
    · rw [hy] at h; exact absurd (by decide) h
  rw [frameBerezinian,
    abs_det_pair (X := {x // Even (frameDegree (ι := Unit) c.gaugeData.deg de x)})
      (u := ⟨Sum.inr (Sum.inr a), by show Even (-1 - de a); rw [ha]; decide⟩)
      (v := ⟨Sum.inr (Sum.inr b), by show Even (-1 - de b); rw [hb]; decide⟩)
      (by simpa using hne) hE (τ := fun y => σ y.1) (σ.injective.comp Subtype.val_injective)
      (p := (false, (), leftCoord.2.2)) (p' := (true, (), rightCoord.2.2)) hE'
      (R := fun x y => Sum.elim M (Sum.elim e f) x.1 y) (fa _ (by simp)) (fb _ (by simp)),
    abs_det_pair (X := {x // Odd (frameDegree (ι := Unit) c.gaugeData.deg de x)})
      (u := ⟨Sum.inr (Sum.inl a), by show Odd (de a); rw [ha]; decide⟩)
      (v := ⟨Sum.inr (Sum.inl b), by show Odd (de b); rw [hb]; decide⟩)
      (by simpa using hne) hO (τ := fun y => σ y.1) (σ.injective.comp Subtype.val_injective)
      (p := leftCoord) (p' := rightCoord) hO'
      (R := fun x y => Sum.elim M (Sum.elim e f) x.1 y) (ea _ (by simp)) (eb _ (by simp))]
  simp only [Sum.elim_inr, Sum.elim_inl]
  have h1 : |f a (false, (), leftCoord.2.2) * f b (true, (), rightCoord.2.2)| =
      |e a leftCoord * e b rightCoord|⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← abs_mul, show f a (false, (), leftCoord.2.2) * f b (true, (), rightCoord.2.2) *
      (e a leftCoord * e b rightCoord) = e a leftCoord * f a (false, (), leftCoord.2.2) *
        (e b rightCoord * f b (true, (), rightCoord.2.2)) by ring, abs_mul, ← pa, ← pb, one_mul])
  have h0 : |e a leftCoord * e b rightCoord| ≠ 0 := fun h0 => by
    rw [abs_eq_zero, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · rw [h0] at pa; simp at pa
    · rw [h0] at pb; simp at pb
  rw [h1, div_eq_mul_inv, ← sq, Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _)), inv_mul_cancel₀ h0]

/-- The constant of a fibre integral of the pairing has one inverse power of `ħ`, and its average
at one vertex has one term, with one power, whose product with the constant is a sign. -/
theorem value_of_isFibreIntegral
    {M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ}
    (hF : IsCompositeSeamPairing gluing leftValue rightValue F)
    {Ψ₀ : List (smallSpace c).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
      c.gaugeData.deg M L F Ψ₀ κ) :
    ∃ z : ℂ, z ≠ 0 ∧ κ = HahnSeries.single (-1) z ∧
      (z * (PowerSeries.coeff 1 (Ψ₀ [])).coeff 1) ^ 2 = 1 ∧
      ∀ i ≠ 1, (PowerSeries.coeff 1 (Ψ₀ [])).coeff i = 0 := by
  have := isEmpty_res c
  have hκ := fibreConstant_ne_zero (fun x => isEmptyElim x.2.2) h
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, -, hdual, -, hpar, heven, hq, hdet, hgmem, -, heq, hE,
    rfl⟩ := h
  have hq0 : ∀ r s, de r + de s ≠ 0 → q r s = 0 := fun r s => (hq r s).2
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lines c (fun r y => (hdeg r y).1)
    (fun r s => (hdual r s).2) σ heven hq0 hdet
  have hodd : ∀ r, Odd (de r) := fun r => by rcases hab r with rfl | rfl <;> simp [ha, hb]
  have hg : g = mul (exp (-seriesQuadratic de q (smallSpace c)))
      (comap (lineMap c de e M) F) := by
    rw [heq]; exact (mul_exp_neg_mul_exp hq0 g).symm
  have hm : m = 2 := by
    have hne : a ≠ b := fun h => by rw [h, hb] at ha; omega
    rw [← Fintype.card_fin m, ← Finset.card_univ, show (Finset.univ : Finset (Fin m)) = {a, b} from
      by ext r; simp [hab r], Finset.card_pair hne]
  have : IsEmpty {r // Even (de r)} := ⟨fun r => Int.not_even_iff_odd.2 (hodd r.1) r.2⟩
  refine ⟨gaussianNormalisation de q 1 *
    (Real.sqrt (frameBerezinian c.gaugeData.deg de σ M e f) : ℂ), fun hz => hκ ?_, ?_, ?_⟩
  · rw [gaussianFactor, hz, map_zero]
  · rw [gaussianFactor]
    congr 1
    rw [Fintype.card_eq_zero, Fintype.card_congr (Equiv.subtypeUnivEquiv hodd), Fintype.card_fin,
      hm]
    rfl
  have hN : gaussianNormalisation de q 1 = Complex.I * (|q a b| : ℝ) := by
    have hd : |(q.submatrix (fun r : {r // Odd (de r)} => r.1) (fun r => r.1)).det| =
        q a b ^ 2 := by
      let E : Fin m ≃ {r // Odd (de r)} := (Equiv.subtypeUnivEquiv hodd).symm
      rw [← Matrix.det_submatrix_equiv_self E]
      show |q.det| = _
      subst hm
      rcases hab 0 with h0 | h0 <;> rcases hab 1 with h1 | h1
      · exact absurd (h0.trans h1.symm) (by decide)
      · subst h0 h1
        rw [Matrix.det_fin_two, hq0 0 0 (by omega), zero_mul, zero_sub, abs_neg,
          (hq 1 0).1, ha, hb, koszulSign, Int.negOnePow_odd _ (by decide)]
        simp [sq]
      · subst h0 h1
        rw [Matrix.det_fin_two, hq0 0 0 (by omega), zero_mul, zero_sub, abs_neg,
          (hq 0 1).1, ha, hb, koszulSign, Int.negOnePow_odd _ (by decide)]
        simp [sq]
      · exact absurd (h0.trans h1.symm) (by decide)
    have hcard : Fintype.card {r // Odd (de r)} = 2 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hodd), Fintype.card_fin, hm]
    rw [gaussianNormalisation, hd, Real.sqrt_sq_eq_abs, hcard]
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
      Matrix.det_isEmpty]
  obtain ⟨t, ht, htq, hcon⟩ := contraction_nil c hq0 ha hb hab hgmem (fun r s => (hq r s).1) hdet
  have hsum := (hE [] 1).2
  rw [List.map_nil, finsum_eq_single _ 1 fun j hj => by
    rcases j with _ | _ | j
    · rw [Function.iterate_zero, id_eq, factor_nil c hF M hg, map_zero, mul_zero]
    · exact absurd rfl hj
    · rw [iterate_contraction c ha hb hab hgmem (by omega) 1 [], mul_zero],
    Function.iterate_one, hcon, factor_pair c hF M hg] at hsum
  have key : ∀ (d : ℂ) (P : LaurentPolynomial ℂ) (i : ℤ),
      (AddMonoidAlgebra.single (1 : ℤ) d * P).coeff (1 + i) = d * P.coeff i := fun d P i =>
    AddMonoidAlgebra.coeff_single_mul_add P d 1 i
  rw [hsum]
  have hmono : hbarMonomial ((Complex.I / 2) ^ 1 / ((1 : ℕ).factorial : ℂ)) ((1 : ℕ) : ℤ) =
      AddMonoidAlgebra.single (1 : ℤ) (Complex.I / 2) := by
    rw [hbarMonomial, pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_one,
      ← LaurentPolynomial.single_eq_C_mul_T]
  rw [hmono]
  refine ⟨?_, fun i hi => ?_⟩
  swap
  · rw [show i = 1 + (i - 1) by ring, key, coeff_smul_stateRing,
      coeff_comap_lines c hF M [a, b] 1 (i - 1) (Or.inr (sub_ne_zero.2 hi)), mul_zero, mul_zero]
  have hne : ∀ {r : Fin m} {y}, coordinateDegree pairDeg y = de r → e r y ≠ 0 := fun {r y} hy => by
    obtain ⟨y', hy', h'⟩ := exists_coord (fun r y => (hdeg r y).1) (fun r s => (hdual r s).2) r
    exact coord_unique (hy.trans hy'.symm) ▸ h'
  have hv : (e a leftCoord : ℂ) * e b rightCoord ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.2 (hne (by rw [ha]; rfl)))
    (Complex.ofReal_ne_zero.2 (hne (by rw [hb]; rfl)))
  have key₁ := fun d P => key d P 0
  simp only [add_zero] at key₁
  rw [key₁, coeff_smul_stateRing, coeff_comap_pair c hF M ha hb, hN]
  have hB : Real.sqrt (frameBerezinian c.gaugeData.deg de σ M e f) ^ 2 *
      (e a leftCoord * e b rightCoord) ^ 2 = 1 := by
    rw [← sq_abs (e a leftCoord * e b rightCoord), ← mul_pow,
      sqrt_frameBerezinian c hdeg (fun r s => (hdual r s).2) hpar ha hb hab M, one_pow]
  have hT : |q a b| ^ 2 * t ^ 2 = 4 := by
    rw [sq_abs]; linear_combination (t * q a b - 2) * htq
  have hB' : (Real.sqrt (frameBerezinian c.gaugeData.deg de σ M e f) : ℂ) ^ 2 *
      ((e a leftCoord : ℂ) * e b rightCoord) ^ 2 = 1 := by exact_mod_cast hB
  have hT' : ((|q a b| : ℝ) : ℂ) ^ 2 * (t : ℂ) ^ 2 = 4 := by exact_mod_cast hT
  linear_combination ((Real.sqrt (frameBerezinian c.gaugeData.deg de σ M e f) : ℂ) ^ 2 *
    ((e a leftCoord : ℂ) * e b rightCoord) ^ 2 * ((|q a b| : ℝ) : ℂ) ^ 2 * (t : ℂ) ^ 2 *
      (Complex.I ^ 2 - 1) / 4) * Complex.I_sq +
    ((((|q a b| : ℝ) : ℂ) ^ 2 * (t : ℂ) ^ 2) / 4) * hB' + (1 / 4 : ℂ) * hT'

/-- The pairing has a fibre integral over every Lagrangian `L` of the orthogonal of a compatible
identification on which the form of the seam is nondegenerate. -/
theorem _root_.Supplements.exists_isFibreIntegral_complementPair
    (hF : IsCompositeSeamPairing gluing leftValue rightValue F) {b₁ b₂ b Φ}
    (hb₁ : IsResidualPairing (interval (∅ : Set Ends)) b₁)
    (hb₂ : IsResidualPairing (interval (univ : Set Ends)) b₂)
    (hb : IsResidualPairing (interval (gluedPart (∅ : Set Ends) univ)) b)
    (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ)
    {L : ∀ g, Submodule ℝ (PairResidual (interval (∅ : Set Ends)) (interval (univ : Set Ends)) g)}
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hLnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h,
      seamForm gluing IntervalModel.gauge IntervalPropagator.gaugeA g h v w = 0) → v = 0) :
    ∃ Ψ₀ κ, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
      c.gaugeData.deg (identificationMatrix left right c Unit Φ)
        (⨆ (i : Unit) (g : ℤ), (L g).map (componentCoordinates b₁ b₂ i g)) F Ψ₀ κ := by
  obtain ⟨m, de, e, f, q, hspanL, hdeg, horth, hdual, hspan, hq, hdet, hqs⟩ :=
    Supplements.exists_frame_of_isLagrangianIn gluing left right c Unit hb₁ hb₂ hb hΦ hL hLnd
  obtain ⟨σ, hpar, heven⟩ :=
    GluedState.exists_matching_seamFrame gluing hb₁ hb₂ hb hΦ hdeg horth hdual hspan hdet hqs
  have hq0 : ∀ r s, de r + de s ≠ 0 → q r s = 0 := fun r s => (hq r s).2
  obtain ⟨a, b', ha, hb', hab⟩ := exists_lines c (fun r y => (hdeg r y).1)
    (fun r s => (hdual r s).2) σ heven hq0 hdet
  set g := mul (exp (-seriesQuadratic de q (smallSpace c)))
    (comap (fibreMap 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg c.gaugeData.deg
      de e (identificationMatrix left right c Unit Φ)) F) with hg
  have hgmem : g ∈ formalFunctionals _ StateRing :=
    mul_mem (exp_mem (Submodule.neg_mem _ (seriesQuadratic_mem fun r s => (hq r s).1)))
      (comap_mem _ hF.1)
  refine ⟨fun l => PowerSeries.mk fun K => ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q _)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)),
    _, m, de, e, f, σ, q, g, hspanL, hdeg, horth, hdual, hspan, hpar, heven, hq, hdet, hgmem,
    fun r s => ?_, ?_, fun l K => ⟨(Set.finite_Iio 2).subset fun j hj => ?_,
      PowerSeries.coeff_mk _ _⟩, rfl⟩
  · rw [show g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩] = _ from factor_pair c hF _ hg r s]
    ext i
    exact coeff_comap_lines c hF _ [r, s] 0 i (Or.inl zero_ne_one)
  · rw [hg, ← mul_assoc', ← exp_add (twist_seriesQuadratic de _ q hq0)
      (twist_neg_seriesQuadratic hq0), add_neg_cancel, exp_zero', one_mul']
  · by_contra h
    exact hj (iterate_contraction c ha hb' hab hgmem
      (by simp only [Set.mem_Iio, not_lt] at h; exact h) K _)

/-- The pairing has a fibre integral along a compatible identification. -/
theorem exists_isFibreIntegral (hF : IsCompositeSeamPairing gluing leftValue rightValue F) :
    ∃ b₁ b₂ b Φ, IsResidualPairing (interval (∅ : Set Ends)) b₁ ∧
      IsResidualPairing (interval (univ : Set Ends)) b₂ ∧
      IsResidualPairing (interval (gluedPart (∅ : Set Ends) univ)) b ∧
      IsCompatibleIdentification gluing b₁ b₂ b Φ ∧
      ∃ Ψ₀ κ L, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
        c.gaugeData.deg (identificationMatrix left right c Unit Φ) L F Ψ₀ κ := by
  have hb := fun P : PolarisedManifold 0 => isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := gluing.exists_compatibleIdentification (hb _) (hb _) (hb _)
  obtain ⟨D, hD, -⟩ := gluing.exists_unique_seamDifferential (hb _) (hb _) IntervalModel.gauge
    IntervalPropagator.gaugeA
  obtain ⟨L, hL, hLnd⟩ := gluing.exists_seamLagrangian IntervalModel.gauge IntervalPropagator.gaugeA
    (hb _) (hb _) (hb _) hD hΦ
  obtain ⟨Ψ₀, κ, h⟩ := Supplements.exists_isFibreIntegral_complementPair c hF (hb _) (hb _) (hb _)
    hΦ hL hLnd
  exact ⟨_, _, _, Φ, hb _, hb _, hb _, hΦ, Ψ₀, κ, _, h⟩

/-- Some fibre integral of a pairing of the two functionals has a non-zero term. -/
theorem exists_value :
    ∃ (gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))) (c : ResidualBases gf),
      ∃ b₁ b₂ b Φ, IsResidualPairing (interval (∅ : Set Ends)) b₁ ∧
        IsResidualPairing (interval (univ : Set Ends)) b₂ ∧
        IsResidualPairing (interval (gluedPart (∅ : Set Ends) univ)) b ∧
        IsCompatibleIdentification gluing b₁ b₂ b Φ ∧
        ∃ F Ψ₀ z, IsCompositeSeamPairing gluing leftValue rightValue F ∧
          (∃ L, IsFibreIntegral 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
            c.gaugeData.deg (identificationMatrix left right c Unit Φ) L F Ψ₀
            (HahnSeries.single (-1) z)) ∧
          z ≠ 0 ∧ (z * (PowerSeries.coeff 1 (Ψ₀ [])).coeff 1) ^ 2 = 1 ∧
          ∀ i ≠ 1, (PowerSeries.coeff 1 (Ψ₀ [])).coeff i = 0 := by
  obtain ⟨gf⟩ : Nonempty (GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))) :=
    nonempty_gaugeFixing _
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨F, hF⟩ := exists_pairing
  obtain ⟨b₁, b₂, b, Φ, h₁, h₂, h₃, h₄, Ψ₀, κ, h⟩ := exists_isFibreIntegral c hF
  obtain ⟨z, hz, rfl, hv⟩ := value_of_isFibreIntegral c hF h
  exact ⟨gf, c, b₁, b₂, b, Φ, h₁, h₂, h₃, h₄, F, Ψ₀, z, hF, h, hz, hv⟩

end QuantisationTheory.BVBFV.SegmentGluing.ComplementPair

end
