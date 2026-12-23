/-
A residual coordinate as a factor.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Transform
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleMasterEquation
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualFactor

/-!
# Multiplying by a residual coordinate

The product with a residual coordinate and the derivative along one are graded commuting up to
the value of the coordinate.  Both pass `Ω` up to the sign of their degree, and the Laplacian
turns the product with a coordinate into the derivative along the conjugate one.

## Main definitions

* `QuantisationTheory.BVBFV.coordinateFactor`: a coordinate as a functional.

## Main results

* `QuantisationTheory.BVBFV.insertion_mul_coordinateFactor`
* `QuantisationTheory.BVBFV.masterOperator_mul_coordinateFactor`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Collapse

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {p : W.Point → Prop}

/-- **An odd collapsing field passes a homogeneous functional of the unmarked entries with its
sign.** -/
theorem collapseField_mul_of_hasDegree {κ : List W.Point → List (R × List W.Point)}
    (hκ : ∀ S, ∀ c ∈ κ S, c.2 = [] ∨ ∃ y, p y ∧ c.2 = [y]) {E F : List W.Point → R}
    (hE : ∀ l, (∃ x ∈ l, p x) → E l = 0) {d : ℤ} (hd : HasDegree d E) (hF : IsOddKernel κ F)
    (l : List W.Point) :
    collapseField κ (mul E F) l = koszulSign R (-1) d * mul E (collapseField κ F) l := by
  have hins : ∀ S T, (listKernelValue (κ S) fun m => mul E F (m ++ T)) =
      splitSum (fun A B => koszulSign R (W.listDegree S - 1) d *
        (E A * listKernelValue (κ S) fun m => F (m ++ B))) T := by
    intro S T
    simp only [← listKernelValue_const_mul, ← listKernelValue_splitSum]
    refine listKernelValue_congr fun c hc => ?_
    rcases hκ S c hc with h | ⟨y, hy, h⟩ <;> rw [h]
    · show splitSum (fun A B => E A * F B) T = _
      refine splitSum_congr fun A B _ => ?_
      rcases (hF S c hc).2 with h' | h'
      · rw [h] at h'
        rw [← h', show W.listDegree ([] : List W.Point) = 0 by simp [GradedSpace.listDegree],
          koszulSign_zero_left, one_mul]
        rfl
      · have h0 := h' [] B
        rw [h] at h0
        simp only [List.nil_append] at h0 ⊢
        rw [h0, mul_zero, mul_zero]
    · show splitSum (fun A B => E A * F B) (y :: T) = _
      rw [splitSum_cons]
      simp only [hE _ ⟨y, List.mem_cons_self, hy⟩, zero_mul]
      rw [show splitSum (fun _ _ : List W.Point => (0 : R)) T = 0 by simp [splitSum], zero_add]
      refine splitSum_congr fun A B _ => ?_
      show koszulSign R (W.degree y.1) (W.listDegree A) * (E A * F (y :: B)) = _ * (E A * F (y :: B))
      by_cases hA : W.listDegree A = d
      swap; · simp [hd A hA]
      rcases (hF S c hc).2 with h' | h'
      · rw [h, listDegree_cons] at h'
        simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, add_zero] at h'
        rw [hA, h']
        rfl
      · have h0 := h' [] B
        rw [h] at h0
        simp only [List.nil_append, List.singleton_append] at h0
        rw [h0, mul_zero, mul_zero, mul_zero]
  calc collapseField κ (mul E F) l
      = tripleSum (fun S A B => koszulSign R (W.listDegree S - 1) d *
          (E A * listKernelValue (κ S) fun m => F (m ++ B))) l :=
        splitSum_congr fun S T _ => hins S T
    _ = tripleSum (fun A S B => koszulSign R (-1) d *
          (E A * listKernelValue (κ S) fun m => F (m ++ B))) l := by
        rw [splitSum_swap]
        refine splitSum_congr fun A T _ => splitSum_congr fun S B _ => ?_
        by_cases hA : W.listDegree A = d
        swap; · simp [hd A hA]
        dsimp only
        rw [hA, koszulSign_comm d, ← mul_assoc, ← koszulSign_add_left]
        refine congrArg (· * _) ?_
        simp only [koszulSign]
        congr 2
        rw [Int.negOnePow_eq_iff]
        exact ⟨W.listDegree S * d, by ring⟩
    _ = koszulSign R (-1) d * mul E (collapseField κ F) l := by
        simp only [tripleSum, splitSum_const_mul]
        rfl

end Collapse

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- A residual coordinate as a functional. -/
def coordinateFactor (G : GaugeData n M N) (y : Bool × ι × G.Res) :
    List (G.variables ι).Point → StateRing
  | [⟨Sum.inl z, v⟩] => if z = y then algebraMap ℝ StateRing v else 0
  | _ => 0

theorem coordinateFactor_eq_zero {y : Bool × ι × G.Res} {l : List (G.variables ι).Point}
    (h : ∀ (v : ℝ), l ≠ [⟨Sum.inl y, v⟩]) : coordinateFactor G y l = 0 := by
  match l with
  | [] => rfl
  | [⟨Sum.inl z, v⟩] =>
    refine if_neg fun hz => ?_
    subst hz
    exact h v rfl
  | [⟨Sum.inr _, _⟩] => rfl
  | ⟨Sum.inl _, _⟩ :: _ :: _ => rfl
  | ⟨Sum.inr _, _⟩ :: _ :: _ => rfl

theorem isResidualOnly_coordinateFactor (y : Bool × ι × G.Res) :
    IsResidualOnly G (coordinateFactor G y) := fun l ⟨x, hx, hb⟩ =>
  coordinateFactor_eq_zero fun v hl => by
    subst hl
    obtain rfl := List.mem_singleton.1 hx
    exact hb rfl

theorem hasDegree_coordinateFactor (y : Bool × ι × G.Res) :
    HasDegree ((G.variables ι).degree (Sum.inl y)) (coordinateFactor G y) := fun l hl =>
  coordinateFactor_eq_zero fun v h => hl (by
    subst h
    simp [GradedSpace.listDegree])

theorem coordinateFactor_mem (y : Bool × ι × G.Res) :
    coordinateFactor G y ∈ formalFunctionals (G.variables ι) StateRing := by
  have h2 : ∀ {pre post : List (G.variables ι).Point} {x : (G.variables ι).Point},
      pre ≠ [] ∨ post ≠ [] → coordinateFactor G y (pre ++ x :: post) = 0 := by
    intro pre post x h
    refine coordinateFactor_eq_zero fun v he => ?_
    have := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    rcases h with h | h <;> · have := List.length_pos_iff.2 h; omega
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x z => ?_⟩
  · by_cases h : pre ≠ [] ∨ post ≠ []
    · simp [h2 h]
    obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] := by simpa [not_or] using h
    rcases i with z | a
    · simp only [List.nil_append, coordinateFactor]
      split_ifs
      · exact map_add (algebraMap ℝ StateRing) (show ℝ from v) v'
      · simp
    · simp [coordinateFactor]
  · by_cases h : pre ≠ [] ∨ post ≠ []
    · simp [h2 h]
    obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] := by simpa [not_or] using h
    rcases i with z | b
    · simp only [List.nil_append, coordinateFactor]
      split_ifs
      · exact (map_mul (algebraMap ℝ StateRing) a (show ℝ from v)).trans (Algebra.smul_def _ _).symm
      · simp
    · simp [coordinateFactor]
  · have h0 : ∀ a b : (G.variables ι).Point,
        coordinateFactor G y (pre ++ a :: b :: post) = 0 := fun a b =>
      coordinateFactor_eq_zero fun v he => by
        have := congrArg List.length he
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
    rw [h0, h0, mul_zero]

/-- **A derivative past a coordinate.** -/
theorem insertion_mul_coordinateFactor (y : Bool × ι × G.Res) (x : (G.variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    insertion x (mul (coordinateFactor G y) F) = coordinateFactor G y [x] • F +
      koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree (Sum.inl y)) •
        mul (coordinateFactor G y) (insertion x F) := by
  have h1 : insertion x (coordinateFactor G y) = coordinateFactor G y [x] • one := by
    funext l
    rcases l with _ | ⟨z, l⟩
    · simp [insertion, one]
    · simp [insertion, one, coordinateFactor_eq_zero (y := y) (l := x :: z :: l) fun v => by simp]
  funext l
  show mul (coordinateFactor G y) F (x :: l) = _
  rw [mul_cons, h1, twist_of_hasDegree (hasDegree_coordinateFactor y), BVBFV.smul_mul',
    BVBFV.smul_mul', one_mul']
  rfl

/-- The value of a coordinate on a residual point. -/
theorem coordinateFactor_residualPoint (y : Bool × ι × G.Res) (b : Bool) (i : ι) (r : G.Res) :
    coordinateFactor G y [residualPoint G b i r] = if (b, i, r) = y then 1 else 0 := by
  show (if (b, i, r) = y then algebraMap ℝ StateRing (1 : ℝ) else 0) = _
  rw [map_one]

variable [Fintype ι]

/-- The Laplacian as a sum of double derivatives. -/
theorem residualLaplacian_eq_sum (F : List (G.variables ι).Point → StateRing) :
    residualLaplacian G F = ∑ p : ι × G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg p.2 : ℤ))) •
        insertion (residualPoint G true p.1 p.2) (insertion (residualPoint G false p.1 p.2) F) := by
  funext l
  simp only [residualLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, insertion,
    Fintype.sum_prod_type]

/-- **The Laplacian past a coordinate** leaves the derivative along the conjugate one. -/
theorem residualLaplacian_mul_coordinateFactor (y : Bool × ι × G.Res)
    (F : List (G.variables ι).Point → StateRing) :
    residualLaplacian G (mul (coordinateFactor G y) F) =
      koszulSign StateRing (-1) ((G.variables ι).degree (Sum.inl y)) •
        mul (coordinateFactor G y) (residualLaplacian G F) +
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg y.2.2 : ℤ))) •
        insertion (residualPoint G (!y.1) y.2.1 y.2.2) F := by
  obtain ⟨b, j, u⟩ := y
  set d := (G.variables ι).degree (Sum.inl (b, j, u))
  let s : ι × G.Res → StateRing := fun p =>
    koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg p.2 : ℤ)))
  have hterm : ∀ p : ι × G.Res,
      insertion (residualPoint G true p.1 p.2) (insertion (residualPoint G false p.1 p.2)
          (mul (coordinateFactor G (b, j, u)) F)) =
        koszulSign StateRing (-1) d • mul (coordinateFactor G (b, j, u))
            (insertion (residualPoint G true p.1 p.2)
              (insertion (residualPoint G false p.1 p.2) F)) +
          (if p = (j, u) then (1 : StateRing) else 0) •
            insertion (residualPoint G (!b) j u) F := by
    intro p
    obtain ⟨i, r⟩ := p
    set df := (G.variables ι).degree (residualPoint G false i r).1
    set dt := (G.variables ι).degree (residualPoint G true i r).1
    have hsum : dt + df = -1 := by rw [add_comm]; exact degree_residualPoint_add i r
    have hlin : ∀ (c : StateRing) (A B : List (G.variables ι).Point → StateRing)
        (x : (G.variables ι).Point),
        insertion x (c • A + B) = c • insertion x A + insertion x B := fun _ _ _ _ => rfl
    have hlin' : ∀ (c : StateRing) (A : List (G.variables ι).Point → StateRing)
        (x : (G.variables ι).Point), insertion x (c • A) = c • insertion x A := fun _ _ _ => rfl
    rw [insertion_mul_coordinateFactor, hlin, hlin', insertion_mul_coordinateFactor,
      coordinateFactor_residualPoint, coordinateFactor_residualPoint, smul_add, smul_smul,
      smul_smul, ← koszulSign_add_left, add_comm df dt, hsum]
    simp only [Prod.mk.injEq]
    by_cases h : i = j ∧ r = u
    · obtain ⟨rfl, rfl⟩ := h
      have hev : koszulSign StateRing df dt = 1 := by
        rw [koszulSign, Int.negOnePow_even]
        · simp
        · show Even (((G.deg r : ℤ) - 2) * (1 - (G.deg r : ℤ)))
          rw [show ((G.deg r : ℤ) - 2) * (1 - (G.deg r : ℤ)) =
            -(((G.deg r : ℤ) - 2) * ((G.deg r : ℤ) - 2 + 1)) by ring, even_neg]
          exact Int.even_mul_succ_self _
      cases b
      · simp [d, add_comm]
      · have hev' : koszulSign StateRing df d = 1 := hev
        simp [d, add_comm]
        erw [hev', one_smul]
        abel
    · simp [h, d]
  rw [residualLaplacian_eq_sum, residualLaplacian_eq_sum, mul_finset_sum', Finset.smul_sum]
  simp only [hterm, smul_add, Finset.sum_add_distrib, mul_smul']
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => smul_comm _ _ _) ?_
  rw [Finset.sum_eq_single (j, u) (fun p _ hp => by simp [hp])
    fun h => absurd (Finset.mem_univ _) h]
  simp

variable [T2Space N] [CompactSpace N]

omit [Fintype ι] in
/-- **`Ω` passes a coordinate with its sign.** -/
theorem boundaryOperator_mul_coordinateFactor (V : Interaction n M ι) (hA : IsClopen G.aPart)
    (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N) (y : Bool × ι × G.Res)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    boundaryOperator V G oN (mul (coordinateFactor G y) F) =
      koszulSign StateRing (-1) ((G.variables ι).degree (Sum.inl y)) •
        mul (coordinateFactor G y) (boundaryOperator V G oN F) := by
  funext l
  refine PowerSeries.ext fun K => ?_
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  set d := (G.variables ι).degree (Sum.inl y)
  have hE := isResidualOnly_coordinateFactor (G := G) y
  have hpos : ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 ≠ none →
      ∀ z ∈ D.apply x, CompositeIndex.block? z.1 ≠ none := by
    intro x hx z hz
    obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · exact absurd rfl hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      obtain rfl := List.mem_singleton.1 he
      exact Option.some_ne_none _
  have hneg : ∀ x : (G.variables ι).Point, ¬CompositeIndex.block? x.1 ≠ none → D.apply x = [] := by
    intro x hx
    obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · rfl
    · exact absurd (Option.some_ne_none _) hx
  have hκ : ∀ S, ∀ e ∈ operatorKernel V G oN K S, e.2 = [] ∨
      ∃ z, CompositeIndex.block? (z : (G.variables ι).Point).1 ≠ none ∧ e.2 = [z] := by
    intro S e he
    rcases shape_of_mem_operatorKernel V G oN K he with h | ⟨inA, J, q, α, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨wordPoint inA J q α, by simp [CompositeIndex.block?], h⟩
  have hagree := agreeUpTo_boundaryOperator G hA V hn oN K
  rw [hagree (mul (coordinateFactor G y) F) l K le_rfl]
  refine Eq.trans ?_ ((agreeUpTo_mul (coordinateFactor G y) (hagree F) l).mul_left
    (koszulSign StateRing (-1) d) K le_rfl).symm
  refine congrArg (PowerSeries.coeff K) ?_
  rw [derivation_mul, show derivation D (coordinateFactor G y) = 0 from
      funext (derivation_eq_zero_of_marked D hpos hneg hE), zero_mul', zero_add,
    twist_of_hasDegree (hasDegree_coordinateFactor y), BVBFV.smul_mul',
    collapseField_mul_of_hasDegree hκ hE (hasDegree_coordinateFactor y)
      (isOddKernel_operatorKernel V G hn oN K hF),
    show (fun m => c * derivation D F m + collapseField (operatorKernel V G oN K) F m) =
      c • derivation D F + collapseField (operatorKernel V G oN K) F from rfl,
    mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **The master operator past a coordinate.** -/
theorem masterOperator_mul_coordinateFactor (V : Interaction n M ι)
    (hA : IsClopen G.aPart) (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N)
    (y : Bool × ι × G.Res) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    masterOperator V G oN (mul (coordinateFactor G y) F) =
      koszulSign StateRing (-1) ((G.variables ι).degree (Sum.inl y)) •
        mul (coordinateFactor G y) (masterOperator V G oN F) +
      (constantCoefficient 1 2 * koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg y.2.2 : ℤ)))) •
        insertion (residualPoint G (!y.1) y.2.1 y.2.2) F := by
  have e : ∀ X, masterOperator V G oN X =
      constantCoefficient 1 2 • residualLaplacian G X + boundaryOperator V G oN X := fun _ => rfl
  rw [e, e, residualLaplacian_mul_coordinateFactor,
    boundaryOperator_mul_coordinateFactor V hA hn oN y hF, mul_add', mul_smul']
  simp only [smul_add, smul_smul]
  rw [mul_comm (constantCoefficient 1 2)]
  abel

end QuantisationTheory.BVBFV
