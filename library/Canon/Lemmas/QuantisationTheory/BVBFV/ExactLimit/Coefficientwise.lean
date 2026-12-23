/-
Equations between formal functionals that hold up to coefficientwise limits.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.FiniteRows

/-!
# Coefficientwise limits of values of operators on functionals

A family of linear expressions in a functional, each coefficient of which uses finitely many
coefficients of the functional, has a closed image: if functionals with powers of `ħ` in a given
window solve the equations with right sides converging coefficientwise, some functional with that
window solves them with the limit as right side.

The class of such expressions contains the evaluations and is closed under sums and products with
constants.

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Topology
open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coefficient of `λ ^ K ħ ^ e` of a series. -/
def seriesCoefficient (K : ℕ) (e : ℤ) (a : StateRing) : ℂ := (PowerSeries.coeff K a).coeff e

/-- The coefficient is linear. -/
theorem isLinearMap_seriesCoefficient (K : ℕ) (e : ℤ) :
    IsLinearMap ℂ (seriesCoefficient K e) :=
  ⟨fun a b => by simp [seriesCoefficient], fun c a => by simp [seriesCoefficient]⟩

/-- Series with the same coefficients are equal. -/
theorem ext_seriesCoefficient {a b : StateRing}
    (h : ∀ K e, seriesCoefficient K e a = seriesCoefficient K e b) : a = b :=
  PowerSeries.ext fun K => LaurentPolynomial.ext fun e => h K e

variable {P : Type*}

/-- An expression linear in a functional, each coefficient of which uses finitely many
coefficients of the functional. -/
def IsFiniteLinear (L : (List P → StateRing) → StateRing) : Prop :=
  IsLinearMap ℂ L ∧ ∀ (K : ℕ) (e : ℤ), ∃ s : Finset (List P × ℕ × ℤ), ∀ F : List P → StateRing,
    (∀ p ∈ s, seriesCoefficient p.2.1 p.2.2 (F p.1) = 0) → seriesCoefficient K e (L F) = 0

namespace IsFiniteLinear

variable {L L' : (List P → StateRing) → StateRing}

/-- The evaluation at a list. -/
theorem eval (l : List P) : IsFiniteLinear (P := P) (Function.eval l) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun K e =>
    ⟨{(l, K, e)}, fun _ h => h (l, K, e) (Finset.mem_singleton_self _)⟩⟩

/-- The zero expression. -/
theorem zero : IsFiniteLinear (P := P) fun _ => (0 : StateRing) :=
  ⟨⟨fun _ _ => (add_zero 0).symm, fun c _ => (smul_zero c).symm⟩,
    fun K e => ⟨∅, fun _ _ => by simp [seriesCoefficient]⟩⟩

/-- The sum of two expressions. -/
theorem add (hL : IsFiniteLinear L) (hL' : IsFiniteLinear L') :
    IsFiniteLinear fun F => L F + L' F := by
  classical
  refine ⟨⟨fun F F' => ?_, fun c F => ?_⟩, fun K e => ?_⟩
  · rw [hL.1.map_add, hL'.1.map_add]; abel
  · rw [hL.1.map_smul, hL'.1.map_smul, smul_add]
  · obtain ⟨s, hs⟩ := hL.2 K e
    obtain ⟨s', hs'⟩ := hL'.2 K e
    refine ⟨s ∪ s', fun F h => ?_⟩
    rw [(isLinearMap_seriesCoefficient K e).map_add,
      hs F fun p hp => h p (Finset.mem_union_left _ hp),
      hs' F fun p hp => h p (Finset.mem_union_right _ hp), add_zero]

/-- A finite sum of expressions. -/
theorem sum {α : Type*} (s : Finset α) {L : α → (List P → StateRing) → StateRing}
    (hL : ∀ a ∈ s, IsFiniteLinear (L a)) : IsFiniteLinear fun F => ∑ a ∈ s, L a F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hL b (Finset.mem_insert_of_mem hb))

/-- The sum over a list of expressions. -/
theorem listSum {α : Type*} (s : List α) {L : α → (List P → StateRing) → StateRing}
    (hL : ∀ a ∈ s, IsFiniteLinear (L a)) : IsFiniteLinear fun F => (s.map fun a => L a F).sum := by
  induction s with
  | nil => simpa using zero
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL a List.mem_cons_self).add (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

/-- The product of an expression with a constant series. -/
theorem constMul (a : StateRing) (hL : IsFiniteLinear L) : IsFiniteLinear fun F => a * L F := by
  classical
  refine ⟨⟨fun F F' => ?_, fun c F => ?_⟩, fun K e => ?_⟩
  · rw [hL.1.map_add, mul_add]
  · rw [hL.1.map_smul, mul_smul_comm]
  · choose s hs using hL.2
    refine ⟨(Finset.antidiagonal K).biUnion fun p =>
      (PowerSeries.coeff p.1 a).coeff.support.biUnion fun d => s p.2 (e - d),
      fun F h => ?_⟩
    simp only [seriesCoefficient, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    refine Finset.sum_eq_zero fun d hd => ?_
    dsimp only
    rw [neg_add_eq_sub, show (PowerSeries.coeff p.2 (L F)).coeff (e - d) = 0 from
      hs p.2 (e - d) F fun q hq => h q (Finset.mem_biUnion.2
        ⟨p, hp, Finset.mem_biUnion.2 ⟨d, hd, hq⟩⟩), mul_zero]

/-- The difference of two expressions. -/
theorem sub (hL : IsFiniteLinear L) (hL' : IsFiniteLinear L') :
    IsFiniteLinear fun F => L F - L' F := by
  simpa [sub_eq_add_neg] using hL.add (hL'.constMul (-1))

/-- A real multiple of an expression. -/
theorem realSMul (c : ℝ) (hL : IsFiniteLinear L) : IsFiniteLinear fun F => c • L F := by
  simpa [Algebra.smul_def] using hL.constMul (algebraMap ℝ StateRing c)

/-- A series whose `K`th coefficient is a sum of coefficients of finitely many expressions. -/
theorem mkSum {L : ℕ → (List P → StateRing) → StateRing} (hL : ∀ k, IsFiniteLinear (L k))
    (s : ℕ → Finset ℕ) (d : ℕ → ℕ → ℕ) :
    IsFiniteLinear fun F => PowerSeries.mk fun K =>
      ∑ k ∈ s K, PowerSeries.coeff (d K k) (L k F) := by
  classical
  refine ⟨⟨fun F F' => ?_, fun c F => ?_⟩, fun K e => ?_⟩
  · ext K : 1
    simp [(hL _).1.map_add, Finset.sum_add_distrib]
  · ext K : 1
    simp [(hL _).1.map_smul, Finset.smul_sum]
  · choose t ht using fun k => (hL k).2 (d K k) e
    refine ⟨(s K).biUnion t, fun F h => ?_⟩
    simp only [seriesCoefficient, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk => ht k F fun q hq => h q (Finset.mem_biUnion.2 ⟨k, hk, hq⟩)

end IsFiniteLinear

/-- The functional with the coefficients `x` in the window `w` and zero outside it. -/
def ofWindow (w : List P → ℕ → Finset ℤ) (x : List P × ℕ × ℤ → ℂ) : List P → StateRing :=
  fun l => PowerSeries.mk fun K => ∑ e ∈ w l K, hbarMonomial (x (l, K, e)) e

/-- The coefficients of a functional made from a window. -/
theorem seriesCoefficient_ofWindow (w : List P → ℕ → Finset ℤ) (x : List P × ℕ × ℤ → ℂ)
    (l : List P) (K : ℕ) (e : ℤ) :
    seriesCoefficient K e (ofWindow w x l) = if e ∈ w l K then x (l, K, e) else 0 := by
  classical
  simp only [seriesCoefficient, ofWindow, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

/-- A functional has its powers of `ħ` in the window `w`. -/
def HasWindow (w : List P → ℕ → Finset ℤ) (F : List P → StateRing) : Prop :=
  ∀ l K e, e ∉ w l K → seriesCoefficient K e (F l) = 0

/-- On the coefficients in a window finitely linear expressions are a linear map of families,
each entry of whose value uses finitely many entries of the argument. -/
theorem exists_windowMap {Ω : Type*} (w : List P → ℕ → Finset ℤ)
    {L : Ω → (List P → StateRing) → StateRing} (hL : ∀ o, IsFiniteLinear (L o)) :
    ∃ T : (List P × ℕ × ℤ → ℂ) →ₗ[ℂ] (Ω × ℕ × ℤ → ℂ),
      (∀ i, ∃ s : Finset (List P × ℕ × ℤ), ∀ x, (∀ j ∈ s, x j = 0) → T x i = 0) ∧
      (∀ x i, T x i = seriesCoefficient i.2.1 i.2.2 (L i.1 (ofWindow w x))) := by
  classical
  have hadd : ∀ x x', ofWindow w (x + x') = ofWindow w x + ofWindow w x' := fun x x' =>
    funext fun l => ext_seriesCoefficient fun K e => by
      rw [Pi.add_apply, (isLinearMap_seriesCoefficient K e).map_add]
      simp only [seriesCoefficient_ofWindow, Pi.add_apply]
      split_ifs <;> simp
  have hsmul : ∀ (c : ℂ) x, ofWindow w (c • x) = c • ofWindow w x := fun c x =>
    funext fun l => ext_seriesCoefficient fun K e => by
      rw [Pi.smul_apply, (isLinearMap_seriesCoefficient K e).map_smul]
      simp only [seriesCoefficient_ofWindow, Pi.smul_apply]
      split_ifs <;> simp
  let T : (List P × ℕ × ℤ → ℂ) →ₗ[ℂ] (Ω × ℕ × ℤ → ℂ) :=
    { toFun := fun x i => seriesCoefficient i.2.1 i.2.2 (L i.1 (ofWindow w x))
      map_add' := fun x x' => funext fun i => by
        simp only [Pi.add_apply, hadd, (hL i.1).1.map_add,
          (isLinearMap_seriesCoefficient i.2.1 i.2.2).map_add]
      map_smul' := fun c x => funext fun i => by
        simp only [Pi.smul_apply, RingHom.id_apply, hsmul, (hL i.1).1.map_smul,
          (isLinearMap_seriesCoefficient i.2.1 i.2.2).map_smul] }
  have hT : ∀ i, ∃ s : Finset (List P × ℕ × ℤ), ∀ x, (∀ j ∈ s, x j = 0) → T x i = 0 := by
    intro i
    obtain ⟨s, hs⟩ := (hL i.1).2 i.2.1 i.2.2
    refine ⟨s, fun x hx => hs _ fun p hp => ?_⟩
    rw [seriesCoefficient_ofWindow]
    split_ifs with h
    exacts [hx p hp, rfl]
  exact ⟨T, hT, fun _ _ => rfl⟩

/-- A functional with its powers of `ħ` in a window is made from its coefficients. -/
theorem ofWindow_seriesCoefficient {w : List P → ℕ → Finset ℤ} {F : List P → StateRing}
    (hF : HasWindow w F) : ofWindow w (fun p => seriesCoefficient p.2.1 p.2.2 (F p.1)) = F :=
  funext fun l => ext_seriesCoefficient fun K e => by
    rw [seriesCoefficient_ofWindow]
    split_ifs with h
    exacts [rfl, (hF l K e h).symm]

/-- **Values of finite linear expressions are closed under coefficientwise limits**, among the
functionals with powers of `ħ` in a given window. -/
theorem exists_hasWindow_eq_of_tendsto {Ω : Type*} (w : List P → ℕ → Finset ℤ)
    {L : Ω → (List P → StateRing) → StateRing} (hL : ∀ o, IsFiniteLinear (L o)) {α : Type*}
    {f : Filter α} [f.NeBot] {F : α → List P → StateRing} (hF : ∀ a, HasWindow w (F a))
    {y : Ω → StateRing}
    (h : ∀ o K e, Tendsto (fun a => seriesCoefficient K e (L o (F a))) f
      (𝓝 (seriesCoefficient K e (y o)))) :
    ∃ G : List P → StateRing, HasWindow w G ∧ ∀ o, L o G = y o := by
  classical
  obtain ⟨T, hT, hTx⟩ := exists_windowMap w hL
  obtain ⟨x, hx⟩ := mem_range_of_tendsto hT
    (x := fun a p => seriesCoefficient p.2.1 p.2.2 (F a p.1))
    (y := fun i => seriesCoefficient i.2.1 i.2.2 (y i.1)) fun i => by
      simpa [hTx, ofWindow_seriesCoefficient (hF _)] using h i.1 i.2.1 i.2.2
  refine ⟨ofWindow w x, fun l K e he => by rw [seriesCoefficient_ofWindow, if_neg he],
    fun o => ext_seriesCoefficient fun K e => (hTx x (o, K, e)).symm.trans (congrFun hx (o, K, e))⟩

/-- The derivation by a linear vector field is finite linear. -/
theorem isFiniteLinear_derivation {X : GradedSpace} {d : ℤ} (L : GradedMap X X d)
    (l : List X.Point) : IsFiniteLinear fun F : List X.Point → StateRing => derivation L F l := by
  suffices h : ∀ l pre : List X.Point,
      IsFiniteLinear fun F : List X.Point → StateRing => derivationAux L F pre l from h l []
  intro l
  induction l with
  | nil => exact fun _ => IsFiniteLinear.zero
  | cons x l ih =>
    exact fun pre => ((IsFiniteLinear.listSum _ fun y _ =>
      IsFiniteLinear.eval (pre ++ y :: l)).constMul _).add (ih (pre ++ [x]))

end QuantisationTheory.BVBFV
