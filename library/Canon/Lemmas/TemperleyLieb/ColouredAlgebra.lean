/-
Composition of coloured Temperley–Lieb diagrams with one loop value for each colour: the laws
of `TemperleyLiebB.colouredCompose`.
-/
import Canon.TemperleyLieb.ColouredDiagram
import Canon.Lemmas.TemperleyLieb.ComposeLaws

/-!
# Composition of coloured diagrams

* `colouredCompose_single_single`: the composite of two diagrams with coefficients;
* `colouredCompose_assoc`, `colouredCompose_id_left`, `colouredCompose_id_right`: composition
  with one loop value for each colour is associative and unital;
* `mapDomain_colouredCompose_const`: with one loop value for all the colours it is the
  composition `compose` of the underlying diagrams.
-/

namespace TemperleyLiebB

variable {ι : Type*} {K : Type*} [CommRing K] {l m p q : ℕ}

namespace ColouredDiagram

variable {col : ℕ → ι}

/-- Stacking coloured diagrams is associative. -/
theorem comp_assoc (a : ColouredDiagram col l m) (b : ColouredDiagram col m p)
    (c : ColouredDiagram col p q) : (a.comp b).comp c = a.comp (b.comp c) :=
  Subtype.ext (Diagram.comp_assoc a.1 b.1 c.1)

/-- The identity diagram is a left unit for stacking. -/
theorem id_comp (a : ColouredDiagram col l m) : (ColouredDiagram.id col l).comp a = a :=
  Subtype.ext (Diagram.id_comp a.1)

/-- The identity diagram is a right unit for stacking. -/
theorem comp_id (a : ColouredDiagram col l m) : a.comp (ColouredDiagram.id col m) = a :=
  Subtype.ext (Diagram.comp_id a.1)

end ColouredDiagram

variable [Fintype ι] [DecidableEq ι]

/-- Composition of two coloured diagrams with coefficients. -/
theorem colouredCompose_single_single (col : ℕ → ι) (w : ι → K) (a : ColouredDiagram col l m)
    (b : ColouredDiagram col m p) (r s : K) :
    colouredCompose col w (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a.comp b) (r * s * ∏ i, w i ^ a.1.colouredLoops col i b.1) := by
  simp [colouredCompose, mul_assoc]

/-- Composition with one loop value for each colour is associative. -/
theorem colouredCompose_assoc (col : ℕ → ι) (w : ι → K) (x : ColouredDiagram col l m →₀ K)
    (y : ColouredDiagram col m p →₀ K) (z : ColouredDiagram col p q →₀ K) :
    colouredCompose col w (colouredCompose col w x y) z =
      colouredCompose col w x (colouredCompose col w y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      | single c t =>
        rw [colouredCompose_single_single, colouredCompose_single_single,
          colouredCompose_single_single, colouredCompose_single_single,
          ColouredDiagram.comp_assoc]
        congr 1
        have h : (∏ i, w i ^ a.1.colouredLoops col i b.1) *
            ∏ i, w i ^ (a.comp b).1.colouredLoops col i c.1 =
            (∏ i, w i ^ b.1.colouredLoops col i c.1) *
              ∏ i, w i ^ a.1.colouredLoops col i (b.comp c).1 := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, ← pow_add]
          exact congrArg _ (Diagram.colouredLoops_assoc i a.2 b.2 c.2)
        calc r * s * (∏ i, w i ^ a.1.colouredLoops col i b.1) * t *
              ∏ i, w i ^ (a.comp b).1.colouredLoops col i c.1
            = r * s * t * ((∏ i, w i ^ a.1.colouredLoops col i b.1) *
                ∏ i, w i ^ (a.comp b).1.colouredLoops col i c.1) := by ring
          _ = r * (s * t * ∏ i, w i ^ b.1.colouredLoops col i c.1) *
                ∏ i, w i ^ a.1.colouredLoops col i (b.comp c).1 := by rw [h]; ring

/-- The identity diagram is a left unit for composition with one loop value for each colour. -/
theorem colouredCompose_id_left (col : ℕ → ι) (w : ι → K) (x : ColouredDiagram col l m →₀ K) :
    colouredCompose col w (Finsupp.single (ColouredDiagram.id col l) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [colouredCompose_single_single, ColouredDiagram.id_comp]
    have : ∀ i, (ColouredDiagram.id col l).1.colouredLoops col i a.1 = 0 :=
      fun i => Diagram.colouredLoops_id_left col i a.1
    simp [this]

/-- The identity diagram is a right unit for composition with one loop value for each colour. -/
theorem colouredCompose_id_right (col : ℕ → ι) (w : ι → K) (x : ColouredDiagram col l m →₀ K) :
    colouredCompose col w x (Finsupp.single (ColouredDiagram.id col m) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [colouredCompose_single_single, ColouredDiagram.comp_id]
    have : ∀ i, a.1.colouredLoops col i (ColouredDiagram.id col m).1 = 0 :=
      fun i => Diagram.colouredLoops_id_right col i a.1
    simp [this]

/-- With one loop value for all the colours, composition of coloured diagrams is composition
of the underlying diagrams. -/
theorem mapDomain_colouredCompose_const (col : ℕ → ι) (δ : K) (x : ColouredDiagram col l m →₀ K)
    (y : ColouredDiagram col m p →₀ K) :
    Finsupp.mapDomain Subtype.val (colouredCompose col (fun _ => δ) x y) =
      compose δ (Finsupp.mapDomain Subtype.val x) (Finsupp.mapDomain Subtype.val y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [Finsupp.mapDomain_add, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [Finsupp.mapDomain_add, h₁, h₂]
    | single b s =>
      rw [colouredCompose_single_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, compose_single_single, Finset.prod_pow_eq_pow_sum,
        Diagram.sum_colouredLoops]
      rfl

end TemperleyLiebB
