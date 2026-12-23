import Canon.Lemmas.SmallIndexSubfactors.Enumeration.LinearForms
import Mathlib.Tactic.Linarith

/-!
# Refutation of linear facts by certificates

A certificate picks some of a list of facts with nonnegative multipliers such that the weights
cancel and what is left, an expression in the two parameters, is negative. A split at a weight
adds to the facts one of the five cases of a Jones value: `1`, near `√2`, the golden ratio, near
`√3`, or at least `89 / 50`.

## Main results

* `SmallIndexSubfactors.Enumeration.false_of_refutedBy`: the facts do not hold together.
-/

namespace SmallIndexSubfactors.Enumeration

open SmallIndexSubfactors.Vines

/-- A refutation: multipliers by the position of the fact, or a split at a weight in five
cases. -/
inductive WeightProof
  /-- The multipliers with the positions of their facts. -/
  | cert (cs : List (ℕ × Zsqrtd ((5 : ℕ) : ℤ)))
  /-- The five cases for the weight of a label. -/
  | split (x : WeightLabel) (one sqrtTwo golden sqrtThree large : WeightProof)

/-- The weight is `1`. -/
def oneCase (x : WeightLabel) : List LinForm :=
  [⟨[(x, 1)], 0, 0, -1⟩, ⟨[(x, -1)], 0, 0, 1⟩]

/-- The weight is between `1414 / 1000` and `1415 / 1000`. -/
def sqrtTwoCase (x : WeightLabel) : List LinForm :=
  [⟨[(x, 1000)], 0, 0, -1414⟩, ⟨[(x, -1000)], 0, 0, 1415⟩]

/-- The weight is the golden ratio. -/
def goldenCase (x : WeightLabel) : List LinForm :=
  [⟨[(x, 2)], 0, 0, -(1 + Zsqrtd.sqrtd)⟩, ⟨[(x, -2)], 0, 0, 1 + Zsqrtd.sqrtd⟩]

/-- The weight is between `1732 / 1000` and `1733 / 1000`. -/
def sqrtThreeCase (x : WeightLabel) : List LinForm :=
  [⟨[(x, 1000)], 0, 0, -1732⟩, ⟨[(x, -1000)], 0, 0, 1733⟩]

/-- The weight is at least `89 / 50`. -/
def largeCase (x : WeightLabel) : List LinForm :=
  [⟨[(x, 50)], 0, 0, -89⟩]

/-- The test that the picked facts cancel with nonnegative multipliers and leave an expression
that `neg` accepts. -/
def refutes (neg : Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Bool)
    (cs : List (ℕ × Zsqrtd ((5 : ℕ) : ℤ))) (fs : List LinForm) : Bool :=
  let picked := cs.filterMap fun p => fs[p.1]?.map fun f => (p.2, f)
  let g := LinForm.combine (picked.map Prod.fst) (picked.map Prod.snd)
  LinForm.multipliersNonneg (picked.map Prod.fst) && g.cancels && neg g.first g.second g.const

/-- The test that a refutation works for the facts `fs`. -/
def refutedBy (neg : Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Bool) :
    List LinForm → WeightProof → Bool
  | fs, .cert cs => refutes neg cs fs
  | fs, .split x p₁ p₂ p₃ p₄ p₅ =>
    refutedBy neg (fs ++ oneCase x) p₁ && refutedBy neg (fs ++ sqrtTwoCase x) p₂ &&
      refutedBy neg (fs ++ goldenCase x) p₃ && refutedBy neg (fs ++ sqrtThreeCase x) p₄ &&
      refutedBy neg (fs ++ largeCase x) p₅

variable {neg : Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Zsqrtd ((5 : ℕ) : ℤ) → Bool}
  {w : WeightLabel → ℝ} {a b : ℝ}

/-- A successful certificate refutes its facts. -/
theorem false_of_refutes
    (hneg : ∀ A B C, neg A B C = true → value A * a + value B * b + value C < 0)
    {cs : List (ℕ × Zsqrtd ((5 : ℕ) : ℤ))} {fs : List LinForm}
    (hf : ∀ f ∈ fs, 0 ≤ f.eval w a b) (h : refutes neg cs fs = true) : False := by
  simp only [refutes, Bool.and_eq_true] at h
  obtain ⟨⟨hcs, hcancel⟩, hn⟩ := h
  refine not_lt.2 (LinForm.residue_nonneg (w := w) hcs hcancel fun f hmem => ?_) (hneg _ _ _ hn)
  simp only [List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hmem
  obtain ⟨_, ⟨p, -, g, hg, rfl⟩, rfl⟩ := hmem
  exact hf g (List.mem_of_getElem? hg)

/-- The five cases of a weight that is a Jones value give nonnegative forms. -/
theorem eval_cases_nonneg {x : WeightLabel} {f : LinForm} :
    (w x = 1 → f ∈ oneCase x → 0 ≤ f.eval w a b) ∧
    (w x = √2 → f ∈ sqrtTwoCase x → 0 ≤ f.eval w a b) ∧
    (w x = (1 + √5) / 2 → f ∈ goldenCase x → 0 ≤ f.eval w a b) ∧
    (w x = √3 → f ∈ sqrtThreeCase x → 0 ≤ f.eval w a b) ∧
    (89 / 50 ≤ w x → f ∈ largeCase x → 0 ≤ f.eval w a b) := by
  have h2 : (1414 : ℝ) / 1000 ≤ √2 ∧ √2 ≤ 1415 / 1000 :=
    ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have h3 : (1732 : ℝ) / 1000 ≤ √3 ∧ √3 ≤ 1733 / 1000 :=
    ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  refine ⟨fun h hf => ?_, fun h hf => ?_, fun h hf => ?_, fun h hf => ?_, fun h hf => ?_⟩ <;>
    simp only [oneCase, sqrtTwoCase, goldenCase, sqrtThreeCase, largeCase, List.mem_cons,
      List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl <;>
    simp only [LinForm.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one,
      map_neg, map_zero, map_add, map_ofNat, value_sqrtd] <;>
    linarith [h2.1, h2.2, h3.1, h3.2]

/-- **Refuted facts do not hold together** at weights of which each is `1`, `√2`, the golden
ratio, `√3` or at least `89 / 50`. -/
theorem false_of_refutedBy
    (hneg : ∀ A B C, neg A B C = true → value A * a + value B * b + value C < 0)
    (hw : ∀ x, w x = 1 ∨ w x = √2 ∨ w x = (1 + √5) / 2 ∨ w x = √3 ∨ 89 / 50 ≤ w x) :
    ∀ {p : WeightProof} {fs : List LinForm}, (∀ f ∈ fs, 0 ≤ f.eval w a b) →
      refutedBy neg fs p = true → False
  | .cert _, _, hf, h => false_of_refutes hneg hf h
  | .split x p₁ p₂ p₃ p₄ p₅, fs, hf, h => by
    simp only [refutedBy, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
    have hadd : ∀ {l : List LinForm}, (∀ f ∈ l, 0 ≤ f.eval w a b) →
        ∀ f ∈ fs ++ l, 0 ≤ f.eval w a b :=
      fun hl f hfl => (List.mem_append.1 hfl).elim (hf f) (hl f)
    rcases hw x with hx | hx | hx | hx | hx
    · exact false_of_refutedBy hneg hw (hadd fun f => eval_cases_nonneg.1 hx) h₁
    · exact false_of_refutedBy hneg hw (hadd fun f => eval_cases_nonneg.2.1 hx) h₂
    · exact false_of_refutedBy hneg hw (hadd fun f => eval_cases_nonneg.2.2.1 hx) h₃
    · exact false_of_refutedBy hneg hw (hadd fun f => eval_cases_nonneg.2.2.2.1 hx) h₄
    · exact false_of_refutedBy hneg hw (hadd fun f => eval_cases_nonneg.2.2.2.2 hx) h₅

end SmallIndexSubfactors.Enumeration

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
