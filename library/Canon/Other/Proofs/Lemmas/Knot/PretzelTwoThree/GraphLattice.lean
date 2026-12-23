import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CoreStack
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TwistCrossing

/-!
# The lattice of graph curves beside cores

The graph curves of winding `i + j` that turn `i` times at the angle zero and `j` times at one
half, at the top level, beside stacks of cores on the outer side (`σ = 1`) or on the inner one
(`σ = -1`). Taking away the core next to the curve turns it once more or once less at its angle.

## Main definitions

* `Canon.PretzelTwoThree.latticeGraph`, `Canon.PretzelTwoThree.stackTime`
* `Canon.PretzelTwoThree.graphStackClass`

## Main results

* `Canon.PretzelTwoThree.mk_union_eq_graphStackClass`
* `Canon.PretzelTwoThree.graphStackClass_succ_left`
* `Canon.PretzelTwoThree.graphStackClass_succ_right`
* `Canon.PretzelTwoThree.graphStackClass_zero_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

/-- A graph that turns `i` times just after the angle zero and `j` times just after one half. -/
def latticeGraph (i j : ℤ) (t : ℝ) : ℝ :=
  1 + i * stair (1 / 20) (1 / 10) t + j * stair (11 / 20) (3 / 5) t

/-- The times of the cores on the side `σ` of the top level, closer to it as `k` grows. -/
def stackTime (σ : ℤ) (k : ℕ) : ℝ := 18 / 100 + σ / (100 * ((k : ℝ) + 1))

/-- The graph curve `(i, j)` at the top level beside `a` cores at the angle zero and `b` at one
half on the side `σ` in time, framed along the time. -/
def graphStackClass (n : ℤ) (R : Type*) [CommRing R] (A : Rˣ) (σ i j : ℤ) (a b : ℕ) :
    SkeinModule (modelKnot n).complementOrientation R A :=
  straightClass n R A (coreStack (stackTime σ) a b ∪
    range (levelCurve (18 / 100) (graphLoop (latticeGraph i j))))

variable {n σ i j : ℤ} {a b : ℕ}

theorem isGraph_latticeGraph (i j : ℤ) : IsGraph (i + j) i (i + j) (latticeGraph i j) where
  smooth := (contDiff_const.add (contDiff_const.mul
      (contDiff_stair (by norm_num) (by norm_num) (by norm_num)))).add
    (contDiff_const.mul (contDiff_stair (by norm_num) (by norm_num) (by norm_num)))
  add_one t := by
    have h1 := stair_add_int (1 / 20) (1 / 10) t 1
    have h2 := stair_add_int (11 / 20) (3 / 5) t 1
    push_cast at h1 h2 ⊢
    simp only [latticeGraph, h1, h2]
    ring
  quarter := by
    rw [latticeGraph, stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      step_of_ge (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num)]
    constructor <;> linarith
  threeQuarters := by
    rw [latticeGraph, stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      stair_of_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    push_cast
    constructor <;> linarith

/-- Near the angles of the cores the graph is constant. -/
lemma latticeGraph_of_near (i j : ℤ) {t : ℝ} (ht : |t| < 1 / 25) :
    latticeGraph i j t = 1 ∧ latticeGraph i j (t + 1 / 2) = 1 + i := by
  obtain ⟨t0, t1⟩ := abs_lt.1 ht
  constructor
  · rw [latticeGraph, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩, step_of_le (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith)]
    simp
  · rw [latticeGraph, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith, by linarith⟩, step_of_ge (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith)]
    simp

lemma stackTime_ne (hσ : σ = 1 ∨ σ = -1) (k : ℕ) : stackTime σ k ≠ 18 / 100 := by
  have : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  simp [stackTime, this, show (k : ℝ) + 1 ≠ 0 by positivity]

lemma injective_stackTime (hσ : σ = 1 ∨ σ = -1) : Injective (stackTime σ) := fun k l e => by
  have : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [stackTime, add_right_inj] at e
  field_simp at e
  exact_mod_cast (by linarith : (k : ℝ) = l)

lemma stackTime_mem (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    stackTime σ k ∈ Icc (17 / 100 : ℝ) (19 / 100) := by
  have h0 : 0 < 1 / (100 * ((k : ℝ) + 1)) := by positivity
  have h1 : 1 / (100 * ((k : ℝ) + 1)) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  have e : stackTime σ k = 18 / 100 + σ * (1 / (100 * ((k : ℝ) + 1))) := by
    rw [stackTime]; ring
  rw [e]
  rcases hσ with rfl | rfl <;> push_cast <;> constructor <;> linarith

/-- The cores closer to the top level than the `k`-th are those with larger numbers. -/
lemma abs_stackTime_sub_lt (hσ : σ = 1 ∨ σ = -1) {k l : ℕ} (h : k < l) :
    |stackTime σ l - 18 / 100| < |stackTime σ k - 18 / 100| := by
  have e : ∀ m : ℕ, |stackTime σ m - 18 / 100| = 1 / (100 * ((m : ℝ) + 1)) := fun m => by
    rw [stackTime, add_sub_cancel_left, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 100 * (m + 1))]
    rcases hσ with rfl | rfl <;> simp
  rw [e, e]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith [show (k : ℝ) < l from Nat.cast_lt.2 h])

lemma isStraightSet_stack (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) :
    IsStraightSet n (coreStack (stackTime σ) a b) :=
  isStraightSet_coreStack (injective_stackTime hσ) (fun k =>
    ⟨by linarith [(stackTime_mem hσ k).1], by linarith [(stackTime_mem hσ k).2]⟩) a b

lemma notMem_periodShifts_stack (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) {y : ℝ × ℝ × ℝ}
    (hy : y.2.2 = 18 / 100) : y ∉ periodShifts (coreStack (stackTime σ) a b) := fun h => by
  rcases mem_periodShifts_coreStack.1 h with ⟨-, -, k, -, e⟩ | ⟨-, -, k, -, e⟩ <;>
    exact stackTime_ne hσ k (e ▸ hy)

/-- Off a whole turn from one half there is room for a window. -/
lemma band_far {x : ℝ} {m : ℤ} (h : x = 1 / 2 + m) : 1 / 50 < |x| := by
  rcases le_or_gt 0 m with hm | hm
  · rw [h, abs_of_pos] <;> linarith [show (0 : ℝ) ≤ m from mod_cast hm]
  · rw [h, abs_of_neg] <;> linarith [show (m : ℝ) ≤ -1 from mod_cast (show m ≤ -1 by omega)]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Every graph of the classes of `(i, j)` gives the same class beside the stack. -/
theorem straightClass_stack_graph (hσ : σ = 1 ∨ σ = -1) {a' : ℤ} {g : ℝ → ℝ}
    (hg : IsGraph (i + j) a' (a' + j) g) :
    straightClass n R A
        (coreStack (stackTime σ) a b ∪ range (levelCurve (18 / 100) (graphLoop g))) =
      graphStackClass n R A σ i j a b := by
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  set d : ℤ := a' - i with hd
  have hg' : IsGraph (i + j) i (i + j) fun t => g t - d :=
    { smooth := hg.smooth.sub contDiff_const
      add_one := fun t => by rw [hg.add_one]; ring
      quarter := by
        have := hg.quarter
        simp only [hd, mem_Ioo] at this ⊢
        push_cast at this ⊢
        constructor <;> linarith
      threeQuarters := by
        have := hg.threeQuarters
        simp only [hd, mem_Ioo] at this ⊢
        push_cast at this ⊢
        constructor <;> linarith }
  have move : periodShifts (range (levelCurve (18 / 100) (graphLoop g))) =
      periodShifts (range (levelCurve (18 / 100) (graphLoop fun t => g t - d))) := by
    ext y
    simp only [periodShifts, mem_ofPred_eq, mem_range, levelCurve, graphLoop, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add]
    constructor
    · rintro ⟨k, l, t, e1, e2, e3⟩
      exact ⟨k - d, l, t, by push_cast; linarith, e2, e3⟩
    · rintro ⟨k, l, t, e1, e2, e3⟩
      exact ⟨k + d, l, t, by push_cast; linarith, e2, e3⟩
  rw [straightClass_congr (Y := coreStack (stackTime σ) a b ∪
    range (levelCurve (18 / 100) (graphLoop fun t => g t - d))) (by
      rw [periodShifts_union, periodShifts_union, move]) A]
  obtain ⟨f, hf, hl, -, h0, h1⟩ :=
    levelMove_graph (J := ∅) hg' (isGraph_latticeGraph i j) (eqOn_empty _ _)
  have := straightClass_union_eq_of_family (isStraightSet_stack (n := n) hσ a b)
    (fun x => levelCurve (18 / 100) (fun t => f (x.1, t)) x.2)
    (hf.fst.prodMk (hf.snd.prodMk contDiff_const))
    (fun s hs => (isStraightKnot_levelCurve (hl s hs) hθ).1)
    (fun s hs => (isStraightKnot_levelCurve (hl s hs) hθ).2)
    (fun s _ t => notMem_periodShifts_stack hσ a b rfl) A
  simp only [h0, h1] at this
  exact this

/-- The graph of one's choice, as a band beside a link on the stack, has the class of the
lattice. -/
theorem mk_union_eq_graphStackClass (hσ : σ = 1 ∨ σ = -1) {a' : ℤ} {g : ℝ → ℝ}
    (hg : IsGraph (i + j) a' (a' + j) g)
    {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : IsStraightLink n L (coreStack (stackTime σ) a b))
    (hν : IsStraightBand n ν (levelCurve (18 / 100) (graphLoop g)))
    (hd : Disjoint L.image ν.image) :
    SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd) =
      graphStackClass n R A σ i j a b := by
  rw [← straightClass_eq (hL.union hν.isStraightLink hd)]
  exact straightClass_stack_graph A hσ hg

/-- The crossing of the core next to the graph at either angle. -/
lemma straightClass_graph_circle (hσ : σ = 1 ∨ σ = -1) {w₀ c τ : ℝ} (hw : w₀ = 0 ∨ w₀ = 1 / 2)
    (hc : ∀ t, |t| < 1 / 25 → latticeGraph i j (t + w₀) = c)
    (hτ : (σ : ℝ) * (τ - 18 / 100) ∈ Ioc (0 : ℝ) (1 / 100))
    (hfar : ∀ y ∈ periodShifts (coreStack (stackTime σ) a b),
      |y.2.2 - 18 / 100| ≤ |τ - 18 / 100| → ∀ l : ℤ, 1 / 50 < |y.2.1 - w₀ + l|) :
    straightClass n R A (coreStack (stackTime σ) a b ∪
        range (levelCurve (18 / 100) (graphLoop (latticeGraph i j))) ∪ range (coreCircle w₀ τ)) =
      (A : R) • straightClass n R A (coreStack (stackTime σ) a b ∪
          range (levelCurve (18 / 100) (graphLoop fun t => latticeGraph i j t +
            ((-σ : ℤ) : ℝ) * risingLift (windowStep (1 / 50)) (t - w₀)))) +
        (↑A⁻¹ : R) • straightClass n R A (coreStack (stackTime σ) a b ∪
          range (levelCurve (18 / 100) (graphLoop fun t => latticeGraph i j t +
            (σ : ℝ) * risingLift (windowStep (1 / 50)) (t - w₀)))) := by
  have hG := isGraph_latticeGraph i j
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  set d := |τ - 18 / 100| with hd
  have hd' : d = (σ : ℝ) * (τ - 18 / 100) := by
    rw [hd, abs_eq hτ.1.le]
    rcases hσ with rfl | rfl <;> simp
  have hb := hG.isTransversal (ε := 1 / 50) (c := c) hθ w₀ fun t ht => hc t (by linarith)
  have hsurj : ∀ h : ℝ → ℝ × ℝ × ℝ, range (fun t => h (t + w₀)) = range h := fun h =>
    (Equiv.addRight w₀).surjective.range_comp h
  have key := hb.straightClass_union_circle_eq (n := n) (κ := -σ) (by norm_num) (by norm_num)
    (by rcases hσ with rfl | rfl <;> simp) hw
    (fun t => by simpa [levelCurve, graphLoop] using
      (isStraightKnot_levelCurve hG.isLevelLoop hθ).2 (t + w₀))
    (θ₀ := 18 / 100 - d) (θ₂ := 18 / 100 + d) (θ₁ := τ) (by linarith [hτ.2])
    (by linarith [hτ.1]) (by linarith [hτ.1]) (by linarith [hτ.2])
    ⟨by linarith [neg_abs_le (τ - 18 / 100)], by linarith [le_abs_self (τ - 18 / 100)]⟩
    (by push_cast; linarith [hτ.1])
    (isStraightSet_stack hσ a b) (fun t => notMem_periodShifts_stack hσ a b (by simp))
    (fun y hy h => hfar y hy (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)) A
  have e₀ : (fun t => ((latticeGraph i j (t + w₀), t, (18 / 100 : ℝ)) : ℝ × ℝ × ℝ) + (0, w₀, 0)) =
      fun t => levelCurve (18 / 100) (graphLoop (latticeGraph i j)) (t + w₀) := by
    funext t; simp [levelCurve, graphLoop]
  have e₁ : ∀ e : ℝ, (fun t => ((latticeGraph i j (t + w₀), t, (18 / 100 : ℝ)) : ℝ × ℝ × ℝ) +
      (e * risingLift (windowStep (1 / 50)) t, w₀, 0)) = fun t => levelCurve (18 / 100)
        (graphLoop fun t => latticeGraph i j t + e * risingLift (windowStep (1 / 50)) (t - w₀))
        (t + w₀) := fun e => by
    funext t; simp [levelCurve, graphLoop]
  simp only [e₀, e₁, hsurj] at key
  rw [show range (coreCircle w₀ τ) = range fun t => (t, w₀, τ) from rfl]
  simpa using key

/-- Taking away the core at the angle zero next to the graph changes its first number. -/
theorem graphStackClass_succ_left (hσ : σ = 1 ∨ σ = -1) (i j : ℤ) (a b : ℕ) :
    graphStackClass n R A σ i j (a + 1) b =
      (A : R) • graphStackClass n R A σ (i - σ) j a b +
        (↑A⁻¹ : R) • graphStackClass n R A σ (i + σ) j a b := by
  rw [graphStackClass, coreStack_succ_left, union_right_comm,
    straightClass_graph_circle A hσ (.inl rfl) (c := 1)
      (fun t ht => by simpa using (latticeGraph_of_near i j ht).1) ?_ ?_]
  · simp only [sub_zero]
    congr 2
    · refine straightClass_stack_graph A hσ (a' := i - σ) ?_
      convert (isGraph_latticeGraph i j).turn (ε := 1 / 50) (by norm_num) (by norm_num) (-σ)
        using 1 <;> ring
    · refine straightClass_stack_graph A hσ (a' := i + σ) ?_
      convert (isGraph_latticeGraph i j).turn (ε := 1 / 50) (by norm_num) (by norm_num) σ
        using 1 <;> ring
  · have h := stackTime_mem hσ a
    have h0 : 0 < 1 / (100 * ((a : ℝ) + 1)) := by positivity
    have h1 : 1 / (100 * ((a : ℝ) + 1)) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [a.cast_nonneg (α := ℝ)])
    rw [stackTime, add_sub_cancel_left, ← mul_div_assoc,
      show (σ : ℝ) * σ = 1 by rcases hσ with rfl | rfl <;> simp]
    exact ⟨h0, h1⟩
  · intro y hy hle l
    rcases mem_periodShifts_coreStack.1 hy with ⟨-, -, k, hk, e⟩ | ⟨l', hl', -⟩
    · exact absurd hle (not_le.2 (e ▸ abs_stackTime_sub_lt hσ hk))
    · rw [sub_zero]
      exact band_far (show y.2.1 + l = 1 / 2 + ((l - l' : ℤ) : ℝ) by push_cast; linarith)

/-- Taking away the core at the angle one half next to the graph changes its second number. -/
theorem graphStackClass_succ_right (hσ : σ = 1 ∨ σ = -1) (i j : ℤ) (a b : ℕ) :
    graphStackClass n R A σ i j a (b + 1) =
      (A : R) • graphStackClass n R A σ i (j - σ) a b +
        (↑A⁻¹ : R) • graphStackClass n R A σ i (j + σ) a b := by
  rw [graphStackClass, coreStack_succ_right, union_right_comm,
    straightClass_graph_circle A hσ (.inr rfl) (c := 1 + i)
      (fun t ht => (latticeGraph_of_near i j ht).2) ?_ ?_]
  · congr 2
    · refine straightClass_stack_graph A hσ (a' := i) ?_
      convert (isGraph_latticeGraph i j).turn_half (ε := 1 / 50) (by norm_num) (by norm_num) (-σ)
        using 1 <;> ring
    · refine straightClass_stack_graph A hσ (a' := i) ?_
      convert (isGraph_latticeGraph i j).turn_half (ε := 1 / 50) (by norm_num) (by norm_num) σ
        using 1 <;> ring
  · have h0 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
    have h1 : 1 / (100 * ((b : ℝ) + 1)) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [b.cast_nonneg (α := ℝ)])
    rw [stackTime, add_sub_cancel_left, ← mul_div_assoc,
      show (σ : ℝ) * σ = 1 by rcases hσ with rfl | rfl <;> simp]
    exact ⟨h0, h1⟩
  · intro y hy hle l
    rcases mem_periodShifts_coreStack.1 hy with ⟨l', hl', -⟩ | ⟨-, -, k, hk, e⟩
    · exact band_far (show y.2.1 - 1 / 2 + l = 1 / 2 + ((l - l' - 1 : ℤ) : ℝ) by
        push_cast; linarith)
    · exact absurd hle (not_le.2 (e ▸ abs_stackTime_sub_lt hσ hk))

/-- Beside no cores the side does not matter. -/
theorem graphStackClass_zero_zero (σ σ' i j : ℤ) :
    graphStackClass n R A σ i j 0 0 = graphStackClass n R A σ' i j 0 0 := by
  simp [graphStackClass]

end Canon.PretzelTwoThree

end
