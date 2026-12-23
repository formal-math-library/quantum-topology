/-
Sliding the end of an edge over the half-edges of a part of a 3-graph.
-/
import Canon.Lemmas.RibbonThreeGraph.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel

/-!
# Sliding an end of an edge

Fix a vertex with the half-edges `w₀, w₁, w₂`, in this cyclic order, and edges `pair` in which
`w₀` and `w₂` form an edge: the vertex and the edge of `w₁` are an edge with a free end. For a
half-edge `h` elsewhere, `insertAt h` puts this free end in the middle of the edge of `h`.

By the antisymmetry relation the insertions at the two half-edges of an edge cancel, and by the
IHX relation the insertions at the three half-edges of a vertex cancel. So the insertions on the
edges that leave a set of vertices have the sum `0`. With one leaving edge this says that a
graph with a bridge has the class `0`.

## Main results

* `RibbonThreeGraph.sum_twistClass_insertAt_eq_zero`: the sum over the edges that leave a set of
  vertices is `0`.
* `RibbonThreeGraph.modelClass_eq_zero_of_single_exit`: a graph in which one edge leaves a set
  of vertices has the class `0`.
-/

open FockGoncharov

namespace RibbonThreeGraph

variable {Ω : Type*} [DecidableEq Ω] {𝕜 : Type*} [Field 𝕜]

/-- The move that puts the free end at the vertex of `w₂` on the edge of `h`. -/
abbrev insertAt (w₂ h : Ω) : Equiv.Perm Ω :=
  Equiv.swap h w₂

variable {rot pair : Equiv.Perm Ω} {w₀ w₁ w₂ : Ω}

omit [DecidableEq Ω] in
/-- A half-edge outside a cycle of three is none of its three elements, nor is its image under
the rotation. -/
theorem rot_apply_ne (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂) (h₂ : rot w₂ = w₀) {h : Ω}
    (hh : h ≠ w₀ ∧ h ≠ w₁ ∧ h ≠ w₂) : rot h ≠ w₀ ∧ rot h ≠ w₁ ∧ rot h ≠ w₂ :=
  ⟨fun e => hh.2.2 (rot.injective (e.trans h₂.symm)),
    fun e => hh.1 (rot.injective (e.trans h₀.symm)),
    fun e => hh.2.1 (rot.injective (e.trans h₁.symm))⟩

/-- The insertions at the two half-edges of an edge cancel. -/
theorem twistClass_insertAt_add (h₁ : rot w₁ = w₂) (h₂ : rot w₂ = w₀)
    (h₀₂ : pair w₀ = w₂) (hw : w₀ ≠ w₂) (hinv : ∀ x, pair (pair x) = x) {h : Ω}
    (hh : h ≠ w₀ ∧ h ≠ w₁ ∧ h ≠ w₂) (hp : pair h ≠ w₀ ∧ pair h ≠ w₁ ∧ pair h ≠ w₂)
    (hne : pair h ≠ h) :
    twistClass 𝕜 rot pair (insertAt w₂ h) +
      twistClass 𝕜 rot pair (insertAt w₂ (pair h)) = 0 := by
  have h20 : pair w₂ = w₀ := by rw [← h₀₂, hinv]
  have hκ : ∀ x, (insertAt w₂ (pair h) * Equiv.swap w₂ w₀ * insertAt w₂ h) (pair x) =
      pair ((insertAt w₂ (pair h) * Equiv.swap w₂ w₀ * insertAt w₂ h) x) := by
    intro x
    obtain ⟨a1, a2, a3⟩ := hh
    obtain ⟨b1, b2, b3⟩ := hp
    have key : ∀ y, y = h ∨ y = pair h ∨ y = w₀ ∨ y = w₂ ∨
        (y ≠ h ∧ y ≠ pair h ∧ y ≠ w₀ ∧ y ≠ w₂) := fun y => by tauto
    rcases key x with rfl | rfl | rfl | rfl | ⟨c1, c2, c3, c4⟩
    rotate_left 4
    · have d1 : pair x ≠ h := fun e => c2 (by rw [← hinv x, e])
      have d2 : pair x ≠ pair h := fun e => c1 (pair.injective e)
      have d3 : pair x ≠ w₀ := fun e => c4 (by rw [← hinv x, e, h₀₂])
      have d4 : pair x ≠ w₂ := fun e => c3 (by rw [← hinv x, e, h20])
      simp [Equiv.swap_apply_def, c1, c2, c3, c4, d1, d2, d3, d4]
    all_goals simp [Equiv.swap_apply_def, h₀₂, h20, hinv, a1, a3, b1, b3, hne, hne.symm, hw,
      a1.symm, b1.symm]
  have hcalc : insertAt w₂ (pair h) * Equiv.swap w₂ w₀ * insertAt w₂ h * insertAt w₂ h =
      insertAt w₂ (pair h) * Equiv.swap w₂ w₀ := by
    rw [mul_assoc _ (insertAt w₂ h), Equiv.swap_mul_self, mul_one]
  have key := twistClass_mul_swap (R := 𝕜) (pair := pair) (rot := rot) (insertAt w₂ (pair h)) w₁
  rw [h₁, h₂, ← hcalc, twistClass_mul_left hκ] at key
  rw [key, neg_add_cancel]

/-- The insertions at the three half-edges of a vertex cancel. -/
theorem twistClass_insertAt_vertex (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂) (h₂ : rot w₂ = w₀)
    (h₀₂ : pair w₀ = w₂) (hinv : ∀ x, pair (pair x) = x) (h3 : ∀ x, rot (rot (rot x)) = x)
    (hne : ∀ x, rot x ≠ x) {h : Ω} (hh : h ≠ w₀ ∧ h ≠ w₁ ∧ h ≠ w₂) :
    twistClass 𝕜 rot pair (insertAt w₂ h) + twistClass 𝕜 rot pair (insertAt w₂ (rot h)) +
      twistClass 𝕜 rot pair (insertAt w₂ (rot (rot h))) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, rot h = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, rot i = j := ⟨_, rfl⟩
  have hji : rot j = h := by rw [← hj, ← hi, h3]
  obtain ⟨hi0, hi1, hi2⟩ := hi ▸ rot_apply_ne h₀ h₁ h₂ hh
  obtain ⟨hj0, hj1, hj2⟩ := hj ▸ rot_apply_ne h₀ h₁ h₂ ⟨hi0, hi1, hi2⟩
  obtain ⟨hh0, hh1, hh2⟩ := hh
  rw [hi, hj]
  have q1 : h ≠ i := hi ▸ (hne h).symm
  have q2 : h ≠ j := fun e => hne h (by
    have := congrArg rot e
    rw [hji] at this
    exact this)
  have q3 : i ≠ j := hj ▸ (hne i).symm
  have w01 : w₀ ≠ w₁ := h₀ ▸ (hne w₀).symm
  have w02 : w₀ ≠ w₂ := fun e => hne w₂ (h₂.trans e)
  have w12 : w₁ ≠ w₂ := h₁ ▸ (hne w₁).symm
  have h20 : pair w₂ = w₀ := by rw [← h₀₂, hinv]
  have hxy : pair (insertAt w₂ h h) = insertAt w₂ h w₀ := by
    simp [Equiv.swap_apply_def, h20, hh0.symm, w02]
  have hsame : ¬rot.SameCycle h w₀ := by
    rintro ⟨z, hz⟩
    have hW : ∀ z : ℤ, ((rot ^ z) w₀ = w₀ ∨ (rot ^ z) w₀ = w₁ ∨ (rot ^ z) w₀ = w₂) := by
      intro z
      induction z using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [zpow_add_one, (Commute.self_zpow rot n).symm.eq, Equiv.Perm.mul_apply]
        rcases ih with e | e | e <;> rw [e] <;> simp [h₀, h₁, h₂]
      | pred n ih =>
        have hstep : (rot ^ (-(n : ℤ))) w₀ = rot ((rot ^ (-(n : ℤ) - 1)) w₀) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
          congr 2
          ring
        rcases ih with e | e | e
        · exact Or.inr (Or.inr (rot.injective (by rw [← hstep, e, h₂])))
        · exact Or.inl (rot.injective (by rw [← hstep, e, h₀]))
        · exact Or.inr (Or.inl (rot.injective (by rw [← hstep, e, h₁])))
    have hh' : (rot ^ (-z)) w₀ = h := by
      rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rcases hW (-z) with e | e | e <;> rw [hh'] at e <;> contradiction
  have hI := twistClass_ihx (R := 𝕜) (pair := pair) (rot := rot) (insertAt w₂ h) h w₀ hxy hsame
  rw [hi, hj, h₀, h₁] at hI
  set τH := insertAt w₂ h * (Equiv.swap i j * Equiv.swap j w₁ * Equiv.swap w₁ w₂) with hτH
  set τX := insertAt w₂ h * (Equiv.swap j w₁ * Equiv.swap w₁ w₂) with hτX
  have hκ : ∀ x, Equiv.swap w₀ w₂ (pair x) = pair (Equiv.swap w₀ w₂ x) := by
    intro x
    rcases eq_or_ne x w₀ with rfl | a0
    · simp [h₀₂, h20]
    rcases eq_or_ne x w₂ with rfl | a2
    · simp [h₀₂, h20]
    have b0 : pair x ≠ w₀ := fun e => a2 (by rw [← hinv x, e, h₀₂])
    have b2 : pair x ≠ w₂ := fun e => a0 (by rw [← hinv x, e, h20])
    simp [Equiv.swap_apply_of_ne_of_ne a0 a2, Equiv.swap_apply_of_ne_of_ne b0 b2]
  have hcomm : ∀ μ : Equiv.Perm Ω, μ i = rot (μ h) → μ j = rot (μ i) → μ h = rot (μ j) →
      μ w₁ = rot (μ w₀) → μ w₂ = rot (μ w₁) → μ w₀ = rot (μ w₂) →
      (∀ y, y ≠ h → y ≠ i → y ≠ j → y ≠ w₀ → y ≠ w₁ → y ≠ w₂ → μ y = y) →
      ∀ x, μ (rot x) = rot (μ x) := by
    intro μ m1 m2 m3 m4 m5 m6 hfix x
    rcases eq_or_ne x h with rfl | a1
    · rw [hi, m1]
    rcases eq_or_ne x i with rfl | a2
    · rw [hj, m2]
    rcases eq_or_ne x j with rfl | a3
    · rw [hji, m3]
    rcases eq_or_ne x w₀ with rfl | a4
    · rw [h₀, m4]
    rcases eq_or_ne x w₁ with rfl | a5
    · rw [h₁, m5]
    rcases eq_or_ne x w₂ with rfl | a6
    · rw [h₂, m6]
    obtain ⟨b4, b5, b6⟩ := rot_apply_ne h₀ h₁ h₂ ⟨a4, a5, a6⟩
    rw [hfix x a1 a2 a3 a4 a5 a6, hfix (rot x) (fun e => a3 (rot.injective (e.trans hji.symm)))
      (fun e => a1 (rot.injective (e.trans hi.symm)))
      (fun e => a2 (rot.injective (e.trans hj.symm))) b4 b5 b6]
  -- the graph `H` is the insertion at `j` with the order at the vertex of the free end reversed
  have hH : twistClass 𝕜 rot pair τH = -twistClass 𝕜 rot pair (insertAt w₂ j) := by
    have has := twistClass_mul_swap (R := 𝕜) (pair := pair) (rot := rot) (insertAt w₂ j) w₁
    rw [h₁, h₂] at has
    rw [← has]
    set M := insertAt w₂ j * Equiv.swap w₂ w₀ with hM
    have hval : ∀ y z, Equiv.swap w₀ w₂ (τH y) = M z → (M⁻¹ * Equiv.swap w₀ w₂ * τH) y = z :=
      fun y z e => by simp [e]
    have m1 := hval h w₂ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m2 := hval i w₀ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m3 := hval j w₁ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m4 := hval w₀ j (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m5 := hval w₁ h (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m6 := hval w₂ i (by simp [Equiv.swap_apply_def, *, Ne.symm])
    refine twistClass_congr (μ := M⁻¹ * Equiv.swap w₀ w₂ * τH) hκ
      (hcomm _ ?_ ?_ ?_ ?_ ?_ ?_ fun y a1 a2 a3 a4 a5 a6 => hval y y ?_) (fun x => by simp)
    · rw [m1, m2, h₂]
    · rw [m2, m3, h₀]
    · rw [m3, m1, h₁]
    · rw [m4, m5, hji]
    · rw [m5, m6, hi]
    · rw [m6, m4, hj]
    · simp [hM, hτH, Equiv.swap_apply_def, a1, a2, a3, a4, a5, a6]
  -- the graph `X` is the insertion at `i` with both orders reversed
  have hX : twistClass 𝕜 rot pair τX = twistClass 𝕜 rot pair (insertAt w₂ i) := by
    have has := twistClass_mul_swap (R := 𝕜) (pair := pair) (rot := rot) (insertAt w₂ i) h
    have has' := twistClass_mul_swap (R := 𝕜) (pair := pair) (rot := rot)
      (insertAt w₂ i * Equiv.swap i j) w₀
    rw [hi, hj] at has
    rw [h₀, h₁, has, neg_neg] at has'
    rw [← has']
    set M := insertAt w₂ i * Equiv.swap i j * Equiv.swap w₁ w₂ with hM
    have hval : ∀ y z, Equiv.swap w₀ w₂ (τX y) = M z → (M⁻¹ * Equiv.swap w₀ w₂ * τX) y = z :=
      fun y z e => by simp [e]
    have m1 := hval h w₀ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m2 := hval i w₁ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m3 := hval j w₂ (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m4 := hval w₀ j (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m5 := hval w₁ h (by simp [Equiv.swap_apply_def, *, Ne.symm])
    have m6 := hval w₂ i (by simp [Equiv.swap_apply_def, *, Ne.symm])
    refine twistClass_congr (μ := M⁻¹ * Equiv.swap w₀ w₂ * τX) hκ
      (hcomm _ ?_ ?_ ?_ ?_ ?_ ?_ fun y a1 a2 a3 a4 a5 a6 => hval y y ?_) (fun x => by simp)
    · rw [m1, m2, h₀]
    · rw [m2, m3, h₁]
    · rw [m3, m1, h₂]
    · rw [m4, m5, hji]
    · rw [m5, m6, hi]
    · rw [m6, m4, hj]
    · simp [hM, hτX, Equiv.swap_apply_def, a1, a2, a3, a4, a5, a6]
  rw [hH, hX, sub_neg_eq_add] at hI
  rw [add_right_comm]
  exact hI

variable [CharZero 𝕜]

/-- The sum of the insertions on the edges that leave a set `D` of vertices is `0`: here `B` is
a set of half-edges in `D` outside of which the edges stay in `D`. -/
theorem sum_twistClass_insertAt_eq_zero (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂)
    (h₂ : rot w₂ = w₀) (h₀₂ : pair w₀ = w₂) (hinv : ∀ x, pair (pair x) = x)
    (h3 : ∀ x, rot (rot (rot x)) = x) (hne : ∀ x, rot x ≠ x) {D B : Finset Ω} (hBD : B ⊆ D)
    (hrot : ∀ x ∈ D, rot x ∈ D) (hW : w₀ ∉ D ∧ w₁ ∉ D ∧ w₂ ∉ D)
    (hedge : ∀ x ∈ D \ B, pair x ∈ D \ B ∧ pair x ≠ x) :
    ∑ x ∈ B, twistClass 𝕜 rot pair (insertAt w₂ x) = 0 := by
  set A := fun x => twistClass 𝕜 rot pair (insertAt w₂ x) with hA
  have away : ∀ x ∈ D, x ≠ w₀ ∧ x ≠ w₁ ∧ x ≠ w₂ := fun x hx =>
    ⟨fun e => hW.1 (e ▸ hx), fun e => hW.2.1 (e ▸ hx), fun e => hW.2.2 (e ▸ hx)⟩
  have hrot' : ∀ x ∈ D, ∀ F : Ω → Space 𝕜, ∑ y ∈ D, F (rot y) = ∑ y ∈ D, F y := by
    intro _ _ F
    refine Finset.sum_bij (fun y _ => rot y) hrot (fun a _ b _ e => rot.injective e) ?_
      (fun _ _ => rfl)
    exact fun b hb => ⟨rot (rot b), hrot _ (hrot _ hb), h3 b⟩
  have hD : ∑ y ∈ D, A y = 0 := by
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rfl
    have hsum : ∑ y ∈ D, (A y + A (rot y) + A (rot (rot y))) = 0 :=
      Finset.sum_eq_zero fun y hy =>
        twistClass_insertAt_vertex h₀ h₁ h₂ h₀₂ hinv h3 hne (away y hy)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrot' x hx (fun y => A (rot y)),
      hrot' x hx A] at hsum
    have h3A : (3 : 𝕜) • ∑ y ∈ D, A y = 0 := by
      rw [show (3 : 𝕜) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      exact hsum
    exact (smul_eq_zero.1 h3A).resolve_left (by norm_num)
  have hin : ∑ y ∈ D \ B, A y = 0 := by
    refine Finset.sum_involution (fun y _ => pair y) (fun y hy => ?_)
      (fun y hy _ => (hedge y hy).2) (fun y hy => (hedge y hy).1) (fun y _ => hinv y)
    refine twistClass_insertAt_add h₁ h₂ h₀₂ ?_ hinv (away y (Finset.mem_sdiff.1 hy).1)
      (away _ (Finset.mem_sdiff.1 (hedge y hy).1).1) (hedge y hy).2
    exact fun e => hne w₂ (h₂.trans e)
  rw [← Finset.sum_sdiff hBD, hin, zero_add] at hD
  exact hD

/-- A graph in which only the edge of `q` leaves a set `D` of vertices has the class `0`: a
3-graph with a bridge vanishes in the space of 3-graphs. -/
theorem modelClass_eq_zero_of_single_exit (hinv : ∀ x, pair (pair x) = x)
    (h3 : ∀ x, rot (rot (rot x)) = x) (hne : ∀ x, rot x ≠ x) {D : Finset Ω} {q : Ω}
    (hq : q ∈ D) (hrot : ∀ x ∈ D, rot x ∈ D) (hout : pair q ∉ D)
    (hedge : ∀ x ∈ D, x ≠ q → pair x ∈ D ∧ pair x ≠ x) :
    modelClass 𝕜 rot pair = 0 := by
  have hb : ∀ x, rot x ∈ D → x ∈ D := fun x hx => h3 x ▸ hrot _ (hrot _ hx)
  have hW1 : rot (pair q) ∉ D := fun h => hout (hb _ h)
  have hW2 : rot (rot (pair q)) ∉ D := fun h => hW1 (hb _ h)
  set w := rot (rot (pair q)) with hw
  set pair' := insertAt w q * pair * insertAt w q with hpair'
  have hqw : q ≠ w := fun e => hW2 (e ▸ hq)
  have hwp : w ≠ pair q := fun e => hne _ (by
    have e' := congrArg rot e
    rw [hw, h3] at e'
    exact e'.symm)
  have h0 : pair' (pair q) = w := by
    have hpq : pair q ≠ q := fun e => hout (e.symm ▸ hq)
    simp [hpair', hinv, Equiv.swap_apply_of_ne_of_ne hpq hwp.symm]
  have hinv' : ∀ x, pair' (pair' x) = x := fun x => by simp [hpair', hinv]
  have key := sum_twistClass_insertAt_eq_zero (𝕜 := 𝕜) (pair := pair') (rot := rot)
    (w₀ := pair q) rfl rfl (h3 _) h0 hinv' h3 hne (Finset.singleton_subset_iff.2 hq) hrot
    ⟨hout, hW1, hW2⟩ (fun x hx => ?_)
  · rw [Finset.sum_singleton, twistClass] at key
    rw [← key]
    refine modelClass_congr (Equiv.swap q w) (fun x => ?_) (fun x => ?_)
    · simp [hpair', hw]
    · simp [hw]
  · rw [Finset.mem_sdiff, Finset.mem_singleton] at hx ⊢
    obtain ⟨hxD, hxq⟩ := hx
    obtain ⟨hp, hpne⟩ := hedge x hxD hxq
    have hxw : x ≠ w := fun e => hW2 (e ▸ hxD)
    have hpw : pair x ≠ w := fun e => hW2 (e ▸ hp)
    have hpq : pair x ≠ q := fun e => hout (by rw [← e, hinv]; exact hxD)
    have hval : pair' x = pair x := by
      simp [hpair', Equiv.swap_apply_of_ne_of_ne hxq hxw, Equiv.swap_apply_of_ne_of_ne hpq hpw]
    rw [hval]
    exact ⟨⟨hp, hpq⟩, hpne⟩

end RibbonThreeGraph
