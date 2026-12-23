import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Edgewise subdivision and cocycles on straight simplices

A tetrahedron with ordered vertices is cut at the midpoints of its edges into eight, each again a
path whose steps are halved, so that an iterate keeps the number of simplices times the cube of
their size. A cocycle on tuples differs from its subdivision by a coboundary, so one that is of
less than cubic size on small simplices adds up to nothing over an invariant cycle.

## Main results

* `Canon.CocycleSubdivision.sum_mul_eq_zero_of_small`
-/

noncomputable section

open Finset

namespace Canon.CocycleSubdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
  {δ : (Fin 4 → E) → ℝ}

/-- The average of two vectors. -/
def halfway (a b : E) : E := (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b

theorem halfway_mem (hK : Convex ℝ K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) : halfway a b ∈ K :=
  hK ha hb (by norm_num) (by norm_num) (by norm_num)

/-- The eight pieces of an ordered tetrahedron. -/
def childTuple (y : Fin 4 → E) : Fin 8 → Fin 4 → E
  | 0 => ![y 0, halfway (y 0) (y 1), halfway (y 0) (y 2), halfway (y 0) (y 3)]
  | 1 => ![halfway (y 0) (y 1), y 1, halfway (y 1) (y 2), halfway (y 1) (y 3)]
  | 2 => ![halfway (y 0) (y 2), halfway (y 1) (y 2), y 2, halfway (y 2) (y 3)]
  | 3 => ![halfway (y 0) (y 3), halfway (y 1) (y 3), halfway (y 2) (y 3), y 3]
  | 4 => ![halfway (y 0) (y 1), halfway (y 0) (y 2), halfway (y 1) (y 2), halfway (y 1) (y 3)]
  | 5 => ![halfway (y 0) (y 1), halfway (y 0) (y 2), halfway (y 0) (y 3), halfway (y 1) (y 3)]
  | 6 => ![halfway (y 0) (y 2), halfway (y 1) (y 2), halfway (y 1) (y 3), halfway (y 2) (y 3)]
  | 7 => ![halfway (y 0) (y 2), halfway (y 0) (y 3), halfway (y 1) (y 3), halfway (y 2) (y 3)]

/-- The orientations of the eight pieces. -/
def childSign : Fin 8 → ℝ
  | 4 | 6 => -1
  | _ => 1

/-- The four pieces of an ordered triangle. -/
def childTriangle (t : Fin 3 → E) : Fin 4 → Fin 3 → E
  | 0 => ![t 0, halfway (t 0) (t 1), halfway (t 0) (t 2)]
  | 1 => ![halfway (t 0) (t 1), t 1, halfway (t 1) (t 2)]
  | 2 => ![halfway (t 0) (t 2), halfway (t 1) (t 2), t 2]
  | 3 => ![halfway (t 0) (t 1), halfway (t 0) (t 2), halfway (t 1) (t 2)]

/-- A function of tetrahedra, subdivided. -/
def subdivide (δ : (Fin 4 → E) → ℝ) (y : Fin 4 → E) : ℝ := ∑ j, childSign j * δ (childTuple y j)

/-- A function of triangles, subdivided. -/
def subdivideFace (η : (Fin 3 → E) → ℝ) (t : Fin 3 → E) : ℝ :=
  η (childTriangle t 0) + η (childTriangle t 1) + η (childTriangle t 2) - η (childTriangle t 3)

/-- The sum over the faces with signs. -/
def faceSum (η : (Fin 3 → E) → ℝ) (y : Fin 4 → E) : ℝ :=
  η ![y 1, y 2, y 3] - η ![y 0, y 2, y 3] + η ![y 0, y 1, y 3] - η ![y 0, y 1, y 2]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem faceSum_eq_sum (η : (Fin 3 → E) → ℝ) (y : Fin 4 → E) :
    faceSum η y = ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * η (y ∘ i.succAbove) := by
  have e0 : y ∘ (0 : Fin 4).succAbove = ![y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
  have e1 : y ∘ (1 : Fin 4).succAbove = ![y 0, y 2, y 3] := by funext k; fin_cases k <;> rfl
  have e2 : y ∘ (2 : Fin 4).succAbove = ![y 0, y 1, y 3] := by funext k; fin_cases k <;> rfl
  have e3 : y ∘ (3 : Fin 4).succAbove = ![y 0, y 1, y 2] := by funext k; fin_cases k <;> rfl
  rw [faceSum, Fin.sum_univ_four, e0, e1, e2, e3]
  norm_num
  ring

/-- Subdividing commutes with the sum over the faces. -/
theorem subdivide_faceSum (η : (Fin 3 → E) → ℝ) (y : Fin 4 → E) :
    subdivide (faceSum η) y = faceSum (subdivideFace η) y := by
  simp [subdivide, faceSum, subdivideFace, childTriangle, childTuple, childSign,
    Fin.sum_univ_eight]
  ring

theorem childTuple_mem (hK : Convex ℝ K) {y : Fin 4 → E} (hy : ∀ i, y i ∈ K) (j : Fin 8)
    (i : Fin 4) : childTuple y j i ∈ K := by
  fin_cases j <;> fin_cases i <;> first | exact hy _ | exact halfway_mem hK (hy _) (hy _)

theorem childTriangle_mem (hK : Convex ℝ K) {t : Fin 3 → E} (ht : ∀ i, t i ∈ K) (j : Fin 4)
    (i : Fin 3) : childTriangle t j i ∈ K := by
  fin_cases j <;> fin_cases i <;> first | exact ht _ | exact halfway_mem hK (ht _) (ht _)

/-- The pieces have halved steps. -/
theorem norm_childTuple_step {y : Fin 4 → E} {h : ℝ}
    (hh : ∀ i : Fin 3, ‖y i.succ - y i.castSucc‖ ≤ h) (j : Fin 8) (i : Fin 3) :
    ‖childTuple y j i.succ - childTuple y j i.castSucc‖ ≤ h / 2 := by
  have s1 : ∀ a b c : E, halfway a c - halfway a b = (2⁻¹ : ℝ) • (c - b) := fun a b c => by
    simp only [halfway]; module
  have s2 : ∀ a b c : E, halfway c b - halfway a b = (2⁻¹ : ℝ) • (c - a) := fun a b c => by
    simp only [halfway]; module
  have s3 : ∀ a b : E, b - halfway a b = (2⁻¹ : ℝ) • (b - a) := fun a b => by
    simp only [halfway]; module
  have s4 : ∀ a b : E, halfway a b - a = (2⁻¹ : ℝ) • (b - a) := fun a b => by
    simp only [halfway]; module
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, childTuple y j i.succ - childTuple y j i.castSucc =
      (2⁻¹ : ℝ) • (y k.succ - y k.castSucc) := by
    refine ⟨(![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![0, 2, 1],
      ![2, 0, 1]] : Fin 8 → Fin 3 → Fin 3) j i, ?_⟩
    fin_cases j <;> fin_cases i <;>
      first | exact s4 _ _ | exact s3 _ _ | exact s2 _ _ _ | exact s1 _ _ _
  rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith [hh k]

/-- The failure of a cocycle to be additive on the subdivided triangle, seen from a point. -/
def coneDefect (δ : (Fin 4 → E) → ℝ) (p : E) (t : Fin 3 → E) : ℝ :=
  let a := t 0; let b := t 1; let c := t 2
  δ ![p, a, halfway a b, halfway a c] + δ ![p, halfway a b, b, halfway b c] +
    δ ![p, halfway a c, halfway b c, c] - δ ![p, halfway a b, halfway a c, halfway b c] -
      δ ![p, a, b, c] - δ ![p, b, halfway b c, c] + δ ![p, a, halfway a c, c] -
        δ ![p, a, halfway a b, b]

/-- The cocycle relation on five points of a set, written out. -/
def IsTupleCocycle (K : Set E) (δ : (Fin 4 → E) → ℝ) : Prop :=
  ∀ a b c d e, a ∈ K → b ∈ K → c ∈ K → d ∈ K → e ∈ K →
    δ ![b, c, d, e] - δ ![a, c, d, e] + δ ![a, b, d, e] - δ ![a, b, c, e] + δ ![a, b, c, d] = 0

/-- The defect does not depend on the point. -/
theorem coneDefect_eq (hK : Convex ℝ K) (hδ : IsTupleCocycle K δ) {p q : E} (hp : p ∈ K)
    (hq : q ∈ K) {t : Fin 3 → E} (ht : ∀ i, t i ∈ K) : coneDefect δ p t = coneDefect δ q t := by
  have hm := fun i j => halfway_mem hK (ht i) (ht j)
  have h1 := hδ p q _ _ _ hp hq (ht 0) (hm 0 1) (hm 0 2)
  have h2 := hδ p q _ _ _ hp hq (hm 0 1) (ht 1) (hm 1 2)
  have h3 := hδ p q _ _ _ hp hq (hm 0 2) (hm 1 2) (ht 2)
  have h4 := hδ p q _ _ _ hp hq (hm 0 1) (hm 0 2) (hm 1 2)
  have h5 := hδ p q _ _ _ hp hq (ht 0) (ht 1) (ht 2)
  have h6 := hδ p q _ _ _ hp hq (ht 1) (hm 1 2) (ht 2)
  have h7 := hδ p q _ _ _ hp hq (ht 0) (hm 0 2) (ht 2)
  have h8 := hδ p q _ _ _ hp hq (ht 0) (hm 0 1) (ht 1)
  simp only [coneDefect]
  linarith

/-- A cocycle differs from its subdivision by a coboundary. -/
theorem subdivide_sub_self (hK : Convex ℝ K) (hδ : IsTupleCocycle K δ) {y : Fin 4 → E}
    (hy : ∀ i, y i ∈ K) :
    subdivide δ y - δ y = faceSum (fun t => coneDefect δ (t 0) t) y := by
  have hc : ∀ x : Fin 4 → E, (∀ i, x i ∈ K) → δ x =
      δ ![y 0, x 1, x 2, x 3] - δ ![y 0, x 0, x 2, x 3] + δ ![y 0, x 0, x 1, x 3] -
        δ ![y 0, x 0, x 1, x 2] := fun x hx => by
    have h := hδ (y 0) _ _ _ _ (hy 0) (hx 0) (hx 1) (hx 2) (hx 3)
    have e : x = ![x 0, x 1, x 2, x 3] := by funext k; fin_cases k <;> rfl
    rw [← e] at h
    linarith
  have h0 := coneDefect_eq hK hδ (hy 0) (hy 1) (t := ![y 1, y 2, y 3])
    (by intro i; fin_cases i <;> simp [hy])
  have hy' := hc y hy
  simp only [subdivide, Fin.sum_univ_eight, hc _ (childTuple_mem hK hy _)]
  simp [faceSum, childTuple, childSign, coneDefect] at h0 hy' ⊢
  linarith

/-- A function of tetrahedra, subdivided repeatedly. -/
def subdivideIter (δ : (Fin 4 → E) → ℝ) : ℕ → (Fin 4 → E) → ℝ
  | 0 => δ
  | n + 1 => subdivide (subdivideIter δ n)

/-- A function of triangles, subdivided repeatedly. -/
def subdivideFaceIter (η : (Fin 3 → E) → ℝ) : ℕ → (Fin 3 → E) → ℝ
  | 0 => η
  | n + 1 => subdivideFace (subdivideFaceIter η n)

/-- A further subdivision changes a cocycle by the coboundary of a subdivided defect. -/
theorem subdivideIter_succ_sub (hK : Convex ℝ K) (hδ : IsTupleCocycle K δ) (n : ℕ) :
    ∀ {y : Fin 4 → E}, (∀ i, y i ∈ K) → subdivideIter δ (n + 1) y - subdivideIter δ n y =
      faceSum (subdivideFaceIter (fun t => coneDefect δ (t 0) t) n) y := by
  induction n with
  | zero => exact fun hy => subdivide_sub_self hK hδ hy
  | succ n ih =>
    intro y hy
    simp only [subdivideIter, subdivideFaceIter, ← subdivide_faceSum]
    simp only [subdivide, ← sum_sub_distrib, ← mul_sub]
    exact sum_congr rfl fun j _ => congrArg _ (ih (childTuple_mem hK hy j))

/-- A function of less than cubic size on small simplices stays small when subdivided. -/
theorem abs_subdivideIter_le (hK : Convex ℝ K) {ε h₀ : ℝ}
    (hsmall : ∀ y : Fin 4 → E, (∀ i, y i ∈ K) → ∀ h, 0 < h → h ≤ h₀ →
      (∀ i : Fin 3, ‖y i.succ - y i.castSucc‖ ≤ h) → |δ y| ≤ ε * h ^ 3) (n : ℕ) :
    ∀ (y : Fin 4 → E), (∀ i, y i ∈ K) → ∀ h, 0 < h → h / 2 ^ n ≤ h₀ →
      (∀ i : Fin 3, ‖y i.succ - y i.castSucc‖ ≤ h) → |subdivideIter δ n y| ≤ ε * h ^ 3 := by
  induction n with
  | zero => exact fun y hy h hh hn hs => hsmall y hy h hh (by simpa using hn) hs
  | succ n ih =>
    intro y hy h hh hn hs
    have hj : ∀ j, |childSign j * subdivideIter δ n (childTuple y j)| ≤ ε * (h / 2) ^ 3 :=
        fun j => by
      have habs : |childSign j| = 1 := by fin_cases j <;> simp [childSign]
      rw [abs_mul, habs, one_mul]
      refine ih _ (childTuple_mem hK hy j) _ (by linarith) ?_ fun i => norm_childTuple_step hs j i
      rwa [div_div, ← pow_succ']
    rw [subdivideIter, subdivide]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hj j).trans_eq ?_)
    simp
    ring

/-- A cocycle of less than cubic size on small simplices adds up to nothing over tetrahedra whose
sum over the faces vanishes on the invariant functions. -/
theorem sum_mul_eq_zero_of_small {ι : Type*} {Γ : Type*} (A : Γ → E →ₗ[ℝ] E) (hK : Convex ℝ K)
    (hδ : IsTupleCocycle K δ) (hinv : ∀ γ (y : Fin 4 → E), (∀ i, y i ∈ K) → δ (A γ ∘ y) = δ y)
    {K₀ : Set E} (hK₀ : Convex ℝ K₀) (hK₀K : K₀ ⊆ K)
    (hsmall : ∀ ε > 0, ∃ h₀ > 0, ∀ y : Fin 4 → E, (∀ i, y i ∈ K₀) → ∀ h, 0 < h → h ≤ h₀ →
      (∀ i : Fin 3, ‖y i.succ - y i.castSucc‖ ≤ h) → |δ y| ≤ ε * h ^ 3)
    {s : Finset ι} {k : ι → ℝ} {y : ι → Fin 4 → E} (hy : ∀ a ∈ s, ∀ i, y a i ∈ K₀)
    (hcycle : ∀ η : (Fin 3 → E) → ℝ,
      (∀ γ (t : Fin 3 → E), (∀ i, t i ∈ K) → η (A γ ∘ t) = η t) →
        ∑ a ∈ s, k a * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * η (y a ∘ i.succAbove) = 0) :
    ∑ a ∈ s, k a * δ (y a) = 0 := by
  have hA : ∀ γ (a b : E), A γ (halfway a b) = halfway (A γ a) (A γ b) := fun γ a b => by
    simp [halfway]
  have hη : ∀ γ (t : Fin 3 → E), (∀ i, t i ∈ K) → ∀ n,
      subdivideFaceIter (fun t => coneDefect δ (t 0) t) n (A γ ∘ t) =
        subdivideFaceIter (fun t => coneDefect δ (t 0) t) n t := by
    intro γ t ht n
    induction n generalizing t with
    | zero =>
      have hm := fun i j => halfway_mem hK (ht i) (ht j)
      have hd : ∀ p a b c, p ∈ K → a ∈ K → b ∈ K → c ∈ K →
          δ ![A γ p, A γ a, A γ b, A γ c] = δ ![p, a, b, c] := fun p a b c h1 h2 h3 h4 => by
        rw [← hinv γ ![p, a, b, c] (by intro i; fin_cases i <;> assumption)]
        congr 1
        funext i
        fin_cases i <;> rfl
      simp only [subdivideFaceIter, coneDefect, Function.comp_apply, ← hA]
      simp only [hd, ht, hm]
    | succ n ih =>
      have e : ∀ j, childTriangle (A γ ∘ t) j = A γ ∘ childTriangle t j := fun j => by
        funext i
        fin_cases j <;> fin_cases i <;> simp [childTriangle, hA]
      simp only [subdivideFaceIter, subdivideFace, e,
        fun j => ih _ (childTriangle_mem hK ht j)]
  have hn : ∀ n, ∑ a ∈ s, k a * subdivideIter δ n (y a) = ∑ a ∈ s, k a * δ (y a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans (sum_congr rfl fun a ha => ?_) (hcycle _ fun γ t ht => hη γ t ht n)
      rw [← faceSum_eq_sum, ← subdivideIter_succ_sub hK hδ n fun i => hK₀K (hy a ha i), mul_sub]
  set M := (∑ a ∈ s, ∑ i : Fin 3, ‖y a i.succ - y a i.castSucc‖) + 1 with hM
  have hM0 : 0 < M := add_pos_of_nonneg_of_pos
    (sum_nonneg fun a _ => sum_nonneg fun i _ => norm_nonneg _) one_pos
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ a ∈ s, |k a|) * M ^ 3 + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ add_pos_of_nonneg_of_pos
    (mul_nonneg (sum_nonneg fun a _ => abs_nonneg _) (pow_nonneg hM0.le 3)) one_pos
  obtain ⟨h₀, hh₀, hb⟩ := hsmall (ε / c) (div_pos hε hc0)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (M / h₀) one_lt_two
  have hlevel : M / 2 ^ n ≤ h₀ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hh₀] at hn'
    linarith
  rw [← hn n, zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun a => |k a| * (ε / c * M ^ 3))
    fun a ha => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_subdivideIter_le hK₀ hb n _ (hy a ha) M hM0 hlevel
      fun i => ?_) (abs_nonneg _)
    have h1 := single_le_sum (f := fun i : Fin 3 => ‖y a i.succ - y a i.castSucc‖)
      (fun j _ => norm_nonneg _) (mem_univ i)
    have h2 := single_le_sum (f := fun a => ∑ i : Fin 3, ‖y a i.succ - y a i.castSucc‖)
      (fun b _ => sum_nonneg fun j _ => norm_nonneg _) ha
    simp only [hM] at h1 h2 ⊢
    linarith
  · rw [← Finset.sum_mul]
    calc (∑ a ∈ s, |k a|) * (ε / c * M ^ 3) = ε * ((c - 1) / c) := by rw [hc]; ring
      _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [div_le_one hc0]
          linarith
      _ = ε := mul_one ε

end Canon.CocycleSubdivision

end
