import Canon.Lemmas.Subfactor.ADE.ProfileSpan
import Canon.PrincipalGraph.Dynkin
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.PrincipalGraph.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The weights of a tree with three arms

An angle `x` fits the tree with arms of `p`, `q`, `r` edges when `(L + 1) x < π` for each arm
length `L` and the numbers `sin (L x) / sin ((L + 1) x)` add up to `2 cos x`. Then the tree has a
positive eigenvector with eigenvalue `2 cos x`: it is a string graph with the scalar
`ε = i e^{i x / 2}`, and its norm is `2 cos x`.

## Main definitions

* `Subfactor.ArmAngle`: such an angle.
* `Subfactor.ArmAngle.graph`, `Subfactor.ArmAngle.epsilon`, `Subfactor.ArmAngle.height`.
-/

open Real
open scoped ComplexConjugate

namespace Subfactor

/-- The distance from the first vertex in a tree with three arms. -/
def armHeight (p q : ℕ) (i : ℕ) : ℕ :=
  if i ≤ p + q then i else i - q

/-- Adjacency in the tree with three arms, on natural numbers. -/
def ArmRel (p q i j : ℕ) : Prop :=
  (i + 1 = j ∧ (j ≤ p + q ∨ p + q + 1 ≤ i)) ∨ (i = p ∧ j = p + q + 1) ∨
    (j + 1 = i ∧ (i ≤ p + q ∨ p + q + 1 ≤ j)) ∨ (j = p ∧ i = p + q + 1)

instance (p q i j : ℕ) : Decidable (ArmRel p q i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Adjacency in the tree with three arms is symmetric. -/
theorem ArmRel.symm {p q i j : ℕ} (h : ArmRel p q i j) : ArmRel p q j i := by
  unfold ArmRel at h ⊢
  tauto

/-- Adjacent vertices differ by one in height. -/
theorem ArmRel.step {p q i j : ℕ} (h : ArmRel p q i j) :
    armHeight p q j = armHeight p q i + 1 ∨ armHeight p q i = armHeight p q j + 1 := by
  unfold ArmRel at h
  unfold armHeight
  split_ifs <;> omega

/-- The entry counts of the tree with three arms. -/
theorem threeArmTree_adj (p q r : ℕ) (i j : Fin (p + q + r + 1)) :
    (PointedGraph.threeArmTree p q r).adj i j = if ArmRel p q i j then 1 else 0 := by
  refine (SimpleGraph.adjMatrix_apply _ _ _).trans ?_
  refine if_congr ?_ rfl rfl
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, ArmRel]
  omega

/-- An angle that fits the tree with arms of `p`, `q` and `r` edges. -/
structure ArmAngle (p q r : ℕ) where
  /-- The angle. -/
  x : ℝ
  pos : 0 < x
  lt_pi_div_two : x < π / 2
  lt_first : ((p : ℝ) + 1) * x < π
  lt_second : ((q : ℝ) + 1) * x < π
  lt_third : ((r : ℝ) + 1) * x < π
  branch : sin (p * x) / sin ((p + 1) * x) + sin (q * x) / sin ((q + 1) * x) +
    sin (r * x) / sin ((r + 1) * x) = 2 * cos x

namespace ArmAngle

variable {p q r : ℕ} (A : ArmAngle p q r)

/-- The weight at distance `j` from the branch on an arm of `L` edges. -/
noncomputable def armWeight (L j : ℕ) : ℝ :=
  sin (((L : ℝ) + 1 - j) * A.x) / sin (((L : ℝ) + 1) * A.x)

/-- The weight of a vertex, `0` outside the tree. -/
noncomputable def weight (i : ℕ) : ℝ :=
  if i ≤ p then A.armWeight p (p - i)
  else if i ≤ p + q then A.armWeight q (i - p)
  else if i ≤ p + q + r then A.armWeight r (i - (p + q))
  else 0

/-- The sines in the weights of the arms are positive. -/
theorem sin_pos {L : ℕ} (hL : L = p ∨ L = q ∨ L = r) {j : ℕ} (hj : j ≤ L) :
    0 < sin (((L : ℝ) + 1 - j) * A.x) := by
  have h := A.pos
  have hj' : (j : ℝ) ≤ L := Nat.cast_le.mpr hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine sin_pos_of_pos_of_lt_pi (by nlinarith) ?_
  have : ((L : ℝ) + 1) * A.x < π := by
    rcases hL with rfl | rfl | rfl
    exacts [A.lt_first, A.lt_second, A.lt_third]
  nlinarith

/-- The weights along an arm are positive. -/
theorem armWeight_pos {L : ℕ} (hL : L = p ∨ L = q ∨ L = r) {j : ℕ} (hj : j ≤ L) :
    0 < A.armWeight L j := by
  refine div_pos (A.sin_pos hL hj) ?_
  simpa using A.sin_pos hL (Nat.zero_le L)

/-- The weights of the vertices are positive. -/
theorem weight_pos {i : ℕ} (hi : i < p + q + r + 1) : 0 < A.weight i := by
  unfold weight
  split_ifs with h1 h2 h3
  · exact A.armWeight_pos (L := p) (.inl rfl) (Nat.sub_le p i)
  · exact A.armWeight_pos (L := q) (.inr (.inl rfl)) (by omega)
  · exact A.armWeight_pos (L := r) (.inr (.inr rfl)) (by omega)
  · omega

/-- The weight at the branch is one. -/
theorem armWeight_zero {L : ℕ} (hL : L = p ∨ L = q ∨ L = r) : A.armWeight L 0 = 1 := by
  rw [armWeight, Nat.cast_zero, sub_zero, div_self]
  simpa using (A.sin_pos hL (Nat.zero_le L)).ne'

/-- One step beyond an arm the weight vanishes. -/
theorem armWeight_succ_self (L : ℕ) : A.armWeight L (L + 1) = 0 := by
  simp [armWeight]

/-- The weight next to the branch. -/
theorem armWeight_one (L : ℕ) :
    A.armWeight L 1 = sin (L * A.x) / sin ((L + 1) * A.x) := by
  simp [armWeight]

/-- The three-term relation along an arm. -/
theorem armWeight_add (L j : ℕ) :
    A.armWeight L j + A.armWeight L (j + 2) = 2 * cos A.x * A.armWeight L (j + 1) := by
  simp only [armWeight, ← add_div, ← mul_div_assoc]
  congr 1
  have h1 := sin_add (((L : ℝ) + 1 - (j + 1 : ℕ)) * A.x) A.x
  have h2 := sin_sub (((L : ℝ) + 1 - (j + 1 : ℕ)) * A.x) A.x
  push_cast at h1 h2 ⊢
  rw [show ((L : ℝ) + 1 - j) * A.x = ((L : ℝ) + 1 - (j + 1)) * A.x + A.x by ring,
    show ((L : ℝ) + 1 - (j + 2)) * A.x = ((L : ℝ) + 1 - (j + 1)) * A.x - A.x by ring, h1, h2]
  ring

/-- A sum over at most two neighbours. -/
theorem sum_pair {n : ℕ} {g : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P] {c₁ c₂ : ℕ}
    (hP : ∀ b < n, P b ↔ b = c₁ ∨ b = c₂) (hne : c₁ ≠ c₂) (h1 : n ≤ c₁ → g c₁ = 0)
    (h2 : n ≤ c₂ → g c₂ = 0) :
    ∑ b ∈ Finset.range n, (if P b then g b else 0) = g c₁ + g c₂ := by
  have e : ∀ b ∈ Finset.range n, (if P b then g b else 0) =
      (if b = c₁ then g b else 0) + (if b = c₂ then g b else 0) := by
    intro b hb
    have := hP b (Finset.mem_range.mp hb)
    by_cases hb1 : b = c₁
    · subst hb1
      simp [this, hne]
    · by_cases hb2 : b = c₂
      · rw [if_pos (this.2 (.inr hb2)), if_neg hb1, if_pos hb2, zero_add]
      · rw [if_neg fun h => (this.1 h).elim hb1 hb2, if_neg hb1, if_neg hb2, add_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  congr 1 <;> split_ifs with h <;> first
    | rfl
    | exact (h1 (not_lt.mp h)).symm
    | exact (h2 (not_lt.mp h)).symm

/-- The eigenvector equation. -/
theorem sum_weight {i : ℕ} (hi : i < p + q + r + 1) :
    ∑ b ∈ Finset.range (p + q + r + 1), (if ArmRel p q i b then A.weight b else 0) =
      2 * cos A.x * A.weight i := by
  set n := p + q + r + 1 with hn
  have hout : ∀ c, n ≤ c → A.weight c = 0 := by
    intro c hc
    unfold weight
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hfirst : ∀ t ≤ p, A.weight (p - t) = A.armWeight p t := by
    intro t ht
    unfold weight
    rw [if_pos (by omega), show p - (p - t) = t by omega]
  have hsecond : ∀ t ≤ q, A.weight (p + t) = A.armWeight q t := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [A.armWeight_zero (.inr (.inl rfl))]
      unfold weight
      rw [if_pos (by omega), show p - (p + 0) = 0 by omega, A.armWeight_zero (.inl rfl)]
    · unfold weight
      rw [if_neg (by omega), if_pos (by omega), show p + t - p = t by omega]
  have hthird : ∀ t ≤ r, 1 ≤ t → A.weight (p + q + t) = A.armWeight r t := by
    intro t ht h0
    unfold weight
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show p + q + t - (p + q) = t by omega]
  rcases lt_trichotomy i p with h | rfl | h
  · -- the first arm
    obtain ⟨t, ht, rfl⟩ : ∃ t, t + 1 ≤ p ∧ i = p - (t + 1) :=
      ⟨p - i - 1, by omega, by omega⟩
    rw [hfirst _ ht, ← A.armWeight_add p t]
    by_cases hend : t + 1 = p
    · rw [sum_pair (c₁ := p - t) (c₂ := n + 1)
        (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
        (fun _ => hout _ (by omega)), hout (n + 1) (by omega), hfirst t (by omega),
        show t + 2 = p + 1 by omega, A.armWeight_succ_self]
    · rw [sum_pair (c₁ := p - t) (c₂ := p - (t + 2))
        (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
        (fun _ => hout _ (by omega)), hfirst t (by omega), hfirst (t + 2) (by omega)]
  · -- the branch
    have e : ∀ b ∈ Finset.range n, (if ArmRel i q i b then A.weight b else 0) =
        ((if b + 1 = i then A.weight b else 0) +
          (if b = i + 1 ∧ 1 ≤ q then A.weight b else 0)) +
          (if b = i + q + 1 ∧ 1 ≤ r then A.weight b else 0) := by
      intro b hb
      have hb' := Finset.mem_range.mp hb
      by_cases hR : ArmRel i q i b
      · rw [if_pos hR]
        unfold ArmRel at hR
        split_ifs <;> first | omega | simp
      · rw [if_neg hR]
        unfold ArmRel at hR
        split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have s1 : ∑ b ∈ Finset.range n, (if b + 1 = i then A.weight b else 0) = A.armWeight i 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [A.armWeight_succ_self]
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
      · rw [Finset.sum_eq_single (i - 1) (fun b _ hb => if_neg (by omega))
          (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb), if_pos (by omega),
          hfirst 1 h0]
    have s2 : ∑ b ∈ Finset.range n, (if b = i + 1 ∧ 1 ≤ q then A.weight b else 0) =
        A.armWeight q 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [show A.armWeight q 1 = 0 by
          rw [A.armWeight_one, show (q : ℝ) = 0 by exact_mod_cast h0]; simp]
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
      · rw [Finset.sum_eq_single (i + 1) (fun b _ hb => if_neg (by omega))
          (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb), if_pos ⟨rfl, h0⟩,
          hsecond 1 h0]
    have s3 : ∑ b ∈ Finset.range n, (if b = i + q + 1 ∧ 1 ≤ r then A.weight b else 0) =
        A.armWeight r 1 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [show A.armWeight r 1 = 0 by
          rw [A.armWeight_one, show (r : ℝ) = 0 by exact_mod_cast h0]; simp]
        exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
      · rw [Finset.sum_eq_single (i + q + 1) (fun b _ hb => if_neg (by omega))
          (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb), if_pos ⟨rfl, h0⟩,
          hthird 1 h0 le_rfl]
    rw [s1, s2, s3, A.armWeight_one, A.armWeight_one, A.armWeight_one, A.branch,
      show A.weight i = 1 by
        have := hfirst 0 (Nat.zero_le _)
        rwa [Nat.sub_zero, A.armWeight_zero (.inl rfl)] at this, mul_one]
  · by_cases hq : i ≤ p + q
    · -- the second arm
      obtain ⟨t, ht, rfl⟩ : ∃ t, t + 1 ≤ q ∧ i = p + (t + 1) := ⟨i - p - 1, by omega, by omega⟩
      rw [hsecond _ ht, ← A.armWeight_add q t]
      by_cases hend : t + 1 = q
      · rw [sum_pair (c₁ := p + t) (c₂ := n + 1)
          (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
          (fun _ => hout _ (by omega)), hout (n + 1) (by omega), hsecond t (by omega),
          show t + 2 = q + 1 by omega, A.armWeight_succ_self]
      · rw [sum_pair (c₁ := p + t) (c₂ := p + (t + 2))
          (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
          (fun _ => hout _ (by omega)), hsecond t (by omega), hsecond (t + 2) (by omega)]
    · -- the third arm
      obtain ⟨t, ht, rfl⟩ : ∃ t, t + 1 ≤ r ∧ i = p + q + (t + 1) :=
        ⟨i - (p + q) - 1, by omega, by omega⟩
      rw [hthird _ ht (by omega), ← A.armWeight_add r t]
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [A.armWeight_zero (.inr (.inr rfl))]
        by_cases hend : 1 = r
        · rw [sum_pair (c₁ := p) (c₂ := n + 1)
            (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
            (fun _ => hout _ (by omega)), hout (n + 1) (by omega),
            show A.weight p = 1 by
              have := hfirst 0 (Nat.zero_le _)
              rwa [Nat.sub_zero, A.armWeight_zero (.inl rfl)] at this,
            show 0 + 2 = r + 1 by omega, A.armWeight_succ_self]
        · rw [sum_pair (c₁ := p) (c₂ := p + q + 2)
            (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
            (fun _ => hout _ (by omega)),
            show A.weight p = 1 by
              have := hfirst 0 (Nat.zero_le _)
              rwa [Nat.sub_zero, A.armWeight_zero (.inl rfl)] at this,
            hthird 2 (by omega) (by omega)]
      · by_cases hend : t + 1 = r
        · rw [sum_pair (c₁ := p + q + t) (c₂ := n + 1)
            (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
            (fun _ => hout _ (by omega)), hout (n + 1) (by omega), hthird t (by omega) h0,
            show t + 2 = r + 1 by omega, A.armWeight_succ_self]
        · rw [sum_pair (c₁ := p + q + t) (c₂ := p + q + (t + 2))
            (fun b hb => by unfold ArmRel; omega) (by omega) (fun _ => hout _ (by omega))
            (fun _ => hout _ (by omega)), hthird t (by omega) h0,
            hthird (t + 2) (by omega) (by omega)]

/-- The eigenvalue is positive. -/
theorem two_cos_pos : 0 < 2 * cos A.x :=
  mul_pos two_pos (cos_pos_of_mem_Ioo ⟨by linarith [A.pos, pi_pos], A.lt_pi_div_two⟩)

/-- The tree as a string graph, with the even heights as initial class. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin (p + q + r + 1)
  adj a b := ArmRel p q a.val b.val
  adj_symm h := h.symm
  start a := Even (armHeight p q a.val)
  start_iff_not h := by
    rcases h.step with e | e <;> rw [e, Nat.even_add_one]
    tauto
  μ a := A.weight a.val
  μ_pos a := A.weight_pos a.isLt
  β := 2 * cos A.x
  β_pos := A.two_cos_pos
  sum_μ a := by
    rw [Fin.sum_univ_eq_sum_range (fun b => if ArmRel p q a.val b then A.weight b else 0)]
    exact A.sum_weight a.isLt

/-- The tree with three arms is connected. -/
theorem isConnected : A.graph.IsConnected := by
  suffices h : ∀ m, ∀ a : A.graph.V, armHeight p q a.val = m →
      Relation.ReflTransGen A.graph.adj ⟨0, by omega⟩ a by
    intro a b
    have hsymm : ∀ {c e}, Relation.ReflTransGen A.graph.adj c e →
        Relation.ReflTransGen A.graph.adj e c := fun h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.head (A.graph.adj_symm hbc)
    exact (hsymm (h _ a rfl)).trans (h _ b rfl)
  intro m
  induction m with
  | zero =>
    intro a ha
    have : a = ⟨0, by omega⟩ := Fin.ext (by
      have := a.isLt
      unfold armHeight at ha
      split_ifs at ha <;> simp only <;> omega)
    rw [this]
  | succ m ih =>
    intro a ha
    have := a.isLt
    let b : A.graph.V :=
      ⟨if a.val = p + q + 1 then p else a.val - 1, by split_ifs <;> omega⟩
    have hb : armHeight p q b.val = m ∧ ArmRel p q b.val a.val := by
      simp only [b]
      unfold armHeight ArmRel
      unfold armHeight at ha
      split_ifs at ha ⊢ <;> omega
    exact (ih b hb.1).tail hb.2

/-- The scalar `i e^{i x / 2}`. -/
noncomputable def epsilon : A.graph.EpsilonData where
  ε := Complex.I * Complex.exp ((A.x / 2 : ℝ) * Complex.I)
  conj_eq := by
    rw [map_mul, Complex.conj_I, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_inv, Complex.inv_I, ← Complex.exp_neg, mul_neg]
  ne_zero := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  rel := by
    rw [mul_inv, mul_pow, mul_pow, Complex.I_sq, Complex.inv_I, neg_sq, Complex.I_sq,
      ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h := Complex.two_cos (A.x : ℂ)
    rw [show ((2 * Real.cos A.x : ℝ) : ℂ) = 2 * Complex.cos A.x by push_cast; rfl, h]
    push_cast
    ring_nf

/-- The power of the scalar that the rotation eigenvalue compensates. -/
theorem epsilon_pow (k : ℕ) : A.epsilon.ε ^ (2 * k + 2) =
    (-1) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * ((A.x : ℂ) * Complex.I)) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, epsilon, mul_pow, Complex.I_sq,
    ← Complex.exp_nat_mul, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The height from the first vertex is injective below `k` when no two vertices below `k` are on
different arms. -/
noncomputable def height (k : ℕ) (hk : q = 0 ∨ r = 0 ∨ k ≤ p + 1) :
    StringGraph.HeightData A.graph ⟨0, by omega⟩ k where
  ht a := armHeight p q a.val
  eq_zero_iff a := by
    have := a.isLt
    simp only [Fin.ext_iff]
    unfold armHeight
    split_ifs <;> omega
  step h := h.step
  inj {a b} h hlt := Fin.ext (by
    have := a.isLt
    have := b.isLt
    unfold armHeight at h hlt
    split_ifs at h hlt <;> omega)

/-- The initial class is not empty. -/
theorem nonempty_start : Nonempty {v // A.graph.start v} :=
  ⟨⟨⟨0, by omega⟩, by simp [armHeight]⟩⟩

/-- The norm of the tree. -/
theorem graphNorm_threeArmTree :
    (PointedGraph.threeArmTree p q r).graphNorm = ENNReal.ofReal (2 * cos A.x) := by
  refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector
    (fun w v => ((PointedGraph.threeArmTree p q r).adj w v : ℝ)) _ rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [PointedGraph.adj_comm])
    (fun v => A.weight v.val) (fun v => A.weight_pos v.isLt) fun v => ?_
  simp only [threeArmTree_adj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul]
  exact A.graph.sum_μ v

end ArmAngle

end Subfactor
