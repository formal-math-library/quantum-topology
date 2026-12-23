/-
The word of states that a web writes on a wall, as a matrix.
-/
import Canon.Lemmas.SLnSkein.Deformation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The word of states on a wall

For a component `C` of the boundary, the end points of a web over `C` are ordered by their
heights and so write a word in their states, from the highest to the lowest.  For two states the
image of this word in a small algebra of `2 × 2` matrices, in which the two letters do not
commute, is an invariant of isotopy and is multiplicative for webs one above the other.

## Main definitions

* `Skein.FramedWeb.wallMatrix C W`: this matrix.

## Main results

* `Skein.FramedWeb.Isotopic.wallMatrix_eq`: invariance.
* `Skein.FramedWeb.wallMatrix_union`: multiplicativity.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The matrix of a word in two letters, given by whether the first letter occurs, whether the
second occurs and whether some first letter stands before some second one: `1` for the empty word,
an idempotent for each of the letters, their product for the words in which no first letter stands
before a second one and `0` for the others. -/
def letterMatrix : Bool → Bool → Bool → Matrix (Fin 2) (Fin 2) ℚ
  | false, false, _ => 1
  | true, false, _ => !![0, 1; 0, 1]
  | false, true, _ => !![1, 0; 0, 0]
  | true, true, false => !![0, 1; 0, 0]
  | true, true, true => 0

/-- The matrices multiply as the words do. -/
theorem letterMatrix_mul (a b c a' b' c' : Bool) (h : c = true → a = true ∧ b = true)
    (h' : c' = true → a' = true ∧ b' = true) :
    letterMatrix a b c * letterMatrix a' b' c' =
      letterMatrix (a || a') (b || b') (c || c' || a && b') := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    first
    | (simp_all; done)
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [letterMatrix, Matrix.mul_apply, Fin.sum_univ_two])

namespace FramedWeb

/-- The web has an end with the state `k` over the component `C` of the boundary. -/
def HasEndOn (C : Set S) (k : Fin n) (W : FramedWeb I S n) : Prop :=
  ∃ p ∈ W.states k, connectedComponentIn (I.boundary S) p.1 = C

/-- Over `C` some end with the state `i` is higher than some end with the state `j`. -/
def HasAboveOn (C : Set S) (i j : Fin n) (W : FramedWeb I S n) : Prop :=
  ∃ p ∈ W.states i, connectedComponentIn (I.boundary S) p.1 = C ∧
    ∃ q ∈ W.states j, connectedComponentIn (I.boundary S) q.1 = C ∧ q.2 < p.2

open Classical in
/-- The matrix of the word of the states `0` and `1` over `C`, read from above. -/
def wallMatrix (C : Set S) (W : FramedWeb I S 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  letterMatrix (decide (W.HasEndOn C 0)) (decide (W.HasEndOn C 1)) (decide (W.HasAboveOn C 0 1))

/-- End points lie on the web and over the boundary. -/
theorem mem_carrier_boundary (W : FramedWeb I S n) {k : Fin n} {p : S × ℝ}
    (hp : p ∈ W.states k) : p ∈ W.carrier ∧ p.1 ∈ I.boundary S := by
  obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := W.exists_param
  rw [hs] at hp
  obtain ⟨hb, ⟨j, b⟩, rfl, -⟩ := hp
  refine ⟨?_, hb⟩
  rw [carrier, hf]
  refine ⟨_, Or.inr (mem_iUnion.2 ⟨j, endTime b, ?_, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
  cases b <;> simp [endTime]

/-- The empty web writes the empty word. -/
theorem wallMatrix_empty (C : Set S) : (∅ : FramedWeb I S 2).wallMatrix C = 1 := by
  have h : ∀ k, ¬ (∅ : FramedWeb I S 2).HasEndOn C k := fun k ⟨_, hp, _⟩ => hp
  simp [wallMatrix, h, letterMatrix]

/-- One isotopy step keeps the ends and their order over each component of the boundary. -/
theorem Deformation.hasEndOn_iff [T2Space S] (hn : 2 ≤ n) (hb : _root_.IsClosed (I.boundary S))
    {W W' : FramedWeb I S n} (h : W.Deformation W') (C : Set S) :
    (∀ k, W.HasEndOn C k ↔ W'.HasEndOn C k) ∧
      ∀ i j, i ≠ j → (W.HasAboveOn C i j ↔ W'.HasAboveOn C i j) := by
  obtain ⟨nC, nE, c, e, s, -, he, hw, -, -, hs, -, -, hs'⟩ := h
  have ht : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hcont : ∀ z : Fin nE × Bool, Continuous fun u => (endFrame (e u) z).proj := fun z =>
    (he z.1).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨trivial, ht z.2⟩
  have h01 : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, ((endFrame (e 0) x).proj.1 ∈ I.boundary S ↔
      (endFrame (e u) x).proj.1 ∈ I.boundary S) := fun x u hu =>
    boundary_iff_of_family hn (fun j => (he j).1) hw hb x hu
  have hwall : ∀ x, (endFrame (e 0) x).proj.1 ∈ I.boundary S → ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn (I.boundary S) (endFrame (e u) x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame (e 0) x).proj.1 := fun x hx u hu =>
    (connectedComponentIn_eq ((isPreconnected_Icc.image _
      (continuous_fst.comp (hcont x)).continuousOn).subset_connectedComponentIn
        ⟨0, by simp, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact (h01 x v hv).1 hx) ⟨u, hu, rfl⟩)).symm
  have hord : ∀ x y, x ≠ y → (endFrame (e 0) x).proj.1 ∈ I.boundary S →
      (endFrame (e 0) y).proj.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) (endFrame (e 0) x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame (e 0) y).proj.1 →
      ((endFrame (e 0) x).proj.2 < (endFrame (e 0) y).proj.2 ↔
        (endFrame (e 1) x).proj.2 < (endFrame (e 1) y).proj.2) := by
    intro x y hne hx hy hxy
    have hne' : ∀ u ∈ Icc (0 : ℝ) 1, (endFrame (e u) x).proj.2 ≠ (endFrame (e u) y).proj.2 :=
      fun u hu h => by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := hw u hu
      exact hne (h7 x y ((h01 x u hu).1 hx) ((h01 y u hu).1 hy)
        (by rw [hwall x hx u hu, hwall y hy u hu, hxy]) h)
    have hc : ∀ z, ContinuousOn (fun u => (endFrame (e u) z).proj.2) (Icc (0 : ℝ) 1) := fun z =>
      (continuous_snd.comp (hcont z)).continuousOn
    constructor <;> intro h <;> by_contra h' <;> rw [not_lt] at h'
    · obtain ⟨u, hu, hu'⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (hc x) (hc y) h.le h'
      exact hne' u hu hu'
    · obtain ⟨u, hu, hu'⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (hc y) (hc x) h' h.le
      exact hne' u hu hu'.symm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  simp only [HasEndOn, HasAboveOn, hs, hs']
  refine ⟨fun k => ⟨?_, ?_⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨hx, x, rfl, hk⟩, hC⟩
    exact ⟨_, ⟨(h01 x 1 h1).1 hx, x, rfl, hk⟩, (hwall x hx 1 h1).trans hC⟩
  · rintro ⟨_, ⟨hx, x, rfl, hk⟩, hC⟩
    have hx0 := (h01 x 1 h1).2 hx
    exact ⟨_, ⟨hx0, x, rfl, hk⟩, (hwall x hx0 1 h1).symm.trans hC⟩
  · rintro ⟨_, ⟨hx, x, rfl, hk⟩, hC, _, ⟨hy, y, rfl, hk'⟩, hC', hlt⟩
    exact ⟨_, ⟨(h01 x 1 h1).1 hx, x, rfl, hk⟩, (hwall x hx 1 h1).trans hC, _,
      ⟨(h01 y 1 h1).1 hy, y, rfl, hk'⟩, (hwall y hy 1 h1).trans hC',
      (hord y x (fun e => hij (hk.symm.trans (e ▸ hk'))) hy hx (hC'.trans hC.symm)).1 hlt⟩
  · rintro ⟨_, ⟨hx, x, rfl, hk⟩, hC, _, ⟨hy, y, rfl, hk'⟩, hC', hlt⟩
    have hx0 := (h01 x 1 h1).2 hx
    have hy0 := (h01 y 1 h1).2 hy
    have hCx := (hwall x hx0 1 h1).symm.trans hC
    have hCy := (hwall y hy0 1 h1).symm.trans hC'
    exact ⟨_, ⟨hx0, x, rfl, hk⟩, hCx, _, ⟨hy0, y, rfl, hk'⟩, hCy,
      (hord y x (fun e => hij (hk.symm.trans (e ▸ hk'))) hy0 hx0 (hCy.trans hCx.symm)).2 hlt⟩

/-- Isotopic webs write the same word. -/
theorem Isotopic.wallMatrix_eq [T2Space S] (hb : _root_.IsClosed (I.boundary S))
    {W W' : FramedWeb I S 2} (h : W.Isotopic W') (C : Set S) :
    W.wallMatrix C = W'.wallMatrix C := by
  induction h with
  | rel _ _ h =>
    obtain ⟨h₁, h₂⟩ := Deformation.hasEndOn_iff le_rfl hb h C
    show letterMatrix _ _ _ = letterMatrix _ _ _
    exact congr (congr (congrArg letterMatrix (decide_eq_decide.2 (h₁ 0)))
      (decide_eq_decide.2 (h₁ 1))) (decide_eq_decide.2 (h₂ 0 1 (by decide)))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The word of a union of a web at positive and one at negative heights is the product. -/
theorem wallMatrix_union {U₁ U₂ W : FramedWeb I S 2} (h₁ : ∀ z ∈ U₁.carrier, 0 < z.2)
    (h₂ : ∀ z ∈ U₂.carrier, z.2 < 0) (hs : ∀ k, W.states k = U₁.states k ∪ U₂.states k)
    (C : Set S) : W.wallMatrix C = U₁.wallMatrix C * U₂.wallMatrix C := by
  classical
  have hE : ∀ k, W.HasEndOn C k ↔ U₁.HasEndOn C k ∨ U₂.HasEndOn C k := fun k => by
    simp only [HasEndOn, hs, mem_union]
    grind
  have hA : W.HasAboveOn C 0 1 ↔
      (U₁.HasAboveOn C 0 1 ∨ U₂.HasAboveOn C 0 1) ∨ U₁.HasEndOn C 0 ∧ U₂.HasEndOn C 1 := by
    simp only [HasAboveOn, HasEndOn, hs, mem_union]
    constructor
    · rintro ⟨p, hp | hp, hC, q, hq | hq, hC', hlt⟩
      · exact .inl (.inl ⟨p, hp, hC, q, hq, hC', hlt⟩)
      · exact .inr ⟨⟨p, hp, hC⟩, q, hq, hC'⟩
      · exact absurd hlt ((h₂ p (mem_carrier_boundary _ hp).1).trans
          (h₁ q (mem_carrier_boundary _ hq).1)).not_gt
      · exact .inl (.inr ⟨p, hp, hC, q, hq, hC', hlt⟩)
    · rintro ((⟨p, hp, hC, q, hq, hC', hlt⟩ | ⟨p, hp, hC, q, hq, hC', hlt⟩) |
        ⟨⟨p, hp, hC⟩, q, hq, hC'⟩)
      · exact ⟨p, .inl hp, hC, q, .inl hq, hC', hlt⟩
      · exact ⟨p, .inr hp, hC, q, .inr hq, hC', hlt⟩
      · exact ⟨p, .inl hp, hC, q, .inr hq, hC',
          (h₂ q (mem_carrier_boundary _ hq).1).trans (h₁ p (mem_carrier_boundary _ hp).1)⟩
  have hi : ∀ V : FramedWeb I S 2, V.HasAboveOn C 0 1 → V.HasEndOn C 0 ∧ V.HasEndOn C 1 :=
    fun V ⟨p, hp, hC, q, hq, hC', _⟩ => ⟨⟨p, hp, hC⟩, q, hq, hC'⟩
  rw [wallMatrix, wallMatrix, wallMatrix, letterMatrix_mul _ _ _ _ _ _ (by simpa using hi U₁)
    (by simpa using hi U₂)]
  simp only [hE, hA, Bool.decide_or, Bool.decide_and]

end FramedWeb

end Skein

end
