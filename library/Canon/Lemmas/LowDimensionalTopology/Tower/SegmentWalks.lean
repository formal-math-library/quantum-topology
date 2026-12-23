/-
Walks along segments through the cells of finitely many affine functions.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMoves
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Walks along segments

A convex set is divided by finitely many affine functions, and every point has a vertex so that
the vertices of three points of one closed cell make a face.  A walk along a segment follows the
vertices of increasing points of it, two successive ones in one cell.  Two such walks of a segment
are joined by moves in their lengths, and round a triangle of the set the walks are joined by
exponentially many moves in the number of functions.

## Main definitions

* `LowDimensionalTopology.Tower.SameSigns`, `LowDimensionalTopology.Tower.IsSegmentWalk`.

## Main results

* `LowDimensionalTopology.Tower.exists_isSegmentWalk`, `LowDimensionalTopology.Tower.IsSegmentWalk.moves`.
* `LowDimensionalTopology.Tower.IsSegmentWalk.triangle`: the moves round a triangle.
-/

open Set

namespace LowDimensionalTopology.Tower

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
  {φ : ι → E →ᵃ[ℝ] ℝ} {F : V → V → V → Prop} {ν : E → V} {C : Set E}

/-- Two points lie in one closed cell of the functions. -/
def SameSigns (φ : ι → E →ᵃ[ℝ] ℝ) (a b : E) : Prop :=
  ∀ i, 0 ≤ φ i a * φ i b

/-- The parameters `L` increase from `a` to `b`, successive ones in one cell along `γ`. -/
def IsSignChain (φ : ι → E →ᵃ[ℝ] ℝ) (γ : ℝ → E) : ℝ → ℝ → List ℝ → Prop
  | a, b, [] => a = b
  | a, b, c :: L => a ≤ c ∧ SameSigns φ (γ a) (γ c) ∧ IsSignChain φ γ c b L

/-- The vertices along a chain of at most `n` steps on the segment from `x` to `y`. -/
def IsSegmentWalk (φ : ι → E →ᵃ[ℝ] ℝ) (ν : E → V) (n : ℕ) (x y : E) (w : List V) : Prop :=
  ∃ L : List ℝ, IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) 0 1 L ∧ L.length ≤ n ∧
    w = (0 :: L).map (ν ∘ AffineMap.lineMap (k := ℝ) x y)

/-- The value of an affine function along a segment. -/
theorem apply_onSegment (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (AffineMap.lineMap x y t) = (1 - t) * f x + t * f y := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rfl

/-- A point between two points of one cell is in their cell. -/
theorem SameSigns.lineMap {a b : E} (h : SameSigns φ a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SameSigns φ a (AffineMap.lineMap a b t) ∧ SameSigns φ (AffineMap.lineMap a b t) b := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · rw [apply_onSegment]
      nlinarith [h i, ht.1, ht.2, mul_self_nonneg (φ i a), mul_self_nonneg (φ i b)]

/-- A point between two points of a segment. -/
theorem lineMap_of_mem (x y : E) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y c =
      AffineMap.lineMap (AffineMap.lineMap (k := ℝ) x y a) (AffineMap.lineMap x y b) t := by
  rcases (hac.trans hcb).lt_or_eq with h | h
  · refine ⟨(c - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hac) (sub_nonneg.2 h.le),
      (div_le_one (sub_pos.2 h)).2 (by linarith)⟩, ?_⟩
    have e : AffineMap.lineMap (k := ℝ) a b ((c - a) / (b - a)) = c := by
      rw [AffineMap.lineMap_apply_module]
      have : b - a ≠ 0 := (sub_pos.2 h).ne'
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [← AffineMap.apply_lineMap, e]
  · obtain rfl : c = a := le_antisymm (hcb.trans h.ge) hac
    exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [← h]; simp⟩

/-- A chain increases. -/
theorem IsSignChain.le {γ : ℝ → E} : ∀ {a b : ℝ} {L : List ℝ}, IsSignChain φ γ a b L → a ≤ b
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, h => h.1.trans h.2.2.le

/-- Chains in a row. -/
theorem IsSignChain.append {γ : ℝ → E} : ∀ {a b c : ℝ} {L M : List ℝ},
    IsSignChain φ γ a b L → IsSignChain φ γ b c M → IsSignChain φ γ a c (L ++ M)
  | a, b, c, [], M, h, h' => by
    obtain rfl : a = b := h
    exact h'
  | _, _, _, _ :: _, _, h, h' => ⟨h.1, h.2.1, h.2.2.append h'⟩

/-- A chain under an increasing change of parameter. -/
theorem IsSignChain.reparam {γ γ' : ℝ → E} {σ : ℝ → ℝ} (hσ : Monotone σ)
    (hγ : ∀ s, γ' (σ s) = γ s) : ∀ {a b : ℝ} {L : List ℝ},
      IsSignChain φ γ a b L → IsSignChain φ γ' (σ a) (σ b) (L.map σ)
  | _, _, [], h => congrArg σ h
  | _, _, _ :: _, h => ⟨hσ h.1, by rw [hγ, hγ]; exact h.2.1, h.2.2.reparam hσ hγ⟩

/-- The last parameter of a chain. -/
theorem IsSignChain.getLast? {γ : ℝ → E} : ∀ {a b : ℝ} {L : List ℝ},
    IsSignChain φ γ a b L → (a :: L).getLast? = some b
  | a, b, [], h => by
    obtain rfl : a = b := h
    rfl
  | _, _, _ :: _, h => by rw [List.getLast?_cons_cons]; exact h.2.2.getLast?

/-- The parameters of a chain lie between its ends. -/
theorem IsSignChain.mem_Icc {γ : ℝ → E} : ∀ {a b : ℝ} {L : List ℝ},
    IsSignChain φ γ a b L → ∀ {t : ℝ}, t ∈ a :: L → t ∈ Icc a b
  | a, b, [], h, t, ht => by
    obtain rfl : a = b := h
    simp_all
  | a, b, c :: L, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨le_rfl, h.le⟩
    · exact Icc_subset_Icc h.1 le_rfl (h.2.2.mem_Icc ht)

/-- Successive parameters of a chain are related as points of one cell. -/
theorem IsSignChain.isChain {γ : ℝ → E} {R : ℝ → ℝ → Prop} : ∀ {a b : ℝ} {L : List ℝ},
    (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, SameSigns φ (γ u) (γ v) → R u v) →
      IsSignChain φ γ a b L → (a :: L).IsChain R
  | _, _, [], _, _ => List.isChain_singleton _
  | a, _, c :: _, hR, h => List.isChain_cons_cons.2
      ⟨hR a ⟨le_rfl, h.le⟩ c ⟨h.1, h.2.2.le⟩ h.2.1,
        IsSignChain.isChain (fun u hu v hv => hR u (Icc_subset_Icc h.1 le_rfl hu) v
          (Icc_subset_Icc h.1 le_rfl hv)) h.2.2⟩

namespace IsSegmentWalk

variable {n m : ℕ} {x y : E} {w w' : List V}

/-- A walk starts at the vertex of the first point. -/
theorem head? (h : IsSegmentWalk φ ν n x y w) : w.head? = some (ν x) := by
  obtain ⟨L, -, -, rfl⟩ := h
  simp

/-- A walk ends at the vertex of the last point. -/
theorem getLast? (h : IsSegmentWalk φ ν n x y w) : w.getLast? = some (ν y) := by
  obtain ⟨L, hL, -, rfl⟩ := h
  rw [List.getLast?_map, hL.getLast?]
  simp

/-- A walk has few vertices. -/
theorem length_le (h : IsSegmentWalk φ ν n x y w) : w.length ≤ n + 1 := by
  obtain ⟨L, -, hn, rfl⟩ := h
  simpa using hn

/-- More steps may be allowed. -/
theorem mono (h : IsSegmentWalk φ ν n x y w) (hnm : n ≤ m) : IsSegmentWalk φ ν m x y w :=
  let ⟨L, hL, hn, hw⟩ := h
  ⟨L, hL, hn.trans hnm, hw⟩

/-- The vertices of a walk are those of points on the segment. -/
theorem exists_point (h : IsSegmentWalk φ ν n x y w) {C : Set E} (hC : Convex ℝ C) (hx : x ∈ C)
    (hy : y ∈ C) {v : V} (hv : v ∈ w) : ∃ p ∈ C, ν p = v := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact ⟨_, hC.lineMap_mem hx hy (hL.mem_Icc ht), rfl⟩

/-- The steps of a walk are edges. -/
theorem isChain {F : V → V → V → Prop} {C : Set E}
    (hcell : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      SameSigns φ a b → SameSigns φ b c → SameSigns φ a c → F (ν a) (ν b) (ν c))
    (hC : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C) (h : IsSegmentWalk φ ν n x y w) :
    w.IsChain fun u v => F u u v := by
  obtain ⟨L, hL, -, rfl⟩ := h
  refine List.isChain_map _ |>.2 (IsSignChain.isChain (fun a ha c hc hac => ?_) hL)
  exact hcell _ (hC.lineMap_mem hx hy ha) _ (hC.lineMap_mem hx hy ha) _ (hC.lineMap_mem hx hy hc)
    (fun i => mul_self_nonneg _) hac hac

/-- A single step. -/
theorem of_sameSigns (h : SameSigns φ x y) : IsSegmentWalk φ ν 1 x y [ν x, ν y] := by
  refine ⟨[1], ⟨zero_le_one, ?_, rfl⟩, le_rfl, by simp⟩
  simpa using h

/-- Walks in a row along one segment. -/
theorem append {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : IsSegmentWalk φ ν n x (AffineMap.lineMap x y t) w)
    (h' : IsSegmentWalk φ ν m (AffineMap.lineMap x y t) y w') :
    IsSegmentWalk φ ν (n + m) x y (w ++ w'.tail) := by
  obtain ⟨L, hL, hn, rfl⟩ := h
  obtain ⟨M, hM, hm, rfl⟩ := h'
  have e₁ : ∀ s, AffineMap.lineMap (k := ℝ) x y (t * s) =
      AffineMap.lineMap (k := ℝ) x (AffineMap.lineMap (k := ℝ) x y t) s := fun s => by
    simp only [AffineMap.lineMap_apply_module]
    module
  have e₂ : ∀ s, AffineMap.lineMap (k := ℝ) x y (t + (1 - t) * s) =
      AffineMap.lineMap (k := ℝ) (AffineMap.lineMap (k := ℝ) x y t) y s := fun s => by
    simp only [AffineMap.lineMap_apply_module]
    module
  have h₁ := hL.reparam (σ := fun s => t * s)
    (fun a b hab => mul_le_mul_of_nonneg_left hab ht.1) e₁
  have h₂ := hM.reparam (σ := fun s => t + (1 - t) * s)
    (fun a b hab => by
      have := mul_le_mul_of_nonneg_left hab (sub_nonneg.2 ht.2)
      dsimp only
      linarith) e₂
  simp only [mul_zero, mul_one, add_zero] at h₁ h₂
  rw [show t + (1 - t) = 1 by ring] at h₂
  refine ⟨_, h₁.append h₂, by simp only [List.length_append, List.length_map]; omega, ?_⟩
  simp only [List.map_cons, List.tail_cons, List.map_append, List.map_map, List.cons_append,
    Function.comp_def, e₁, e₂]
  simp

end IsSegmentWalk

section

variable (hcell : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
    SameSigns φ a b → SameSigns φ b c → SameSigns φ a c → F (ν a) (ν b) (ν c))
  (hC : Convex ℝ C)
include hcell hC

/-- Two chains between the same parameters give walks within moves in their lengths. -/
theorem IsSignChain.moves {x y : E} (hx : x ∈ C) (hy : y ∈ C) : ∀ (k : ℕ) {a b : ℝ}
    {L M : List ℝ}, 0 ≤ a → b ≤ 1 → L.length + M.length ≤ k →
    IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) a b L →
    IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) a b M →
    MovesWithin F k ((a :: L).map (ν ∘ AffineMap.lineMap (k := ℝ) x y))
      ((a :: M).map (ν ∘ AffineMap.lineMap (k := ℝ) x y))
  | 0, a, b, L, M, _, _, hk, _, _ => by
    obtain rfl : L = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : M = [] := List.length_eq_zero_iff.1 (by omega)
    exact .refl _ _
  | k + 1, a, b, [], [], _, _, _, _, _ => .refl _ _
  | k + 1, a, b, c :: L, [], ha, hb, hk, hL, hM => by
    obtain rfl : a = b := hM
    obtain rfl : c = a := le_antisymm hL.2.2.le hL.1
    refine .head (.inl (.repeated [] _ _)) ?_
    exact IsSignChain.moves hx hy k ha hb (by simp at hk ⊢; omega) hL.2.2
      (show IsSignChain φ _ c c [] from rfl)
  | k + 1, a, b, [], c :: M, ha, hb, hk, hL, hM => by
    obtain rfl : a = b := hL
    obtain rfl : c = a := le_antisymm hM.2.2.le hM.1
    refine MovesWithin.symm (.head (.inl (.repeated [] _ _)) ?_)
    exact (IsSignChain.moves hx hy k ha hb (by simp at hk ⊢; omega)
      (show IsSignChain φ _ c c [] from rfl) hM.2.2).symm
  | k + 1, a, b, c :: L, d :: M, ha, hb, hk, hL, hM => by
    have key : ∀ {c d : ℝ} {L M : List ℝ}, c ≤ d → L.length + (M.length + 1) ≤ k →
        IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) a b (c :: L) →
        IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) a b (d :: M) →
        MovesWithin F (k + 1) ((a :: c :: L).map (ν ∘ AffineMap.lineMap (k := ℝ) x y))
          ((a :: d :: M).map (ν ∘ AffineMap.lineMap (k := ℝ) x y)) := by
      intro c d L M hcd hk hL hM
      obtain ⟨t, ht, he⟩ := lineMap_of_mem x y hL.1 hcd
      have hcs := SameSigns.lineMap hM.2.1 ht
      rw [← he] at hcs
      have hmem : ∀ s, a ≤ s → s ≤ b → AffineMap.lineMap (k := ℝ) x y s ∈ C := fun s h0 h1 =>
        hC.lineMap_mem hx hy ⟨ha.trans h0, h1.trans hb⟩
      have hrec : IsSignChain φ (AffineMap.lineMap (k := ℝ) x y) c b (d :: M) :=
        ⟨hcd, hcs.2, hM.2.2⟩
      have h1 := (IsSignChain.moves hx hy k (ha.trans hL.1) hb (by simpa using hk) hL.2.2
        hrec).congr [ν (AffineMap.lineMap (k := ℝ) x y a)] []
      simp only [List.append_nil, List.singleton_append] at h1
      exact (h1.trans (.of_move (.face [] _ _ _ _ (hcell _ (hmem a le_rfl (hL.1.trans hL.2.2.le))
        _ (hmem c hL.1 hL.2.2.le) _ (hmem d hM.1 hM.2.2.le) hcs.1 hcs.2 hM.2.1))))
    rcases le_total c d with hcd | hcd
    · exact key hcd (by simp at hk; omega) hL hM
    · exact (key hcd (by simp at hk; omega) hM hL).symm

/-- Two walks of one segment are within moves in their lengths. -/
theorem IsSegmentWalk.moves {n m : ℕ} {x y : E} {w w' : List V} (hx : x ∈ C) (hy : y ∈ C)
    (h : IsSegmentWalk φ ν n x y w) (h' : IsSegmentWalk φ ν m x y w') :
    MovesWithin F (n + m) w w' := by
  obtain ⟨L, hL, hn, rfl⟩ := h
  obtain ⟨M, hM, hm, rfl⟩ := h'
  exact IsSignChain.moves hcell hC hx hy _ le_rfl le_rfl (by omega) hL hM

end

section

variable [Fintype ι]

open scoped Classical in
/-- The functions that separate two points. -/
noncomputable def oppositeSigns (φ : ι → E →ᵃ[ℝ] ℝ) (a b : E) : Finset ι :=
  {i | φ i a * φ i b < 0}

theorem mem_oppositeSigns {a b : E} {i : ι} : i ∈ oppositeSigns φ a b ↔ φ i a * φ i b < 0 := by
  simp [oppositeSigns]

/-- Points in no separated pair lie in one cell. -/
theorem sameSigns_of_oppositeSigns {a b : E} (h : oppositeSigns φ a b = ∅) : SameSigns φ a b :=
  fun i => not_lt.1 fun hi => by simpa [h] using mem_oppositeSigns.2 hi

/-- A part of a segment is separated by fewer functions. -/
theorem oppositeSigns_lineMap_subset (x y : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    oppositeSigns φ x (AffineMap.lineMap x y t) ⊆ oppositeSigns φ x y ∧
      oppositeSigns φ (AffineMap.lineMap x y t) y ⊆ oppositeSigns φ x y := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rw [mem_oppositeSigns, apply_onSegment] at hi <;>
    rw [mem_oppositeSigns] <;> by_contra hn <;> rw [not_lt] at hn <;>
    nlinarith [ht.1, ht.2, mul_self_nonneg (φ i x), mul_self_nonneg (φ i y)]

/-- The point of a segment where a oppositeSigns function vanishes. -/
theorem exists_zero_of_oppositeSigns {x y : E} {i : ι} (hi : i ∈ oppositeSigns φ x y) :
    ∃ t ∈ Icc (0 : ℝ) 1, φ i (AffineMap.lineMap x y t) = 0 := by
  rw [mem_oppositeSigns] at hi
  have hne : φ i x - φ i y ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hi
    nlinarith [mul_self_nonneg (φ i y)]
  refine ⟨φ i x / (φ i x - φ i y), ?_, by rw [apply_onSegment]; field_simp; ring⟩
  rcases mul_neg_iff.1 hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨div_nonneg h₁.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨div_nonneg_of_nonpos h₁.le (by linarith),
      (div_le_one_of_neg (by linarith)).2 (by linarith)⟩

/-- **Walks exist.**  A segment has a walk of at most two to the number of functions steps. -/
theorem exists_isSegmentWalk (ν : E → V) (x y : E) :
    ∃ w, IsSegmentWalk φ ν (2 ^ Fintype.card ι) x y w := by
  classical
  suffices ∀ (r : ℕ) (x y : E), (oppositeSigns φ x y).card ≤ r →
      ∃ w, IsSegmentWalk φ ν (2 ^ r) x y w by
    exact this _ x y (Finset.card_le_univ _)
  intro r
  induction r with
  | zero =>
    intro x y h
    exact ⟨_, (IsSegmentWalk.of_sameSigns (sameSigns_of_oppositeSigns
      (Finset.card_eq_zero.1 (Nat.le_zero.1 h)))).mono le_rfl⟩
  | succ r ih =>
    intro x y h
    rcases (oppositeSigns φ x y).eq_empty_or_nonempty with he | ⟨i, hi⟩
    · exact ⟨_,
        (IsSegmentWalk.of_sameSigns (sameSigns_of_oppositeSigns he)).mono Nat.one_le_two_pow⟩
    obtain ⟨t, ht, h0⟩ := exists_zero_of_oppositeSigns hi
    obtain ⟨hs₁, hs₂⟩ := oppositeSigns_lineMap_subset (φ := φ) x y ht
    have hlt : ∀ {S : Finset ι}, S ⊆ oppositeSigns φ x y → i ∉ S → S.card ≤ r := fun hS hiS => by
      have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hS).2 ⟨i, hi, hiS⟩)
      omega
    obtain ⟨w₁, hw₁⟩ := ih x _ (hlt hs₁ (by simp [mem_oppositeSigns, h0]))
    obtain ⟨w₂, hw₂⟩ := ih _ y (hlt hs₂ (by simp [mem_oppositeSigns, h0]))
    exact ⟨_, (hw₁.append ht hw₂).mono (by rw [pow_succ]; omega)⟩

end

/-- Moves in the second of two paths in a row. -/
theorem MovesWithin.append_head {n : ℕ} {u w w' : List V} {p : V} (hu : u.getLast? = some p)
    (hw : w.head? = some p) (h : MovesWithin F n w w') :
    MovesWithin F n (u ++ w.tail) (u ++ w'.tail) := by
  obtain ⟨u₀, rfl⟩ := List.getLast?_eq_some_iff.1 hu
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.1 hw
  obtain ⟨r', rfl⟩ := List.head?_eq_some_iff.1 (h.head?_eq ▸ hw)
  simpa using h.congr u₀ []

section

variable [Fintype ι] (hcell : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
    SameSigns φ a b → SameSigns φ b c → SameSigns φ a c → F (ν a) (ν b) (ν c))
  (hC : Convex ℝ C)
include hcell hC

/-- Walks round a triangle move as the walks round its two parts at a point of the first edge. -/
theorem triangle_split {x y z : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {M₁ M₂ n : ℕ} (hn : 2 ^ Fintype.card ι ≤ n)
    {wxy wyz wxz : List V} (h₁ : IsSegmentWalk φ ν n x y wxy)
    (h₂ : IsSegmentWalk φ ν n y z wyz) (h₃ : IsSegmentWalk φ ν n x z wxz)
    (hT₁ : ∀ u v w : List V, IsSegmentWalk φ ν n x (AffineMap.lineMap x y t) u →
      IsSegmentWalk φ ν n (AffineMap.lineMap x y t) z v → IsSegmentWalk φ ν n x z w →
      MovesWithin F M₁ (u ++ v.tail) w)
    (hT₂ : ∀ u v w : List V, IsSegmentWalk φ ν n (AffineMap.lineMap x y t) y u →
      IsSegmentWalk φ ν n y z v → IsSegmentWalk φ ν n (AffineMap.lineMap x y t) z w →
      MovesWithin F M₂ (u ++ v.tail) w) :
    MovesWithin F (M₁ + M₂ + 3 * n) (wxy ++ wyz.tail) wxz := by
  obtain ⟨u, hu⟩ := exists_isSegmentWalk (φ := φ) ν x (AffineMap.lineMap x y t)
  obtain ⟨u', hu'⟩ := exists_isSegmentWalk (φ := φ) ν (AffineMap.lineMap x y t) y
  obtain ⟨v, hv⟩ := exists_isSegmentWalk (φ := φ) ν (AffineMap.lineMap x y t) z
  replace hu := hu.mono hn
  replace hu' := hu'.mono hn
  replace hv := hv.mono hn
  have e₁ : MovesWithin F (3 * n) (wxy ++ wyz.tail) ((u ++ u'.tail) ++ wyz.tail) :=
    ((h₁.moves hcell hC hx hy (hu.append ht hu')).mono (by omega)).append_right _
  obtain ⟨a, rfl⟩ := List.head?_eq_some_iff.1 hu'.head?
  have e₂ : MovesWithin F M₂ (u ++ ((ν (AffineMap.lineMap x y t) :: a) ++ wyz.tail).tail)
      (u ++ v.tail) := (hT₂ _ _ _ hu' h₂ hv).append_head hu.getLast? rfl
  simp only [List.cons_append, List.tail_cons, List.append_assoc] at e₁ e₂
  exact ((e₁.trans e₂).trans (hT₁ _ _ _ hu hv h₃)).mono (by omega)

/-- As `triangle_split`, for a point on the second edge. -/
theorem triangle_split_right {x y z : E} (hy : y ∈ C) (hz : z ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {M₁ M₂ n : ℕ} (hn : 2 ^ Fintype.card ι ≤ n)
    {wxy wyz wxz : List V} (h₁ : IsSegmentWalk φ ν n x y wxy)
    (h₂ : IsSegmentWalk φ ν n y z wyz) (h₃ : IsSegmentWalk φ ν n x z wxz)
    (hT₁ : ∀ u v w : List V, IsSegmentWalk φ ν n x y u →
      IsSegmentWalk φ ν n y (AffineMap.lineMap y z t) v →
      IsSegmentWalk φ ν n x (AffineMap.lineMap y z t) w → MovesWithin F M₁ (u ++ v.tail) w)
    (hT₂ : ∀ u v w : List V, IsSegmentWalk φ ν n x (AffineMap.lineMap y z t) u →
      IsSegmentWalk φ ν n (AffineMap.lineMap y z t) z v → IsSegmentWalk φ ν n x z w →
      MovesWithin F M₂ (u ++ v.tail) w) :
    MovesWithin F (M₁ + M₂ + 3 * n) (wxy ++ wyz.tail) wxz := by
  obtain ⟨u, hu⟩ := exists_isSegmentWalk (φ := φ) ν y (AffineMap.lineMap y z t)
  obtain ⟨u', hu'⟩ := exists_isSegmentWalk (φ := φ) ν (AffineMap.lineMap y z t) z
  obtain ⟨v, hv⟩ := exists_isSegmentWalk (φ := φ) ν x (AffineMap.lineMap y z t)
  replace hu := hu.mono hn
  replace hu' := hu'.mono hn
  replace hv := hv.mono hn
  have e₁ : MovesWithin F (3 * n) (wxy ++ wyz.tail) (wxy ++ (u ++ u'.tail).tail) :=
    (((h₂.moves hcell hC hy hz (hu.append ht hu')).mono (by omega)).append_head h₁.getLast?
      h₂.head?)
  obtain ⟨a, rfl⟩ := List.head?_eq_some_iff.1 hu.head?
  have e₂ := (hT₁ _ _ _ h₁ hu hv).append_right u'.tail
  simp only [List.cons_append, List.tail_cons, List.append_assoc] at e₁ e₂
  exact ((e₁.trans e₂).trans (hT₂ _ _ _ hv hu' h₃)).mono (by omega)

/-- Round a triangle split on the third edge. -/
theorem triangle_split_third {x y z : E} (hx : x ∈ C) (hz : z ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {M₁ M₂ n : ℕ} (hn : 2 ^ Fintype.card ι ≤ n)
    {wxy wyz wxz : List V} (h₁ : IsSegmentWalk φ ν n x y wxy)
    (h₂ : IsSegmentWalk φ ν n y z wyz) (h₃ : IsSegmentWalk φ ν n x z wxz)
    (hT₁ : ∀ u v w : List V, IsSegmentWalk φ ν n x y u →
      IsSegmentWalk φ ν n y (AffineMap.lineMap x z t) v →
      IsSegmentWalk φ ν n x (AffineMap.lineMap x z t) w → MovesWithin F M₁ (u ++ v.tail) w)
    (hT₂ : ∀ u v w : List V, IsSegmentWalk φ ν n y (AffineMap.lineMap x z t) u →
      IsSegmentWalk φ ν n (AffineMap.lineMap x z t) z v → IsSegmentWalk φ ν n y z w →
      MovesWithin F M₂ (u ++ v.tail) w) :
    MovesWithin F (M₁ + M₂ + 3 * n) (wxy ++ wyz.tail) wxz := by
  obtain ⟨u, hu⟩ := exists_isSegmentWalk (φ := φ) ν x (AffineMap.lineMap x z t)
  obtain ⟨u', hu'⟩ := exists_isSegmentWalk (φ := φ) ν (AffineMap.lineMap x z t) z
  obtain ⟨v, hv⟩ := exists_isSegmentWalk (φ := φ) ν y (AffineMap.lineMap x z t)
  replace hu := hu.mono hn
  replace hu' := hu'.mono hn
  replace hv := hv.mono hn
  obtain ⟨b, rfl⟩ := List.head?_eq_some_iff.1 hv.head?
  have e₁ : MovesWithin F M₂ (wxy ++ wyz.tail) (wxy ++ ((ν y :: b) ++ u'.tail).tail) :=
    (hT₂ _ _ _ hv hu' h₂).symm.append_head h₁.getLast? h₂.head?
  have e₂ := (hT₁ _ _ _ h₁ hv hu).append_right u'.tail
  have e₃ : MovesWithin F (3 * n) (u ++ u'.tail) wxz :=
    (h₃.moves hcell hC hx hz (hu.append ht hu')).symm.mono (by omega)
  simp only [List.cons_append, List.tail_cons, List.append_assoc] at e₁ e₂
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

/-- **Moves round a triangle.**  Walks of at most `n` steps round a triangle of the set are within
`8 ^ q * (12 * n + 4)` moves for `q` functions. -/
theorem IsSegmentWalk.triangle {n : ℕ} (hn : 2 ^ Fintype.card ι ≤ n) {x y z : E} (hx : x ∈ C)
    (hy : y ∈ C) (hz : z ∈ C) {wxy wyz wxz : List V} (h₁ : IsSegmentWalk φ ν n x y wxy)
    (h₂ : IsSegmentWalk φ ν n y z wyz) (h₃ : IsSegmentWalk φ ν n x z wxz) :
    MovesWithin F (8 ^ Fintype.card ι * (12 * n + 4)) (wxy ++ wyz.tail) wxz := by
  classical
  suffices ∀ (r : ℕ) (S : Finset ι), S.card ≤ r → ∀ x y z : E, x ∈ C → y ∈ C → z ∈ C →
      oppositeSigns φ x y ⊆ S → oppositeSigns φ y z ⊆ S → oppositeSigns φ x z ⊆ S →
      ∀ u v w : List V, IsSegmentWalk φ ν n x y u → IsSegmentWalk φ ν n y z v →
        IsSegmentWalk φ ν n x z w → MovesWithin F (8 ^ r * (12 * n + 4)) (u ++ v.tail) w by
    exact this _ Finset.univ (by simp) x y z hx hy hz (Finset.subset_univ _) (Finset.subset_univ _)
      (Finset.subset_univ _) _ _ _ h₁ h₂ h₃
  intro r
  induction r with
  | zero =>
    intro S hS x y z hx hy hz s₁ s₂ s₃ u v w hu hv hw
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have c₁ := sameSigns_of_oppositeSigns (Finset.subset_empty.1 s₁)
    have c₂ := sameSigns_of_oppositeSigns (Finset.subset_empty.1 s₂)
    have c₃ := sameSigns_of_oppositeSigns (Finset.subset_empty.1 s₃)
    have m₁ := ((hu.moves hcell hC hx hy (IsSegmentWalk.of_sameSigns c₁)).append_right v.tail).trans
      (((hv.moves hcell hC hy hz (IsSegmentWalk.of_sameSigns c₂))).append_head rfl hv.head?)
    have m₂ : MovesWithin F 1 ([ν x, ν y] ++ [ν y, ν z].tail) [ν x, ν z] :=
      .of_move (.face [] [] _ _ _ (hcell x hx y hy z hz c₁ c₂ c₃))
    exact ((m₁.trans m₂).trans
      (hw.moves hcell hC hx hz (IsSegmentWalk.of_sameSigns c₃)).symm).mono (by simp; omega)
  | succ r ih =>
    intro S hS x y z hx hy hz s₁ s₂ s₃ u v w hu hv hw
    set N := 8 ^ r * (12 * n + 4)
    have hN : 12 * n + 4 ≤ N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
    have hbig : 8 ^ (r + 1) * (12 * n + 4) = 8 * N := by
      simp only [N, pow_succ]
      ring
    rw [hbig]
    by_cases hall : S = ∅
    · exact (ih S (by simp [hall]) x y z hx hy hz s₁ s₂ s₃ u v w hu hv hw).mono (by omega)
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hall
    have hcard : (S.erase i).card ≤ r := by
      rw [Finset.card_erase_of_mem hi]
      omega
    have hmemC : ∀ {a b : E}, a ∈ C → b ∈ C → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap a b t ∈ C := fun ha hb _ ht => hC.lineMap_mem ha hb ht
    -- pieces on which the function keeps its sign need one call
    have hflat : ∀ x y z : E, x ∈ C → y ∈ C → z ∈ C → oppositeSigns φ x y ⊆ S →
        oppositeSigns φ y z ⊆ S → oppositeSigns φ x z ⊆ S → 0 ≤ φ i x * φ i y → 0 ≤ φ i y * φ i z →
        0 ≤ φ i x * φ i z → ∀ u v w : List V, IsSegmentWalk φ ν n x y u →
        IsSegmentWalk φ ν n y z v → IsSegmentWalk φ ν n x z w →
          MovesWithin F N (u ++ v.tail) w := by
      intro x y z hx hy hz s₁ s₂ s₃ p₁ p₂ p₃
      refine ih (S.erase i) hcard x y z hx hy hz ?_ ?_ ?_ <;>
        refine Finset.subset_erase.2 ⟨by assumption, ?_⟩ <;>
        rw [mem_oppositeSigns, not_lt] <;> assumption
    have hsub : ∀ {a b : E} {t : ℝ}, oppositeSigns φ a b ⊆ S → t ∈ Icc (0 : ℝ) 1 →
        oppositeSigns φ a (AffineMap.lineMap a b t) ⊆ S ∧
          oppositeSigns φ (AffineMap.lineMap a b t) b ⊆ S := fun h ht =>
      ⟨(oppositeSigns_lineMap_subset _ _ ht).1.trans h,
        (oppositeSigns_lineMap_subset _ _ ht).2.trans h⟩
    have hto : ∀ {a b c : E} {t : ℝ}, oppositeSigns φ a b ⊆ S → oppositeSigns φ a c ⊆ S →
        t ∈ Icc (0 : ℝ) 1 → oppositeSigns φ a (AffineMap.lineMap b c t) ⊆ S := by
      intro a b c t hb hc ht j hj
      rw [mem_oppositeSigns, apply_onSegment] at hj
      by_contra hjS
      have e₁ := not_lt.1 fun h => hjS (hb (mem_oppositeSigns.2 h))
      have e₂ := not_lt.1 fun h => hjS (hc (mem_oppositeSigns.2 h))
      nlinarith [ht.1, ht.2]
    have hswap : ∀ a b : E, oppositeSigns φ a b = oppositeSigns φ b a := fun a b => by
      ext j
      rw [mem_oppositeSigns, mem_oppositeSigns, mul_comm]
    -- a vertex is a zero
    have hzero : ∀ x y z : E, x ∈ C → y ∈ C → z ∈ C → oppositeSigns φ x y ⊆ S →
        oppositeSigns φ y z ⊆ S → oppositeSigns φ x z ⊆ S →
        φ i x = 0 ∨ φ i y = 0 ∨ φ i z = 0 → ∀ u v w : List V, IsSegmentWalk φ ν n x y u →
        IsSegmentWalk φ ν n y z v → IsSegmentWalk φ ν n x z w →
          MovesWithin F (2 * N + 3 * n) (u ++ v.tail) w := by
      intro x y z hx hy hz s₁ s₂ s₃ h0 u v w hu hv hw
      by_cases q₁ : 0 ≤ φ i x * φ i y
      · by_cases q₂ : 0 ≤ φ i y * φ i z
        · by_cases q₃ : 0 ≤ φ i x * φ i z
          · exact (hflat x y z hx hy hz s₁ s₂ s₃ q₁ q₂ q₃ u v w hu hv hw).mono (by omega)
          · -- only the third edge crosses
            have hy0 : φ i y = 0 := by
              rcases h0 with h | h | h
              · simp [h] at q₃
              · exact h
              · simp [h] at q₃
            obtain ⟨t, ht, hp⟩ := exists_zero_of_oppositeSigns (mem_oppositeSigns.2 (not_le.1 q₃))
            have hyp := hto (hswap x y ▸ s₁) s₂ ht
            exact (triangle_split_third hcell hC hx hz ht hn hu hv hw
              (hflat _ _ _ hx hy (hmemC hx hz ht) s₁ hyp (hsub s₃ ht).1
                (by simp [hy0]) (by simp [hy0]) (by simp [hp]))
              (hflat _ _ _ hy (hmemC hx hz ht) hz hyp (hsub s₃ ht).2 s₂
                (by simp [hy0]) (by simp [hp]) (by simp [hy0]))).mono (by omega)
        · have hx0 : φ i x = 0 := by
            rcases h0 with h | h | h
            · exact h
            · simp [h] at q₂
            · simp [h] at q₂
          obtain ⟨t, ht, hp⟩ := exists_zero_of_oppositeSigns (mem_oppositeSigns.2 (not_le.1 q₂))
          have hxp := hto s₁ s₃ ht
          exact (triangle_split_right hcell hC hy hz ht hn hu hv hw
            (hflat _ _ _ hx hy (hmemC hy hz ht) s₁ (hsub s₂ ht).1 hxp
              (by simp [hx0]) (by simp [hp]) (by simp [hx0]))
            (hflat _ _ _ hx (hmemC hy hz ht) hz hxp (hsub s₂ ht).2 s₃
              (by simp [hx0]) (by simp [hp]) (by simp [hx0]))).mono (by omega)
      · have hz0 : φ i z = 0 := by
          rcases h0 with h | h | h
          · simp [h] at q₁
          · simp [h] at q₁
          · exact h
        obtain ⟨t, ht, hp⟩ := exists_zero_of_oppositeSigns (mem_oppositeSigns.2 (not_le.1 q₁))
        have hzp := hto (hswap x z ▸ s₃) (hswap y z ▸ s₂) ht
        rw [hswap] at hzp
        exact (triangle_split hcell hC hx hy ht hn hu hv hw
          (hflat _ _ _ hx (hmemC hx hy ht) hz (hsub s₁ ht).1 hzp s₃
            (by simp [hp]) (by simp [hp]) (by simp [hz0]))
          (hflat _ _ _ (hmemC hx hy ht) hy hz (hsub s₁ ht).2 s₂ hzp
            (by simp [hp]) (by simp [hz0]) (by simp [hp]))).mono (by omega)
    by_cases q₁ : 0 ≤ φ i x * φ i y
    · by_cases q₂ : 0 ≤ φ i y * φ i z
      · by_cases q₃ : 0 ≤ φ i x * φ i z
        · exact (hflat x y z hx hy hz s₁ s₂ s₃ q₁ q₂ q₃ u v w hu hv hw).mono (by omega)
        · have hy0 : φ i y = 0 := by
            by_contra hne
            exact q₃ (by nlinarith [mul_nonneg q₁ q₂, mul_self_pos.2 hne])
          exact (hzero x y z hx hy hz s₁ s₂ s₃ (.inr (.inl hy0)) u v w hu hv hw).mono (by omega)
      · obtain ⟨t, ht, hp⟩ := exists_zero_of_oppositeSigns (mem_oppositeSigns.2 (not_le.1 q₂))
        have hxp := hto s₁ s₃ ht
        exact (triangle_split_right hcell hC hy hz ht hn hu hv hw
          (hzero _ _ _ hx hy (hmemC hy hz ht) s₁ (hsub s₂ ht).1 hxp (.inr (.inr hp)))
          (hzero _ _ _ hx (hmemC hy hz ht) hz hxp (hsub s₂ ht).2 s₃
            (.inr (.inl hp)))).mono (by omega)
    · obtain ⟨t, ht, hp⟩ := exists_zero_of_oppositeSigns (mem_oppositeSigns.2 (not_le.1 q₁))
      have hzp := hto (hswap x z ▸ s₃) (hswap y z ▸ s₂) ht
      rw [hswap] at hzp
      exact (triangle_split hcell hC hx hy ht hn hu hv hw
        (hzero _ _ _ hx (hmemC hx hy ht) hz (hsub s₁ ht).1 hzp s₃ (.inr (.inl hp)))
        (hzero _ _ _ (hmemC hx hy ht) hy hz (hsub s₁ ht).2 s₂ hzp (.inl hp))).mono (by omega)

end

end LowDimensionalTopology.Tower
