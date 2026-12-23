import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section

namespace OspOneTwo

variable (k : Type*) [Field k]

/-- The carrier `sl₂ ⊕ k²` of `osp(1|2)`. -/
abbrev Carrier : Type _ := (Fin 3 → k) × (Fin 2 → k)

/-- The grading of `osp(1|2)`: the first factor `sl₂` even, the second factor `k²` odd. -/
def grading : ZMod 2 → Submodule k (Carrier k) := fun i =>
  if i = 0 then LinearMap.range (LinearMap.inl k _ _) else LinearMap.range (LinearMap.inr k _ _)

/-- The even elements of `osp(1|2)` are the pairs `(a, 0)`. -/
theorem mem_grading_zero {x : Carrier k} : x ∈ grading k 0 ↔ ∃ a, x = (a, 0) := by
  rw [grading, if_pos rfl, LinearMap.mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h]; rfl⟩, fun ⟨a, h⟩ => ⟨a, by rw [h]; rfl⟩⟩

/-- The odd elements of `osp(1|2)` are the pairs `(0, u)`. -/
theorem mem_grading_one {x : Carrier k} : x ∈ grading k 1 ↔ ∃ u, x = (0, u) := by
  rw [grading, if_neg (by decide), LinearMap.mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h]; rfl⟩, fun ⟨a, h⟩ => ⟨a, by rw [h]; rfl⟩⟩

/-- The carrier of `osp(1|2)` is the internal direct sum of its even and odd parts. -/
theorem grading_isInternal : DirectSum.IsInternal (grading k) :=
  (DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
    (by ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
        revert x; decide)).2
    (by rw [grading, grading, if_pos rfl, if_neg (by decide)]
        exact LinearMap.isCompl_range_inl_inr)

/-- The decomposition of `osp(1|2)` into its even and odd parts. -/
scoped instance : DirectSum.Decomposition (grading k) := (grading_isInternal k).chooseDecomposition

/-- The bracket of `sl₂` in the coordinates `(p, q, r) ↔ [[p, q], [r, -p]]`. -/
def slBracket (a b : Fin 3 → k) : Fin 3 → k :=
  ![a 1 * b 2 - b 1 * a 2, 2 * (a 0 * b 1 - b 0 * a 1), 2 * (b 0 * a 2 - a 0 * b 2)]

/-- The action of `sl₂` on `k²`: the matrix `[[p, q], [r, -p]]` times the column vector. -/
def act (a : Fin 3 → k) (v : Fin 2 → k) : Fin 2 → k :=
  ![a 0 * v 0 + a 1 * v 1, a 2 * v 0 - a 0 * v 1]

/-- The bracket of two odd vectors, `w ↦ u ω(v, w) + v ω(u, w)` written in `sl₂`. -/
def sym (u v : Fin 2 → k) : Fin 3 → k :=
  ![-(u 0 * v 1 + u 1 * v 0), 2 * (u 0 * v 0), -(2 * (u 1 * v 1))]

/-- The bracket of `osp(1|2)` on the pairs `(even, odd)`. -/
def bracketFun (x y : Carrier k) : Carrier k :=
  (slBracket k x.1 y.1 + sym k x.2 y.2, act k x.1 y.2 - act k y.1 x.2)

/-- The bracket of `osp(1|2)`, as a bilinear map. -/
def bracket : Carrier k →ₗ[k] Carrier k →ₗ[k] Carrier k :=
  LinearMap.mk₂ k (bracketFun k)
    (fun x y z => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
        simp [bracketFun, slBracket, sym, act] <;> ring)
    (fun c x y => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
        simp [bracketFun, slBracket, sym, act] <;> ring)
    (fun x y z => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
        simp [bracketFun, slBracket, sym, act] <;> ring)
    (fun c x y => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
        simp [bracketFun, slBracket, sym, act] <;> ring)

/-- The bilinear bracket evaluates to `bracketFun`. -/
theorem bracket_apply (x y : Carrier k) : bracket k x y = bracketFun k x y := rfl

/-- Membership in either graded part of `osp(1|2)`, by the two cases of `i`. -/
theorem mem_grading_iff (i : ZMod 2) (x : Carrier k) :
    x ∈ grading k i ↔ (i = 0 ∧ ∃ a, x = (a, 0)) ∨ (i = 1 ∧ ∃ u, x = (0, u)) := by
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · rw [mem_grading_zero]
    exact ⟨fun h => Or.inl ⟨rfl, h⟩, fun h => h.elim (·.2) (fun h => absurd h.1 (by decide))⟩
  · rw [mem_grading_one]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h.1 (by decide)) (·.2)⟩

/-- `[L_i, L_j] ⊆ L_{i+j}` for `osp(1|2)`. -/
theorem bracket_mem (i j : ZMod 2) (x y : Carrier k) :
    x ∈ grading k i → y ∈ grading k j → bracket k x y ∈ grading k (i + j) := by
  intro hx hy
  rw [mem_grading_iff] at hx hy
  rcases hx with ⟨rfl, a, rfl⟩ | ⟨rfl, u, rfl⟩ <;> rcases hy with ⟨rfl, b, rfl⟩ | ⟨rfl, v, rfl⟩
  · exact (mem_grading_zero k).2 ⟨_, Prod.ext rfl (funext fun i => by
      fin_cases i <;> simp [bracket_apply, bracketFun, act])⟩
  · exact (mem_grading_one k).2 ⟨_, Prod.ext (funext fun i => by
      fin_cases i <;> simp [bracket_apply, bracketFun, slBracket, sym]) rfl⟩
  · exact (mem_grading_one k).2 ⟨_, Prod.ext (funext fun i => by
      fin_cases i <;> simp [bracket_apply, bracketFun, slBracket, sym]) rfl⟩
  · exact (mem_grading_zero k).2 ⟨_, Prod.ext rfl (funext fun i => by
      fin_cases i <;> simp [bracket_apply, bracketFun, act])⟩

/-- Super skew-symmetry of the bracket of `osp(1|2)`. -/
theorem skew (i j : ZMod 2) (x y : Carrier k) : x ∈ grading k i → y ∈ grading k j →
    bracket k x y = -((-1 : k) ^ (i.val * j.val) • bracket k y x) := by
  intro hx hy
  rw [mem_grading_iff] at hx hy
  rcases hx with ⟨rfl, a, rfl⟩ | ⟨rfl, u, rfl⟩ <;> rcases hy with ⟨rfl, b, rfl⟩ | ⟨rfl, v, rfl⟩ <;>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [bracket_apply, bracketFun, slBracket, sym, act, ZMod.val_one] <;>
    first | ring1 | (ring_nf; simp)

/-- The super Jacobi identity of `osp(1|2)`. -/
theorem jacobi (i j l : ZMod 2) (x y z : Carrier k) :
    x ∈ grading k i → y ∈ grading k j → z ∈ grading k l →
    (-1 : k) ^ (i.val * l.val) • bracket k (bracket k x y) z +
      (-1 : k) ^ (j.val * i.val) • bracket k (bracket k y z) x +
        (-1 : k) ^ (l.val * j.val) • bracket k (bracket k z x) y = 0 := by
  intro hx hy hz
  rw [mem_grading_iff] at hx hy hz
  rcases hx with ⟨rfl, a, rfl⟩ | ⟨rfl, u, rfl⟩ <;> rcases hy with ⟨rfl, b, rfl⟩ | ⟨rfl, v, rfl⟩ <;>
    rcases hz with ⟨rfl, c, rfl⟩ | ⟨rfl, w, rfl⟩ <;>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [bracket_apply, bracketFun, slBracket, sym, act, ZMod.val_one] <;> ring

/-- `osp(1|2)` as a Lie superalgebra. -/
def lie : LieSuperalgebra (grading k) where
  bracket := bracket k
  bracket_mem := bracket_mem k
  skew := skew k
  jacobi := jacobi k

/-- The even component of `(a, u)` is `(a, 0)`. -/
theorem decompose_zero (a : Fin 3 → k) (u : Fin 2 → k) :
    (DirectSum.decompose (grading k) ((a, u) : Carrier k) 0 : Carrier k) = (a, 0) := by
  have e : ((a, u) : Carrier k) = (a, 0) + (0, u) := by simp
  rw [e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same _ ((mem_grading_zero k).2 ⟨a, rfl⟩),
    DirectSum.decompose_of_mem_ne _ ((mem_grading_one k).2 ⟨u, rfl⟩) (by decide), add_zero]

/-- The odd component of `(a, u)` is `(0, u)`. -/
theorem decompose_one (a : Fin 3 → k) (u : Fin 2 → k) :
    (DirectSum.decompose (grading k) ((a, u) : Carrier k) 1 : Carrier k) = (0, u) := by
  have e : ((a, u) : Carrier k) = (a, 0) + (0, u) := by simp
  rw [e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_same _ ((mem_grading_one k).2 ⟨u, rfl⟩),
    DirectSum.decompose_of_mem_ne _ ((mem_grading_zero k).2 ⟨a, rfl⟩) (by decide), zero_add]

/-- The bracket of `osp(1|2)` is not zero: `[(0, e₀), (0, e₁)] = (-h, 0)`. -/
theorem bracket_ne_zero : bracket k ≠ 0 := fun h => by
  have := congrArg (fun f => (f ((0, ![1, 0]) : Carrier k) (0, ![0, 1])).1 0) h
  simp [bracket_apply, bracketFun, slBracket, sym] at this

/-- The bracket of two odd elements of `osp(1|2)` need not vanish. -/
theorem exists_odd_bracket_ne_zero :
    ∃ x ∈ grading k 1, ∃ y ∈ grading k 1, bracket k x y ≠ 0 :=
  ⟨(0, ![1, 0]), (mem_grading_one k).2 ⟨_, rfl⟩, (0, ![0, 1]), (mem_grading_one k).2 ⟨_, rfl⟩,
    fun h => by
      have := congrArg (fun p => p.1 0) h
      simp [bracket_apply, bracketFun, slBracket, sym] at this⟩

/-- The even part `sl₂ ⊕ 0` does not absorb the bracket: `[(0, e₀), (h, 0)] = (0, -e₀)`. -/
theorem not_bracket_mem_even :
    ¬ ∀ x, ∀ y ∈ grading k 0, bracket k x y ∈ grading k 0 := fun h => by
  have hm := h (0, ![1, 0]) (![1, 0, 0], 0) ((mem_grading_zero k).2 ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := (mem_grading_zero k).1 hm
  have := congrArg (fun p => p.2 0) ha
  simp [bracket_apply, bracketFun, slBracket, sym, act] at this

/-- A subspace containing the five basis vectors `h, e, f, e₀, e₁` is everything. -/
theorem eq_top_of_basis (J : Submodule k (Carrier k))
    (hH : ((![1, 0, 0], 0) : Carrier k) ∈ J) (hE : ((![0, 1, 0], 0) : Carrier k) ∈ J)
    (hF : ((![0, 0, 1], 0) : Carrier k) ∈ J) (h0 : ((0, ![1, 0]) : Carrier k) ∈ J)
    (h1 : ((0, ![0, 1]) : Carrier k) ∈ J) : J = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have e : x = x.1 0 • ((![1, 0, 0], 0) : Carrier k) + x.1 1 • ((![0, 1, 0], 0) : Carrier k) +
      x.1 2 • ((![0, 0, 1], 0) : Carrier k) + x.2 0 • ((0, ![1, 0]) : Carrier k) +
      x.2 1 • ((0, ![0, 1]) : Carrier k) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
  rw [e]
  exact J.add_mem (J.add_mem (J.add_mem (J.add_mem (J.smul_mem _ hH) (J.smul_mem _ hE))
    (J.smul_mem _ hF)) (J.smul_mem _ h0)) (J.smul_mem _ h1)

/-- A subspace absorbing the bracket and containing a non-zero odd vector is everything. -/
theorem eq_top_of_odd_mem (h2 : (2 : k) ≠ 0) (J : Submodule k (Carrier k))
    (hbr : ∀ x, ∀ y ∈ J, bracket k x y ∈ J) {u : Fin 2 → k} (hu : ((0, u) : Carrier k) ∈ J)
    (hu0 : u ≠ 0) : J = ⊤ := by
  have odd : ((0, ![1, 0]) : Carrier k) ∈ J ∧ ((0, ![0, 1]) : Carrier k) ∈ J := by
    by_cases h1 : u 1 = 0
    · have h0 : u 0 ≠ 0 := fun h0 => hu0 (funext fun i => by fin_cases i <;> simp [h0, h1])
      have e1 : bracket k ((![0, 0, 1], 0) : Carrier k) (0, u) =
          u 0 • ((0, ![0, 1]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      have m1 : ((0, ![0, 1]) : Carrier k) ∈ J :=
        (J.smul_mem_iff h0).1 (by rw [← e1]; exact hbr _ _ hu)
      have e0 : bracket k ((![0, 1, 0], 0) : Carrier k) (0, ![0, 1]) =
          ((0, ![1, 0]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      exact ⟨by rw [← e0]; exact hbr _ _ m1, m1⟩
    · have e0 : bracket k ((![0, 1, 0], 0) : Carrier k) (0, u) =
          u 1 • ((0, ![1, 0]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      have m0 : ((0, ![1, 0]) : Carrier k) ∈ J :=
        (J.smul_mem_iff h1).1 (by rw [← e0]; exact hbr _ _ hu)
      have e1 : bracket k ((![0, 0, 1], 0) : Carrier k) (0, ![1, 0]) =
          ((0, ![0, 1]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      exact ⟨m0, by rw [← e1]; exact hbr _ _ m0⟩
  obtain ⟨m0, m1⟩ := odd
  have eE : bracket k ((0, ![1, 0]) : Carrier k) (0, ![1, 0]) =
      (2 : k) • ((![0, 1, 0], 0) : Carrier k) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      simp [bracket_apply, bracketFun, slBracket, sym, act]
  have eF : bracket k ((0, ![0, 1]) : Carrier k) (0, ![0, 1]) =
      (-2 : k) • ((![0, 0, 1], 0) : Carrier k) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      simp [bracket_apply, bracketFun, slBracket, sym, act]
  have eH : bracket k ((0, ![1, 0]) : Carrier k) (0, ![0, 1]) =
      (-1 : k) • ((![1, 0, 0], 0) : Carrier k) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      simp [bracket_apply, bracketFun, slBracket, sym, act]
  exact eq_top_of_basis k J
    ((J.smul_mem_iff (neg_ne_zero.2 one_ne_zero)).1 (by rw [← eH]; exact hbr _ _ m1))
    ((J.smul_mem_iff h2).1 (by rw [← eE]; exact hbr _ _ m0))
    ((J.smul_mem_iff (neg_ne_zero.2 h2)).1 (by rw [← eF]; exact hbr _ _ m1)) m0 m1

/-- For `2 ≠ 0`, a homogeneous subspace of `osp(1|2)` absorbing the bracket is `0` or all. -/
theorem eq_bot_or_eq_top (h2 : (2 : k) ≠ 0) (J : Submodule k (Carrier k))
    (hhom : ∀ x ∈ J, ∀ i, (DirectSum.decompose (grading k) x i : Carrier k) ∈ J)
    (hbr : ∀ x, ∀ y ∈ J, bracket k x y ∈ J) : J = ⊥ ∨ J = ⊤ := by
  by_cases h : J = ⊥
  · exact Or.inl h
  right
  obtain ⟨⟨a, u⟩, hx, hx0⟩ := (Submodule.ne_bot_iff J).1 h
  by_cases hu : u = 0
  · subst hu
    have ha : a ≠ 0 := fun ha => hx0 (by rw [ha]; rfl)
    have hv : act k a ![1, 0] ≠ 0 ∨ act k a ![0, 1] ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨h0, h1⟩ := hc
      have c0 := congrFun h0 0
      have c1 := congrFun h0 1
      have c2 := congrFun h1 0
      simp [act] at c0 c1 c2
      exact ha (funext fun i => by fin_cases i <;> simp [c0, c1, c2])
    rcases hv with hv | hv
    · have e : bracket k ((0, ![1, 0]) : Carrier k) (a, 0) =
          ((0, -act k a ![1, 0]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      exact eq_top_of_odd_mem k h2 J hbr (by rw [← e]; exact hbr _ _ hx) (neg_ne_zero.2 hv)
    · have e : bracket k ((0, ![0, 1]) : Carrier k) (a, 0) =
          ((0, -act k a ![0, 1]) : Carrier k) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
          simp [bracket_apply, bracketFun, slBracket, sym, act]
      exact eq_top_of_odd_mem k h2 J hbr (by rw [← e]; exact hbr _ _ hx) (neg_ne_zero.2 hv)
  · have hu' : ((0, u) : Carrier k) ∈ J := by
      have := hhom _ hx 1
      rwa [decompose_one] at this
    exact eq_top_of_odd_mem k h2 J hbr hu' hu

end OspOneTwo

namespace OspOneTwo

variable (k : Type*) [Field k]

/-- The carrier of `osp(1|2) ⊕ osp(1|2)`, written as (even part) × (odd part). -/
abbrev Carrier₂ : Type _ := ((Fin 3 → k) × (Fin 3 → k)) × ((Fin 2 → k) × (Fin 2 → k))

/-- The grading of `osp(1|2) ⊕ osp(1|2)`: the two copies of `sl₂` even, the two `k²` odd. -/
def grading₂ : ZMod 2 → Submodule k (Carrier₂ k) := fun i =>
  if i = 0 then LinearMap.range (LinearMap.inl k _ _) else LinearMap.range (LinearMap.inr k _ _)

/-- The even elements of `osp(1|2) ⊕ osp(1|2)` are the pairs `(a, 0)`. -/
theorem mem_grading₂_zero {x : Carrier₂ k} : x ∈ grading₂ k 0 ↔ ∃ a, x = (a, 0) := by
  rw [grading₂, if_pos rfl, LinearMap.mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h]; rfl⟩, fun ⟨a, h⟩ => ⟨a, by rw [h]; rfl⟩⟩

/-- The odd elements of `osp(1|2) ⊕ osp(1|2)` are the pairs `(0, u)`. -/
theorem mem_grading₂_one {x : Carrier₂ k} : x ∈ grading₂ k 1 ↔ ∃ u, x = (0, u) := by
  rw [grading₂, if_neg (by decide), LinearMap.mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h]; rfl⟩, fun ⟨a, h⟩ => ⟨a, by rw [h]; rfl⟩⟩

/-- The carrier of `osp(1|2) ⊕ osp(1|2)` is the internal direct sum of its even and odd parts. -/
theorem grading₂_isInternal : DirectSum.IsInternal (grading₂ k) :=
  (DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
    (by ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
        revert x; decide)).2
    (by rw [grading₂, grading₂, if_pos rfl, if_neg (by decide)]
        exact LinearMap.isCompl_range_inl_inr)

/-- The decomposition of `osp(1|2) ⊕ osp(1|2)` into its even and odd parts. -/
scoped instance : DirectSum.Decomposition (grading₂ k) :=
  (grading₂_isInternal k).chooseDecomposition

/-- The projection onto the first copy of `osp(1|2)`. -/
def π₁ : Carrier₂ k →ₗ[k] Carrier k :=
  LinearMap.prodMap (LinearMap.fst k _ _) (LinearMap.fst k _ _)

/-- The projection onto the second copy of `osp(1|2)`. -/
def π₂ : Carrier₂ k →ₗ[k] Carrier k :=
  LinearMap.prodMap (LinearMap.snd k _ _) (LinearMap.snd k _ _)

/-- The inclusion of the first copy of `osp(1|2)`. -/
def ι₁ : Carrier k →ₗ[k] Carrier₂ k :=
  LinearMap.prodMap (LinearMap.inl k _ _) (LinearMap.inl k _ _)

/-- The inclusion of the second copy of `osp(1|2)`. -/
def ι₂ : Carrier k →ₗ[k] Carrier₂ k :=
  LinearMap.prodMap (LinearMap.inr k _ _) (LinearMap.inr k _ _)

/-- The first projection undoes the first inclusion. -/
theorem π₁_ι₁ (z : Carrier k) : π₁ k (ι₁ k z) = z := rfl
/-- The second projection undoes the second inclusion. -/
theorem π₂_ι₂ (z : Carrier k) : π₂ k (ι₂ k z) = z := rfl
/-- The first projection kills the second copy. -/
theorem π₁_ι₂ (z : Carrier k) : π₁ k (ι₂ k z) = 0 := rfl
/-- The second projection kills the first copy. -/
theorem π₂_ι₁ (z : Carrier k) : π₂ k (ι₁ k z) = 0 := rfl

/-- Every element is the sum of its two copies. -/
theorem eq_ι₁_add_ι₂ (p : Carrier₂ k) : p = ι₁ k (π₁ k p) + ι₂ k (π₂ k p) :=
  Prod.ext (Prod.ext (by simp [ι₁, ι₂, π₁, π₂]) (by simp [ι₁, ι₂, π₁, π₂]))
    (Prod.ext (by simp [ι₁, ι₂, π₁, π₂]) (by simp [ι₁, ι₂, π₁, π₂]))

/-- An element with both projections zero is zero. -/
theorem eq_zero_of_π (p : Carrier₂ k) (h1 : π₁ k p = 0) (h2 : π₂ k p = 0) : p = 0 := by
  rw [eq_ι₁_add_ι₂ k p, h1, h2, map_zero, map_zero, add_zero]

/-- The componentwise bracket of `osp(1|2) ⊕ osp(1|2)`. -/
def bracket₂ : Carrier₂ k →ₗ[k] Carrier₂ k →ₗ[k] Carrier₂ k :=
  ((bracket k).compl₁₂ (π₁ k) (π₁ k)).compr₂ (ι₁ k) +
    ((bracket k).compl₁₂ (π₂ k) (π₂ k)).compr₂ (ι₂ k)

/-- The componentwise bracket, written through the projections and inclusions. -/
theorem bracket₂_apply (x y : Carrier₂ k) : bracket₂ k x y =
    ι₁ k (bracket k (π₁ k x) (π₁ k y)) + ι₂ k (bracket k (π₂ k x) (π₂ k y)) := rfl

/-- The first projection carries the bracket to the bracket of `osp(1|2)`. -/
theorem π₁_bracket₂ (x y : Carrier₂ k) :
    π₁ k (bracket₂ k x y) = bracket k (π₁ k x) (π₁ k y) := by
  rw [bracket₂_apply, map_add, π₁_ι₁, π₁_ι₂, add_zero]

/-- The second projection carries the bracket to the bracket of `osp(1|2)`. -/
theorem π₂_bracket₂ (x y : Carrier₂ k) :
    π₂ k (bracket₂ k x y) = bracket k (π₂ k x) (π₂ k y) := by
  rw [bracket₂_apply, map_add, π₂_ι₁, π₂_ι₂, zero_add]

/-- The first projection preserves the degree. -/
theorem π₁_mem {i : ZMod 2} {x : Carrier₂ k} (hx : x ∈ grading₂ k i) :
    π₁ k x ∈ grading k i := by
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · obtain ⟨a, rfl⟩ := (mem_grading₂_zero k).1 hx
    exact (mem_grading_zero k).2 ⟨a.1, rfl⟩
  · obtain ⟨u, rfl⟩ := (mem_grading₂_one k).1 hx
    exact (mem_grading_one k).2 ⟨u.1, rfl⟩

/-- The second projection preserves the degree. -/
theorem π₂_mem {i : ZMod 2} {x : Carrier₂ k} (hx : x ∈ grading₂ k i) :
    π₂ k x ∈ grading k i := by
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · obtain ⟨a, rfl⟩ := (mem_grading₂_zero k).1 hx
    exact (mem_grading_zero k).2 ⟨a.2, rfl⟩
  · obtain ⟨u, rfl⟩ := (mem_grading₂_one k).1 hx
    exact (mem_grading_one k).2 ⟨u.2, rfl⟩

/-- The first inclusion preserves the degree. -/
theorem ι₁_mem {i : ZMod 2} {z : Carrier k} (hz : z ∈ grading k i) :
    ι₁ k z ∈ grading₂ k i := by
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · obtain ⟨a, rfl⟩ := (mem_grading_zero k).1 hz
    exact (mem_grading₂_zero k).2 ⟨(a, 0), rfl⟩
  · obtain ⟨u, rfl⟩ := (mem_grading_one k).1 hz
    exact (mem_grading₂_one k).2 ⟨(u, 0), rfl⟩

/-- The second inclusion preserves the degree. -/
theorem ι₂_mem {i : ZMod 2} {z : Carrier k} (hz : z ∈ grading k i) :
    ι₂ k z ∈ grading₂ k i := by
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · obtain ⟨a, rfl⟩ := (mem_grading_zero k).1 hz
    exact (mem_grading₂_zero k).2 ⟨(0, a), rfl⟩
  · obtain ⟨u, rfl⟩ := (mem_grading_one k).1 hz
    exact (mem_grading₂_one k).2 ⟨(0, u), rfl⟩

/-- `[L_i, L_j] ⊆ L_{i+j}` for `osp(1|2) ⊕ osp(1|2)`. -/
theorem bracket₂_mem (i j : ZMod 2) (x y : Carrier₂ k) :
    x ∈ grading₂ k i → y ∈ grading₂ k j → bracket₂ k x y ∈ grading₂ k (i + j) := fun hx hy =>
  Submodule.add_mem _ (ι₁_mem k (bracket_mem k i j _ _ (π₁_mem k hx) (π₁_mem k hy)))
    (ι₂_mem k (bracket_mem k i j _ _ (π₂_mem k hx) (π₂_mem k hy)))

/-- Super skew-symmetry of the bracket of `osp(1|2) ⊕ osp(1|2)`. -/
theorem skew₂ (i j : ZMod 2) (x y : Carrier₂ k) : x ∈ grading₂ k i → y ∈ grading₂ k j →
    bracket₂ k x y = -((-1 : k) ^ (i.val * j.val) • bracket₂ k y x) := fun hx hy => by
  rw [bracket₂_apply, bracket₂_apply, skew k i j _ _ (π₁_mem k hx) (π₁_mem k hy),
    skew k i j _ _ (π₂_mem k hx) (π₂_mem k hy), map_neg, map_neg, map_smul, map_smul,
    smul_add, neg_add]

/-- The super Jacobi identity of `osp(1|2) ⊕ osp(1|2)`. -/
theorem jacobi₂ (i j l : ZMod 2) (x y z : Carrier₂ k) :
    x ∈ grading₂ k i → y ∈ grading₂ k j → z ∈ grading₂ k l →
    (-1 : k) ^ (i.val * l.val) • bracket₂ k (bracket₂ k x y) z +
      (-1 : k) ^ (j.val * i.val) • bracket₂ k (bracket₂ k y z) x +
        (-1 : k) ^ (l.val * j.val) • bracket₂ k (bracket₂ k z x) y = 0 := fun hx hy hz => by
  refine eq_zero_of_π k _ ?_ ?_
  · rw [map_add, map_add, map_smul, map_smul, map_smul, π₁_bracket₂, π₁_bracket₂, π₁_bracket₂,
      π₁_bracket₂, π₁_bracket₂, π₁_bracket₂]
    exact jacobi k i j l _ _ _ (π₁_mem k hx) (π₁_mem k hy) (π₁_mem k hz)
  · rw [map_add, map_add, map_smul, map_smul, map_smul, π₂_bracket₂, π₂_bracket₂, π₂_bracket₂,
      π₂_bracket₂, π₂_bracket₂, π₂_bracket₂]
    exact jacobi k i j l _ _ _ (π₂_mem k hx) (π₂_mem k hy) (π₂_mem k hz)

/-- `osp(1|2) ⊕ osp(1|2)` as a Lie superalgebra. -/
def lie₂ : LieSuperalgebra (grading₂ k) where
  bracket := bracket₂ k
  bracket_mem := bracket₂_mem k
  skew := skew₂ k
  jacobi := jacobi₂ k

/-- The first summand `osp(1|2) ⊕ 0`. -/
def ideal₁ : Submodule k (Carrier₂ k) := LinearMap.range (ι₁ k)

/-- The second summand `0 ⊕ osp(1|2)`. -/
def ideal₂ : Submodule k (Carrier₂ k) := LinearMap.range (ι₂ k)

/-- The homogeneous components of `ι₁ z` are the images of those of `z`. -/
theorem decompose₂_ι₁ (z : Carrier k) (i : ZMod 2) :
    (DirectSum.decompose (grading₂ k) (ι₁ k z) i : Carrier₂ k) =
      ι₁ k (DirectSum.decompose (grading k) z i) := by
  obtain ⟨a, u⟩ := z
  have e : ι₁ k (a, u) = ι₁ k (a, 0) + ι₁ k (0, u) := by rw [← map_add]; simp
  have h0 : ι₁ k (a, 0) ∈ grading₂ k 0 := ι₁_mem k ((mem_grading_zero k).2 ⟨a, rfl⟩)
  have h1 : ι₁ k (0, u) ∈ grading₂ k 1 := ι₁_mem k ((mem_grading_one k).2 ⟨u, rfl⟩)
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · rw [decompose_zero, e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h0, DirectSum.decompose_of_mem_ne _ h1 (by decide),
      add_zero]
  · rw [decompose_one, e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h1, DirectSum.decompose_of_mem_ne _ h0 (by decide),
      zero_add]

/-- The homogeneous components of `ι₂ z` are the images of those of `z`. -/
theorem decompose₂_ι₂ (z : Carrier k) (i : ZMod 2) :
    (DirectSum.decompose (grading₂ k) (ι₂ k z) i : Carrier₂ k) =
      ι₂ k (DirectSum.decompose (grading k) z i) := by
  obtain ⟨a, u⟩ := z
  have e : ι₂ k (a, u) = ι₂ k (a, 0) + ι₂ k (0, u) := by rw [← map_add]; simp
  have h0 : ι₂ k (a, 0) ∈ grading₂ k 0 := ι₂_mem k ((mem_grading_zero k).2 ⟨a, rfl⟩)
  have h1 : ι₂ k (0, u) ∈ grading₂ k 1 := ι₂_mem k ((mem_grading_one k).2 ⟨u, rfl⟩)
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  rcases h with rfl | rfl
  · rw [decompose_zero, e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h0, DirectSum.decompose_of_mem_ne _ h1 (by decide),
      add_zero]
  · rw [decompose_one, e, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h1, DirectSum.decompose_of_mem_ne _ h0 (by decide),
      zero_add]

/-- A homogeneous subspace absorbing the bracket of `osp(1|2) ⊕ osp(1|2)` and lying in a summand
`range ι` (`ι` one of the two inclusions, `π` its projection) is `0` or that summand. -/
theorem eq_bot_or_eq_range (h2 : (2 : k) ≠ 0) (ι : Carrier k →ₗ[k] Carrier₂ k)
    (π : Carrier₂ k →ₗ[k] Carrier k) (hπι : ∀ z, π (ι z) = z)
    (hdec : ∀ z i, (DirectSum.decompose (grading₂ k) (ι z) i : Carrier₂ k) =
      ι (DirectSum.decompose (grading k) z i))
    (hbr : ∀ x z, bracket₂ k (ι x) (ι z) = ι (bracket k x z)) (I : Submodule k (Carrier₂ k))
    (hhom : ∀ x ∈ I, ∀ i, (DirectSum.decompose (grading₂ k) x i : Carrier₂ k) ∈ I)
    (hI : ∀ x, ∀ y ∈ I, bracket₂ k x y ∈ I) (hle : I ≤ LinearMap.range ι) :
    I = ⊥ ∨ I = LinearMap.range ι := by
  have hinj : Function.Injective ι := fun a b h => by rw [← hπι a, h, hπι]
  rcases eq_bot_or_eq_top k h2 (I.comap ι)
      (fun z hz i => by rw [Submodule.mem_comap, ← hdec]; exact hhom _ hz i)
      (fun x z hz => by rw [Submodule.mem_comap, ← hbr]; exact hI _ _ hz) with h | h
  · refine Or.inl (eq_bot_iff.2 fun p hp => ?_)
    obtain ⟨z, rfl⟩ := hle hp
    have hz : z ∈ I.comap ι := hp
    rw [h, Submodule.mem_bot] at hz
    rw [hz, map_zero]; exact Submodule.zero_mem _
  · refine Or.inr (le_antisymm hle ?_)
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ I.comap ι := by rw [h]; exact Submodule.mem_top
    exact hz

/-- On the first copy the bracket is that of `osp(1|2)`. -/
theorem bracket₂_ι₁ (x z : Carrier k) : bracket₂ k (ι₁ k x) (ι₁ k z) = ι₁ k (bracket k x z) := by
  rw [bracket₂_apply, π₁_ι₁, π₁_ι₁, π₂_ι₁, π₂_ι₁, map_zero, map_zero,
    add_zero]

/-- On the second copy the bracket is that of `osp(1|2)`. -/
theorem bracket₂_ι₂ (x z : Carrier k) : bracket₂ k (ι₂ k x) (ι₂ k z) = ι₂ k (bracket k x z) := by
  rw [bracket₂_apply, π₂_ι₂, π₂_ι₂, π₁_ι₂, π₁_ι₂, map_zero, map_zero,
    zero_add]

/-- Each summand absorbs the bracket: `[x, ι₁ z] = ι₁ [π₁ x, z]`. -/
theorem bracket₂_ideal₁ (x : Carrier₂ k) (y : Carrier₂ k) (hy : y ∈ ideal₁ k) :
    bracket₂ k x y ∈ ideal₁ k := by
  obtain ⟨z, rfl⟩ := hy
  refine ⟨bracket k (π₁ k x) z, ?_⟩
  rw [bracket₂_apply, π₁_ι₁, π₂_ι₁, map_zero, map_zero, add_zero]

/-- Each summand absorbs the bracket: `[x, ι₂ z] = ι₂ [π₂ x, z]`. -/
theorem bracket₂_ideal₂ (x : Carrier₂ k) (y : Carrier₂ k) (hy : y ∈ ideal₂ k) :
    bracket₂ k x y ∈ ideal₂ k := by
  obtain ⟨z, rfl⟩ := hy
  refine ⟨bracket k (π₂ k x) z, ?_⟩
  rw [bracket₂_apply, π₂_ι₂, π₁_ι₂, map_zero, map_zero, zero_add]

/-- The two summands are complementary. -/
theorem isCompl_ideal : IsCompl (ideal₁ k) (ideal₂ k) := by
  refine ⟨Submodule.disjoint_def.2 fun p h1 h2 => ?_, codisjoint_iff.2 (eq_top_iff.2 fun p _ => ?_)⟩
  · obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have := congrArg (π₁ k) hb
    rw [π₁_ι₂, π₁_ι₁] at this
    rw [← this, map_zero]
  · rw [eq_ι₁_add_ι₂ k p]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

end OspOneTwo
