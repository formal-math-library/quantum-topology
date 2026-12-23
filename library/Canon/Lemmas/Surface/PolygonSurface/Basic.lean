/-
Spaces cut into polygons whose sides are glued in pairs.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Spaces made of polygons

A polygon with `n` sides is the closed unit disc, its `k`-th side running from the `k`-th to the
next of `n` equally spaced points of the circle.  A presentation of a space by polygons covers it
by images of finitely many polygons, injectively on the open discs, with the open sides identified
in pairs by linear maps; nothing is asked at the corners.

* `Surface.PolygonPresentation`: the presentations.
* `Surface.PolygonPresentation.eulerNumber`: corners' images minus edges plus polygons.
* `Surface.PolygonPresentation.transfer`: the same space cut into other polygons whose sides are
  sides of the given ones.
-/

open Set Metric
open scoped Real

namespace Surface

/-- The point at the time `t` on the circle run through in the time `n`. -/
noncomputable def rim (n : ℕ) (t : ℝ) : ℂ :=
  (Circle.exp (2 * π * t / n) : ℂ)

/-- A parameter of a side kept or reversed. -/
def turnParam (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - t else t

/-- Turning twice. -/
theorem turnParam_turnParam (a b : Bool) (t : ℝ) :
    turnParam a (turnParam b t) = turnParam (xor a b) t := by
  cases a <;> cases b <;> simp [turnParam]

/-- Turning twice the same way. -/
@[simp]
theorem turnParam_self (b : Bool) (t : ℝ) : turnParam b (turnParam b t) = t := by
  cases b <;> simp [turnParam]

/-- Turning keeps the closed interval. -/
theorem turnParam_mem_Icc {b : Bool} {t : ℝ} :
    turnParam b t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  cases b
  · simp [turnParam]
  · simp only [turnParam, if_true, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Turning keeps the open interval. -/
theorem turnParam_mem_Ioo {b : Bool} {t : ℝ} :
    turnParam b t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · simp [turnParam]
  · simp only [turnParam, if_true, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The circle is run through continuously. -/
theorem continuous_rim (n : ℕ) : Continuous (rim n) :=
  continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))

/-- The points of the rim have norm one. -/
@[simp]
theorem norm_rim (n : ℕ) (t : ℝ) : ‖rim n t‖ = 1 :=
  Circle.norm_coe _

/-- The points of the rim lie in the disc. -/
theorem rim_mem_closedBall (n : ℕ) (t : ℝ) : rim n t ∈ closedBall (0 : ℂ) 1 := by
  simp

/-- Times add by multiplication. -/
theorem rim_add (n : ℕ) (s t : ℝ) : rim n (s + t) = rim n s * rim n t := by
  simp only [rim, mul_add, add_div, Circle.exp_add, Circle.coe_mul]

/-- Two times give one point exactly when they differ by whole rounds. -/
theorem rim_eq_rim_iff {n : ℕ} (hn : n ≠ 0) {s t : ℝ} :
    rim n s = rim n t ↔ ∃ m : ℤ, s = t + m * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [rim, Circle.coe_inj, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h
    nlinarith [Real.pi_pos]
  · subst h
    field_simp

/-- Whole rounds change nothing. -/
theorem rim_add_int_mul {n : ℕ} (hn : n ≠ 0) (t : ℝ) (m : ℤ) : rim n (t + m * n) = rim n t :=
  (rim_eq_rim_iff hn).2 ⟨m, rfl⟩

/-- An index may be reduced modulo the number of sides. -/
theorem rim_mod_add {n : ℕ} (hn : n ≠ 0) (k : ℕ) (t : ℝ) :
    rim n ((k % n : ℕ) + t) = rim n (k + t) := by
  refine ((rim_eq_rim_iff hn).2 ⟨((k / n : ℕ) : ℤ), ?_⟩).symm
  have h : (k : ℝ) = (k % n : ℕ) + (n : ℝ) * (k / n : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k n).symm
  rw [Int.cast_natCast]
  linarith

/-- Every point of the circle is on the rim. -/
theorem exists_rim_eq {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) n, rim n t = z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ :=
    ⟨_, Circle.exp_arg _⟩
  refine ⟨toIcoMod hn' 0 (θ * n / (2 * π)), toIcoMod_mem_Ico' hn' _, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, rim_add_int_mul hn, rim,
    show 2 * π * (θ * n / (2 * π)) / n = θ by field_simp, hθ]

/-- An inner point of one side is on no other closed side. -/
theorem eq_of_rim_eq {n k l : ℕ} (hk : k < n) (hl : l < n) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : rim n (k + t) = rim n (l + u)) : k = l ∧ t = u := by
  obtain ⟨m, hm⟩ := (rim_eq_rim_iff (by omega)).1 h
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast hl
  have hn : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [ht.1, hu.2, Nat.cast_nonneg (α := ℝ) k]
    · exact h0
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      nlinarith [ht.2, hu.1, Nat.cast_nonneg (α := ℝ) l]
  subst hm0
  rcases lt_trichotomy k l with h0 | h0 | h0
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    linarith [ht.2, hu.1]
  · subst h0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    exact ⟨rfl, by linarith⟩
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    linarith [ht.1, hu.2]

/-- A presentation of a space by polygons glued along their sides. -/
structure PolygonPresentation (X : Type*) [TopologicalSpace X] (ι : Type) where
  /-- The number of sides of a polygon. -/
  sides : ι → ℕ
  /-- A polygon has two sides at least. -/
  two_le : ∀ i, 2 ≤ sides i
  /-- The map of a polygon. -/
  map : ι → ℂ → X
  /-- It is continuous on the disc. -/
  continuousOn : ∀ i, ContinuousOn (map i) (closedBall 0 1)
  /-- The side glued to a side. -/
  partner : (Σ i, Fin (sides i)) → Σ i, Fin (sides i)
  /-- Gluing is an involution. -/
  partner_partner : ∀ s, partner (partner s) = s
  /-- No side is glued to itself. -/
  partner_ne : ∀ s, partner s ≠ s
  /-- Whether a side is glued with its direction reversed. -/
  flipped : (Σ i, Fin (sides i)) → Bool
  /-- Glued sides have one image. -/
  glue : ∀ s : Σ i, Fin (sides i), ∀ t ∈ Icc (0 : ℝ) 1,
    map s.1 (rim (sides s.1) (s.2 + t)) =
      map (partner s).1 (rim (sides (partner s).1) ((partner s).2 + turnParam (flipped s) t))
  /-- The space is covered. -/
  cover : ∀ x, ∃ i, ∃ z ∈ closedBall (0 : ℂ) 1, map i z = x
  /-- A point of an open disc shares its image with no other. -/
  interior_inj : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    map j w = map i z → j = i ∧ w = z
  /-- A point of an open side shares its image with its partner only. -/
  side_inj : ∀ s : Σ i, Fin (sides i), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    map j w = map s.1 (rim (sides s.1) (s.2 + t)) →
      (j = s.1 ∧ w = rim (sides s.1) (s.2 + t)) ∨
        (j = (partner s).1 ∧
          w = rim (sides (partner s).1) ((partner s).2 + turnParam (flipped s) t))

namespace PolygonPresentation

variable {X : Type*} [TopologicalSpace X] {ι κ : Type} (P : PolygonPresentation X ι)

/-- The sides of a presentation. -/
abbrev Side : Type :=
  Σ i, Fin (P.sides i)

/-- The image of the point `t` of a side. -/
noncomputable def point (s : P.Side) (t : ℝ) : X :=
  P.map s.1 (rim (P.sides s.1) (s.2 + t))

/-- The images of the sides are continuous. -/
theorem continuous_point (s : P.Side) : Continuous (P.point s) :=
  (P.continuousOn s.1).comp_continuous ((continuous_rim _).comp (by fun_prop)) fun _ =>
    rim_mem_closedBall _ _

/-- Glued sides have one image. -/
theorem point_partner (s : P.Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.point s t = P.point (P.partner s) (turnParam (P.flipped s) t) :=
  P.glue s t ht

/-- The side after a side in its polygon. -/
def next (s : P.Side) : P.Side :=
  ⟨s.1, ⟨(s.2 + 1) % P.sides s.1, Nat.mod_lt _ (by have := P.two_le s.1; omega)⟩⟩

/-- A side ends where the next begins. -/
theorem point_one (s : P.Side) : P.point s 1 = P.point (P.next s) 0 := by
  rw [point, point]
  simp only [next]
  rw [rim_mod_add (by have := P.two_le s.1; omega), Nat.cast_add, Nat.cast_one, add_zero]

/-- The next side is another one. -/
theorem next_ne (s : P.Side) : P.next s ≠ s := fun h => by
  obtain ⟨i, k⟩ := s
  have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
  have := P.two_le i
  have := k.2
  simp only at h2
  rcases Nat.lt_or_ge (k + 1) (P.sides i) with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h2; omega
  · rw [show (k : ℕ) + 1 = P.sides i by omega, Nat.mod_self] at h2; omega

/-- An inner point of a side equals a point of another closed side only across the gluing. -/
theorem point_eq_point {s r : P.Side} {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : P.point r u = P.point s t) :
    (r = s ∧ u = t) ∨ (r = P.partner s ∧ u = turnParam (P.flipped s) t) := by
  have key : ∀ q : P.Side, ∀ v ∈ Ioo (0 : ℝ) 1, r.1 = q.1 →
      rim (P.sides r.1) (r.2 + u) = rim (P.sides q.1) (q.2 + v) → r = q ∧ u = v := by
    intro q v hv hi he
    obtain ⟨i, k⟩ := q
    obtain ⟨i', l⟩ := r
    subst hi
    obtain ⟨h₁, h₂⟩ := eq_of_rim_eq k.2 l.2 hv hu he.symm
    exact ⟨by rw [Fin.ext h₁], h₂.symm⟩
  rcases P.side_inj s t ht r.1 _ (rim_mem_closedBall _ _) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (key s t ht h₁ h₂)
  · exact Or.inr (key _ _ (turnParam_mem_Ioo.2 ht) h₁ h₂)

/-- The gluing is reversed seen from either side. -/
theorem flipped_partner (s : P.Side) : P.flipped (P.partner s) = P.flipped s := by
  have ht : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := turnParam_mem_Icc (b := P.flipped s).2 (Ioo_subset_Icc_self ht)
  have h := (P.point_partner (P.partner s) h1).symm.trans
    (P.point_partner s (Ioo_subset_Icc_self ht)).symm
  rw [P.partner_partner, turnParam_turnParam] at h
  rcases P.point_eq_point ht (turnParam_mem_Icc.2 (Ioo_subset_Icc_self ht)) h with ⟨-, h⟩ | ⟨h, -⟩
  · revert h
    cases P.flipped s <;> cases P.flipped (P.partner s) <;> norm_num [turnParam]
  · exact (P.partner_ne s h.symm).elim

/-- The images of the corners. -/
def vertexSet : Set X :=
  range fun s : P.Side => P.point s 0

/-- The start of a side is a vertex. -/
theorem point_zero_mem (s : P.Side) : P.point s 0 ∈ P.vertexSet :=
  ⟨s, rfl⟩

/-- The end of a side is a vertex. -/
theorem point_one_mem (s : P.Side) : P.point s 1 ∈ P.vertexSet :=
  P.point_one s ▸ P.point_zero_mem _

/-- An inner point of a side is no vertex. -/
theorem point_notMem_vertexSet (s : P.Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.point s t ∉ P.vertexSet := by
  rintro ⟨r, hr⟩
  rcases P.point_eq_point ht (left_mem_Icc.2 zero_le_one) hr with ⟨-, h⟩ | ⟨-, h⟩
  · exact ht.1.ne h
  · exact (turnParam_mem_Ioo.2 ht).1.ne h

/-- The vertices are finitely many. -/
theorem finite_vertexSet [Finite ι] : P.vertexSet.Finite :=
  finite_range _

/-- The number of vertices minus that of edges plus that of polygons. -/
noncomputable def eulerNumber [Fintype ι] : ℤ :=
  P.vertexSet.ncard - ((∑ i, P.sides i : ℕ) : ℤ) / 2 + Fintype.card ι

/-- Two polygons share an edge. -/
def Adjacent (i j : ι) : Prop :=
  ∃ s : P.Side, s.1 = i ∧ (P.partner s).1 = j

/-- Adjacency is symmetric. -/
theorem Adjacent.symm {i j : ι} (h : P.Adjacent i j) : P.Adjacent j i := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨P.partner s, rfl, by rw [P.partner_partner]⟩

/-- The polygons are joined through edges, and there is one. -/
def IsConnected : Prop :=
  Nonempty ι ∧ ∀ i j, Relation.ReflTransGen P.Adjacent i j

section Transfer

variable (sides' : κ → ℕ) (two_le' : ∀ i, 2 ≤ sides' i) (map' : κ → ℂ → X)
  (continuousOn' : ∀ i, ContinuousOn (map' i) (closedBall 0 1))
  (cover' : ∀ x, ∃ i, ∃ z ∈ closedBall (0 : ℂ) 1, map' i z = x)
  (interior_inj' : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    map' j w = map' i z → j = i ∧ w = z)
  (σ : (Σ i, Fin (sides' i)) ↪ P.Side) (ε : (Σ i, Fin (sides' i)) → Bool)
  (hσ : ∀ s, ∃ r, σ r = P.partner (σ s))
  (hpoint : ∀ s : Σ i, Fin (sides' i), ∀ t ∈ Icc (0 : ℝ) 1,
    map' s.1 (rim (sides' s.1) (s.2 + t)) = P.point (σ s) (turnParam (ε s) t))

/-- The space of a presentation cut into other polygons whose sides are sides of the old ones. -/
noncomputable def transfer : PolygonPresentation X κ where
  sides := sides'
  two_le := two_le'
  map := map'
  continuousOn := continuousOn'
  partner s := (hσ s).choose
  partner_partner s := σ.injective (by
    rw [(hσ _).choose_spec, (hσ s).choose_spec, P.partner_partner])
  partner_ne s h := P.partner_ne (σ s) (by rw [← (hσ s).choose_spec, h])
  flipped s := xor (ε (hσ s).choose) (xor (P.flipped (σ s)) (ε s))
  glue s t ht := by
    rw [hpoint s t ht, P.point_partner _ (turnParam_mem_Icc.2 ht),
      hpoint _ _ (turnParam_mem_Icc.2 ht), (hσ s).choose_spec]
    simp [turnParam_turnParam]
  cover := cover'
  interior_inj := interior_inj'
  side_inj s t ht j w hw he := by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with hw1 | hw1
    swap
    · obtain ⟨h₁, h₂⟩ :=
        interior_inj' j w (mem_ball_zero_iff.2 hw1) s.1 _ (rim_mem_closedBall _ _) he.symm
      rw [← h₂, norm_rim] at hw1
      exact absurd hw1 (lt_irrefl _)
    have hn : sides' j ≠ 0 := by have := two_le' j; omega
    obtain ⟨T, hT, rfl⟩ := exists_rim_eq hn hw1
    obtain ⟨l, hl, u, hu, rfl⟩ : ∃ l < sides' j, ∃ u ∈ Icc (0 : ℝ) 1, (l : ℝ) + u = T :=
      ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊,
        ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩, by ring⟩
    set r : Σ i, Fin (sides' i) := ⟨j, ⟨l, hl⟩⟩
    have he' : P.point (σ r) (turnParam (ε r) u) = P.point (σ s) (turnParam (ε s) t) :=
      (hpoint r u hu).symm.trans (he.trans (hpoint s t (Ioo_subset_Icc_self ht)))
    rcases P.point_eq_point (turnParam_mem_Ioo.2 ht) (turnParam_mem_Icc.2 hu) he' with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain rfl := σ.injective h₁
      refine Or.inl ⟨rfl, ?_⟩
      have := congrArg (turnParam (ε r)) h₂
      simp only [turnParam_self] at this
      simp only [r, this]
    · rw [← (hσ s).choose_spec] at h₁
      have h₁' := σ.injective h₁
      refine Or.inr ⟨congrArg Sigma.fst h₁', ?_⟩
      have := congrArg (turnParam (ε r)) h₂
      simp only [turnParam_self, turnParam_turnParam] at this
      rw [← h₁', ← this]

variable {P}

/-- The points of the new sides. -/
theorem transfer_point (s : Σ i, Fin (sides' i)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.transfer sides' two_le' map' continuousOn' cover' interior_inj' σ ε hσ hpoint).point s t =
      P.point (σ s) (turnParam (ε s) t) :=
  hpoint s t ht

/-- The new pairing follows the old. -/
theorem transfer_partner (s : Σ i, Fin (sides' i)) :
    σ ((P.transfer sides' two_le' map' continuousOn' cover' interior_inj' σ ε hσ
      hpoint).partner s) = P.partner (σ s) :=
  (hσ s).choose_spec

/-- The new vertices are the ends of the kept sides. -/
theorem transfer_vertexSet :
    (P.transfer sides' two_le' map' continuousOn' cover' interior_inj' σ ε hσ hpoint).vertexSet =
      {x | ∃ s, P.point (σ s) 0 = x ∨ P.point (σ s) 1 = x} := by
  set Q := P.transfer sides' two_le' map' continuousOn' cover' interior_inj' σ ε hσ hpoint
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    change P.point (σ s) 0 = Q.point s 0 ∨ P.point (σ s) 1 = Q.point s 0
    rw [transfer_point _ _ _ _ _ _ σ ε hσ hpoint s (left_mem_Icc.2 zero_le_one)]
    cases ε s <;> simp [turnParam]
  · rintro ⟨s, hs⟩
    have h0 := transfer_point _ two_le' _ continuousOn' cover' interior_inj' σ ε hσ hpoint s
      (t := 0) (left_mem_Icc.2 zero_le_one)
    have h1 := transfer_point _ two_le' _ continuousOn' cover' interior_inj' σ ε hσ hpoint s
      (t := 1) (right_mem_Icc.2 zero_le_one)
    cases hε : ε s <;> simp only [hε, turnParam, if_true, if_false, Bool.false_eq_true,
      sub_zero, sub_self] at h0 h1
    · rcases hs with rfl | rfl
      · exact h0 ▸ Q.point_zero_mem s
      · exact h1 ▸ Q.point_one_mem s
    · rcases hs with rfl | rfl
      · exact h1 ▸ Q.point_one_mem s
      · exact h0 ▸ Q.point_zero_mem s

end Transfer

end PolygonPresentation

end Surface
