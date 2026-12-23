/-
A star between the strands of a drawn web.
-/
import Canon.Lemmas.Jordan.StripStars

/-!
# A star between the strands of a drawn web

Some layers of a drawn web consist of strands on the left, of a star or an arc, and of strands on
the right that give way to it. Two such pictures with the same ends are carried onto each other by a
homeomorphism of the plane that moves only points of these layers.

## Main definitions

* `Skein.WebDrawing.graph`: the graph of a function of the height.
* `Skein.WebDrawing.sideStrands`: the strands beside a piece.
* `Skein.WebDrawing.IsSideStar`: a star between strands.
* `Skein.WebDrawing.IsSideArc`: an arc between strands.

## Main results

* `Skein.WebDrawing.IsSideStar.exists_homeomorph`, `Skein.WebDrawing.IsSideArc.exists_homeomorph`:
  the homeomorphism.
-/

open Set Complex Jordan

namespace Skein.WebDrawing

/-- The graph of a function of the height, between two heights. -/
def graph (f : ℝ → ℝ) (u v : ℝ) : Set ℂ := {z | z.im ∈ Icc u v ∧ z.re = f z.im}

/-- The graph of a continuous function is an arc. -/
theorem isArc_graph {f : ℝ → ℝ} {u v : ℝ} (hf : ContinuousOn f (Icc u v)) (h : u < v) :
    IsArc (graph f u v) ⟨f u, u⟩ ⟨f v, v⟩ := by
  have e : graph f u v = (fun y : ℝ => (⟨f y, y⟩ : ℂ)) '' Icc u v := by
    ext z
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨z.im, h₁, Complex.ext h₂.symm rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  rw [e]
  refine IsArc.of_Icc h ?_ fun y _ y' _ he => congrArg Complex.im he
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hf.prodMk continuousOn_id)

/-- The graph of a continuous function is closed. -/
theorem isClosed_graph {f : ℝ → ℝ} {u v : ℝ} (hf : Continuous f) : IsClosed (graph f u v) :=
  (isClosed_Icc.preimage continuous_im).inter (isClosed_eq continuous_re (hf.comp continuous_im))

/-- The walls between the strands beside a piece that takes up `g` strands. -/
def wall (l : ℕ) (g : ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ := k - 1 + if l < k then g y else 0

/-- The walls are continuous. -/
theorem continuous_wall {g : ℝ → ℝ} (hg : Continuous g) (l k : ℕ) : Continuous (wall l g k) := by
  unfold wall
  split_ifs <;> fun_prop

/-- The walls follow each other from the left to the right. -/
theorem wall_lt {g : ℝ → ℝ} {y : ℝ} (hg : 0 ≤ g y) (l k : ℕ) :
    wall l g k y < wall l g (k + 1) y := by
  unfold wall
  push_cast
  split_ifs
  · linarith
  · omega
  · linarith
  · linarith

/-- The strands beside a piece. -/
def sideStrands (h : ℝ) (l r : ℕ) (g : ℝ → ℝ) : Set ℂ :=
  {z | z.im ∈ Icc (-h) 0 ∧ ((∃ k < l, z.re = k) ∨ ∃ k < r, z.re = l + k + g z.im)}

/-- The strands beside a piece are walls. -/
theorem sideStrands_eq {h : ℝ} {l r : ℕ} {g : ℝ → ℝ} : sideStrands h l r g =
    {z | z.im ∈ Icc (-h) 0 ∧ ∃ k, (1 ≤ k ∧ k ≤ l + r) ∧ z.re = wall l g k z.im} := by
  ext z
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
    · exact ⟨k + 1, by omega, by rw [e, wall, if_neg (by omega)]; push_cast; ring⟩
    · exact ⟨l + k + 1, by omega, by rw [e, wall, if_pos (by omega)]; push_cast; ring⟩
  · rintro ⟨k, ⟨h₁, h₂⟩, e⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    rcases lt_or_ge k l with h | h
    · exact .inl ⟨k, h, by rw [e, wall, if_neg (by omega)]; push_cast; ring⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      exact .inr ⟨i, by omega, by rw [e, wall, if_pos (by omega)]; push_cast; ring⟩

/-- The numbers below a sum. -/
theorem exists_lt_add_iff {p q : ℕ} {P : ℕ → Prop} :
    (∃ i < p + q, P i) ↔ (∃ i < p, P i) ∨ ∃ i < q, P (p + i) := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases lt_or_ge i p with h' | h'
    · exact .inl ⟨i, h', h⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
      exact .inr ⟨j, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, by omega, h⟩
    · exact ⟨p + i, by omega, h⟩

/-- Vertical strands. -/
def vertical (h : ℝ) (w : ℕ) : Set ℂ := {z | z.im ∈ Icc (-h) 0 ∧ ∃ i < w, z.re = i}

/-- Vertical strands are strands beside an arc. -/
theorem vertical_eq (h : ℝ) (l r : ℕ) : vertical h (l + 1 + r) =
    sideStrands h l r (fun _ => 1) ∪ graph (fun _ => l) (-h) 0 := by
  ext z
  simp only [vertical, sideStrands, graph, mem_union, mem_ofPred_eq, exists_lt_add_iff,
    Nat.lt_one_iff, exists_eq_left, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    ← and_or_left, add_right_comm _ (1 : ℝ), or_right_comm (b := z.re = l)]

/-- The walls are carried onto the walls. -/
theorem image_walls {φ : ℂ → ℂ} {h : ℝ} {w w' : ℕ → ℝ → ℝ} {P : ℕ → Prop}
    (hφ : ∀ k, P k → ∀ y ∈ Icc (-h) 0, φ ⟨w k y, y⟩ = ⟨w' k y, y⟩) :
    φ '' {z | z.im ∈ Icc (-h) 0 ∧ ∃ k, P k ∧ z.re = w k z.im} =
      {z | z.im ∈ Icc (-h) 0 ∧ ∃ k, P k ∧ z.re = w' k z.im} := by
  ext z
  constructor
  · rintro ⟨z, ⟨h₁, k, hk, e⟩, rfl⟩
    have := hφ k hk _ h₁
    rw [← e] at this
    rw [show φ z = _ from this]
    exact ⟨h₁, k, hk, rfl⟩
  · rintro ⟨h₁, k, hk, e⟩
    exact ⟨⟨w k z.im, z.im⟩, ⟨h₁, k, hk, rfl⟩, by rw [hφ k hk _ h₁, ← e]⟩

/-- A star in the strip between the heights `-h` and `0`, with `l` strands on its left, which takes
up `g` strands. Its legs `a i` go from its centre `c` to the points `q i` on the sides of the
strip. -/
structure IsSideStar {ι : Type*} (h : ℝ) (l : ℕ) (g : ℝ → ℝ) (c : ℂ) (q : ι → ℂ) (a : ι → Set ℂ) :
    Prop where
  /-- The number of strands taken up is continuous. -/
  continuous : Continuous g
  /-- The number of strands taken up is not negative. -/
  nonneg : ∀ y ∈ Icc (-h) 0, 0 ≤ g y
  /-- The centre lies between the strands. -/
  center : c.im ∈ Ioo (-h) 0 ∧ c.re ∈ Ioo (l - 1 : ℝ) (l + g c.im)
  /-- The legs are arcs. -/
  isArc : ∀ i, IsArc (a i) c (q i)
  /-- The legs end on the sides of the strip. -/
  foot : ∀ i, (q i).im = 0 ∨ (q i).im = -h
  /-- The legs run between the strands. -/
  mem : ∀ i, ∀ z ∈ a i, z.re ∈ Ioo (l - 1 : ℝ) (l + g z.im) ∧ (z = q i ∨ z.im ∈ Ioo (-h) 0)
  /-- Different legs meet in the centre only. -/
  inter : ∀ i j, i ≠ j → a i ∩ a j = {c}

/-- Two stars between strands, with the same ends, are carried onto each other. -/
theorem IsSideStar.exists_homeomorph {ι : Type*} [Finite ι] {h : ℝ} {l : ℕ} {g g' : ℝ → ℝ}
    {c c' : ℂ} {q : ι → ℂ} {a a' : ι → Set ℂ} (H : IsSideStar h l g c q a)
    (H' : IsSideStar h l g' c' q a') (h₀ : g 0 = g' 0) (h₁ : g (-h) = g' (-h)) (r : ℕ) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-h) 0 → φ z = z) ∧
      φ '' (sideStrands h l r g ∪ ⋃ i, a i) = sideStrands h l r g' ∪ ⋃ i, a' i ∧ φ c = c' ∧
        ∀ i, φ '' a i = a' i := by
  have hh : 0 < h := by linarith [H.center.1.1, H.center.1.2]
  have key : ∀ {g : ℝ → ℝ} {c : ℂ} {a : ι → Set ℂ}, IsSideStar h l g c q a →
      ∃ f, f l = c ∧ IsStripStars h (l + r + 1) (wall l g) (fun _ => l) f q a := fun {g c a} H => by
    have hw : ∀ y, wall l g l y = l - 1 := fun y => by simp [wall]
    have hw' : ∀ y, wall l g (l + 1) y = l + g y := fun y => by simp [wall]
    exact ⟨_, Function.update_self .., isStripStars_of_star hh (by omega)
      (fun k y hy => wall_lt (H.nonneg y hy) l k) (by rw [hw, hw']; exact H.center) H.isArc H.foot
      (fun i z hz => by rw [hw, hw']; exact H.mem i z hz) H.inter⟩
  obtain ⟨f, hf, K⟩ := key H
  obtain ⟨f', hf', K'⟩ := key H'
  obtain ⟨φ, k₁, k₂, k₃, k₄⟩ := K.exists_homeomorph K' hh (continuous_wall H.continuous l)
    (continuous_wall H'.continuous l) (fun k _ y hy => wall_lt (H.nonneg y hy) l k)
    (fun k _ y hy => wall_lt (H'.nonneg y hy) l k) (fun k _ => by rw [wall, wall, h₀])
    fun k _ => by rw [wall, wall, h₁]
  refine ⟨φ, k₁, ?_, by rw [← hf, k₃ l (by omega), hf'], k₄⟩
  rw [sideStrands_eq, sideStrands_eq, image_union, image_iUnion, iUnion_congr k₄,
    image_walls fun k hk => k₂ k (by omega)]

/-- An arc that joins two points on the sides of the strip between the heights `-h` and `0`, with
`l` strands on its left. It takes up `g` strands. -/
structure IsSideArc (h : ℝ) (l : ℕ) (g : ℝ → ℝ) (p q : ℂ) (A : Set ℂ) : Prop where
  /-- The number of strands taken up is continuous. -/
  continuous : Continuous g
  /-- The number of strands taken up is not negative. -/
  nonneg : ∀ y ∈ Icc (-h) 0, 0 ≤ g y
  /-- The arc. -/
  isArc : IsArc A p q
  /-- The arc ends on the sides of the strip. -/
  ends : (p.im = 0 ∨ p.im = -h) ∧ (q.im = 0 ∨ q.im = -h)
  /-- The arc runs between the strands. -/
  mem : ∀ z ∈ A, z.re ∈ Ioo (l - 1 : ℝ) (l + g z.im) ∧ (z = p ∨ z = q ∨ z.im ∈ Ioo (-h) 0)

/-- An arc is a star with two legs. -/
theorem IsSideArc.exists_isSideStar {h : ℝ} {l : ℕ} {g : ℝ → ℝ} {p q : ℂ} {A : Set ℂ}
    (H : IsSideArc h l g p q A) : ∃ (c : ℂ) (a : Bool → Set ℂ),
      IsSideStar h l g c (fun b => cond b p q) a ∧ ⋃ b, a b = A := by
  obtain ⟨c, hc, hcp, hcq⟩ := H.isArc.exists_mem_ne
  obtain ⟨A₁, A₂, h₁, h₂, rfl, hI⟩ := H.isArc.exists_split hc hcp hcq
  have hp : p ∉ A₂ := fun hp => hcp (hI.subset ⟨h₁.left_mem, hp⟩).symm
  have hq : q ∉ A₁ := fun hq => hcq (hI.subset ⟨hq, h₂.right_mem⟩).symm
  refine ⟨c, fun b => cond b A₁ A₂, ⟨H.continuous, H.nonneg,
    ⟨((H.mem c hc).2.resolve_left hcp).resolve_left hcq, (H.mem c hc).1⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Bool.forall_bool.2 ⟨h₂, h₁.symm⟩
  · exact Bool.forall_bool.2 ⟨H.ends.2, H.ends.1⟩
  · refine Bool.forall_bool.2 ⟨fun z hz => ⟨(H.mem z (.inr hz)).1, ?_⟩,
      fun z hz => ⟨(H.mem z (.inl hz)).1, ?_⟩⟩
    · exact (H.mem z (.inr hz)).2.resolve_left fun e => hp (e ▸ hz)
    · exact (H.mem z (.inl hz)).2.imp_right fun h => h.resolve_left fun e => hq (e ▸ hz)
  · intro i j hij
    cases i <;> cases j
    exacts [absurd rfl hij, (inter_comm _ _).trans hI, hI, absurd rfl hij]
  · exact union_eq_iUnion.symm

/-- A vertical strand is an arc between strands. -/
theorem isSideArc_vertical {h : ℝ} (hh : 0 < h) (l : ℕ) :
    IsSideArc h l (fun _ => 1) ⟨l, -h⟩ ⟨l, 0⟩ (graph (fun _ => l) (-h) 0) := by
  refine ⟨continuous_const, fun _ _ => zero_le_one, isArc_graph continuousOn_const (by linarith),
    ⟨.inr rfl, .inl rfl⟩, fun z hz => ⟨?_, ?_⟩⟩
  · rw [hz.2]
    constructor <;> linarith
  · rcases hz.1.1.eq_or_lt with h₁ | h₁
    · exact .inl (Complex.ext hz.2 h₁.symm)
    · exact .inr (hz.1.2.eq_or_lt.imp (fun h₂ => Complex.ext hz.2 h₂) fun h₂ => ⟨h₁, h₂⟩)

/-- Two arcs between strands, with the same ends, are carried onto each other. -/
theorem IsSideArc.exists_homeomorph {h : ℝ} {l : ℕ} {g g' : ℝ → ℝ} {p q : ℂ} {A A' : Set ℂ}
    (H : IsSideArc h l g p q A) (H' : IsSideArc h l g' p q A') (h₀ : g 0 = g' 0)
    (h₁ : g (-h) = g' (-h)) (r : ℕ) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-h) 0 → φ z = z) ∧
      φ '' (sideStrands h l r g ∪ A) = sideStrands h l r g' ∪ A' := by
  obtain ⟨c, a, K, rfl⟩ := H.exists_isSideStar
  obtain ⟨c', a', K', rfl⟩ := H'.exists_isSideStar
  obtain ⟨φ, k₁, k₂, -⟩ := K.exists_homeomorph K' h₀ h₁ r
  exact ⟨φ, k₁, k₂⟩

end Skein.WebDrawing
