import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Blocks in the unit square

A block is an affine map of the plane, used on the open unit square. A block configuration is
a family of orientation-preserving blocks carrying the open unit square into itself with
pairwise disjoint images. Blocks compose and invert like affine maps; axis-parallel
rectangular blocks are the ones used for the tensor product, the associator and the braiding
of ribbon graphs over the square.
-/

open scoped ContDiff

namespace RibbonGraphB

/-- An affine map of the plane, recorded as the triple (image of the origin, image of the
first basis direction, image of the second basis direction). -/
abbrev Block : Type := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

namespace Block

/-- The linear part of a block `(o, u, v)`: `w ↦ w.1 • u + w.2 • v`. -/
def lin (m : Block) (w : ℝ × ℝ) : ℝ × ℝ := w.1 • m.2.1 + w.2 • m.2.2

/-- The affine map of the plane given by a block `(o, u, v)`: `p ↦ o + p.1 • u + p.2 • v`. -/
def app (m : Block) (p : ℝ × ℝ) : ℝ × ℝ := m.1 + p.1 • m.2.1 + p.2 • m.2.2

/-- The determinant of the linear part of a block. -/
def det (m : Block) : ℝ := m.2.1.1 * m.2.2.2 - m.2.1.2 * m.2.2.1

/-- The identity block. -/
def one : Block := ((0, 0), (1, 0), (0, 1))

/-- Composition of blocks: first `n`, then `m`. -/
def comp (m n : Block) : Block := (m.app n.1, m.lin n.2.1, m.lin n.2.2)

/-- The inverse block (meaningful when the determinant is not zero). -/
noncomputable def inv (m : Block) : Block :=
  ((-(m.1.1 * m.2.2.2 - m.1.2 * m.2.2.1) / m.det, -(m.1.2 * m.2.1.1 - m.1.1 * m.2.1.2) / m.det),
    (m.2.2.2 / m.det, -m.2.1.2 / m.det), (-m.2.2.1 / m.det, m.2.1.1 / m.det))

/-- The axis-parallel rectangular block with corner `(a, b)`, width `w` and height `h`. -/
def rect (a w b h : ℝ) : Block := ((a, b), (w, 0), (0, h))

/-- The map of space that moves the horizontal plane at height `t` by the block `P t` and
keeps heights: `(x, y, t) ↦ ((P t).app (x, y), t)`. -/
def tube (P : ℝ → Block) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (((P p.2.2).app (p.1, p.2.1)).1, ((P p.2.2).app (p.1, p.2.1)).2, p.2.2)

/-- First coordinate of the image of a point under a block. -/
theorem app_fst (m : Block) (p : ℝ × ℝ) :
    (m.app p).1 = m.1.1 + p.1 * m.2.1.1 + p.2 * m.2.2.1 := by
  simp [app]

/-- Second coordinate of the image of a point under a block. -/
theorem app_snd (m : Block) (p : ℝ × ℝ) :
    (m.app p).2 = m.1.2 + p.1 * m.2.1.2 + p.2 * m.2.2.2 := by
  simp [app]

/-- First coordinate of the image of a vector under the linear part of a block. -/
theorem lin_fst (m : Block) (p : ℝ × ℝ) : (m.lin p).1 = p.1 * m.2.1.1 + p.2 * m.2.2.1 := by
  simp [lin]

/-- Second coordinate of the image of a vector under the linear part of a block. -/
theorem lin_snd (m : Block) (p : ℝ × ℝ) : (m.lin p).2 = p.1 * m.2.1.2 + p.2 * m.2.2.2 := by
  simp [lin]

/-- The identity block acts as the identity. -/
@[simp] theorem app_one (p : ℝ × ℝ) : one.app p = p := by
  ext <;> simp [app, one]

/-- The linear part of the identity block is the identity. -/
@[simp] theorem lin_one (p : ℝ × ℝ) : one.lin p = p := by
  ext <;> simp [lin, one]

/-- The determinant of the identity block is one. -/
@[simp] theorem det_one : one.det = 1 := by
  simp [det, one]

/-- A composite block acts as the composite map. -/
theorem app_comp (m n : Block) (p : ℝ × ℝ) : (m.comp n).app p = m.app (n.app p) := by
  ext
  · simp only [app_fst, app_snd, comp, lin_fst]; ring
  · simp only [app_fst, app_snd, comp, lin_snd]; ring

/-- The linear part of a composite block is the composite of the linear parts. -/
theorem lin_comp (m n : Block) (p : ℝ × ℝ) : (m.comp n).lin p = m.lin (n.lin p) := by
  ext
  · simp only [lin_fst, lin_snd, comp]; ring
  · simp only [lin_fst, lin_snd, comp]; ring

/-- The determinant is multiplicative. -/
theorem det_comp (m n : Block) : (m.comp n).det = m.det * n.det := by
  simp only [det, comp, lin_fst, lin_snd]; ring

/-- Composition of blocks is associative. -/
theorem comp_assoc (m n k : Block) : (m.comp n).comp k = m.comp (n.comp k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact app_comp m n k.1
  · exact lin_comp m n k.2.1
  · exact lin_comp m n k.2.2

/-- The identity block is a left unit for composition. -/
@[simp] theorem one_comp (m : Block) : one.comp m = m := by
  simp [comp]

/-- The identity block is a right unit for composition. -/
@[simp] theorem comp_one (m : Block) : m.comp one = m := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp [comp, one, app, lin]

/-- The inverse block undoes a block with nonzero determinant. -/
theorem app_inv_app {m : Block} (h : m.det ≠ 0) (p : ℝ × ℝ) : m.inv.app (m.app p) = p := by
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  obtain ⟨p1, p2⟩ := p
  have h' : u1 * v2 - u2 * v1 ≠ 0 := h
  obtain ⟨d, hd⟩ : ∃ d, d = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  rw [← hd] at h'
  ext
  · simp only [app_fst, app_snd, inv, det, ← hd]; field_simp; rw [hd]; ring
  · simp only [app_fst, app_snd, inv, det, ← hd]; field_simp; rw [hd]; ring

/-- A block with nonzero determinant undoes its inverse block. -/
theorem app_app_inv {m : Block} (h : m.det ≠ 0) (p : ℝ × ℝ) : m.app (m.inv.app p) = p := by
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  obtain ⟨p1, p2⟩ := p
  have h' : u1 * v2 - u2 * v1 ≠ 0 := h
  obtain ⟨d, hd⟩ : ∃ d, d = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  rw [← hd] at h'
  ext
  · simp only [app_fst, app_snd, inv, det, ← hd]; field_simp; rw [hd]; ring
  · simp only [app_fst, app_snd, inv, det, ← hd]; field_simp; rw [hd]; ring

/-- The linear part of the inverse block undoes the linear part. -/
theorem lin_inv_lin {m : Block} (h : m.det ≠ 0) (p : ℝ × ℝ) : m.inv.lin (m.lin p) = p := by
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  obtain ⟨p1, p2⟩ := p
  have h' : u1 * v2 - u2 * v1 ≠ 0 := h
  obtain ⟨d, hd⟩ : ∃ d, d = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  rw [← hd] at h'
  ext
  · simp only [lin_fst, lin_snd, inv, det, ← hd]; field_simp; rw [hd]; ring
  · simp only [lin_fst, lin_snd, inv, det, ← hd]; field_simp; rw [hd]; ring

/-- The linear part undoes the linear part of the inverse block. -/
theorem lin_lin_inv {m : Block} (h : m.det ≠ 0) (p : ℝ × ℝ) : m.lin (m.inv.lin p) = p := by
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  obtain ⟨p1, p2⟩ := p
  have h' : u1 * v2 - u2 * v1 ≠ 0 := h
  obtain ⟨d, hd⟩ : ∃ d, d = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  rw [← hd] at h'
  ext
  · simp only [lin_fst, lin_snd, inv, det, ← hd]; field_simp; rw [hd]; ring
  · simp only [lin_fst, lin_snd, inv, det, ← hd]; field_simp; rw [hd]; ring

/-- The determinant of the inverse block. -/
theorem det_inv {m : Block} (h : m.det ≠ 0) : m.inv.det = m.det⁻¹ := by
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  have h' : u1 * v2 - u2 * v1 ≠ 0 := h
  obtain ⟨d, hd⟩ : ∃ d, d = u1 * v2 - u2 * v1 := ⟨_, rfl⟩
  rw [← hd] at h'
  simp only [inv, det, ← hd]; field_simp; rw [hd]; ring

/-- A block with nonzero determinant is injective on the plane. -/
theorem app_injective {m : Block} (h : m.det ≠ 0) : Function.Injective m.app := by
  intro p q hpq
  rw [← app_inv_app h p, ← app_inv_app h q, hpq]

/-- The action of a rectangular block. -/
theorem app_rect (a w b h : ℝ) (p : ℝ × ℝ) : (rect a w b h).app p = (a + w * p.1, b + h * p.2) := by
  ext
  · simp only [app_fst, rect]; ring
  · simp only [app_snd, rect]; ring

/-- The linear part of a rectangular block. -/
theorem lin_rect (a w b h : ℝ) (p : ℝ × ℝ) : (rect a w b h).lin p = (w * p.1, h * p.2) := by
  ext
  · simp only [lin_fst, rect]; ring
  · simp only [lin_snd, rect]; ring

/-- The determinant of a rectangular block. -/
@[simp] theorem det_rect (a w b h : ℝ) : (rect a w b h).det = w * h := by
  simp [det, rect]

/-- The composite of two rectangular blocks is a rectangular block. -/
theorem comp_rect (a w b h a' w' b' h' : ℝ) :
    (rect a w b h).comp (rect a' w' b' h') = rect (a + w * a') (w * w') (b + h * b') (h * h') := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (rect a w b h).app (a', b') = _
    rw [app_rect]; rfl
  · show (rect a w b h).lin (w', 0) = _
    rw [lin_rect]; simp [rect]
  · show (rect a w b h).lin (0, h') = _
    rw [lin_rect]; simp [rect]

/-- The identity block is the full rectangular block. -/
theorem one_eq_rect : one = rect 0 1 0 1 := rfl

/-- Composition is additive in the outer block: it commutes with affine combinations of the
outer block. -/
theorem comp_combo_left (s : ℝ) (m m' n : Block) :
    ((1 - s) • m + s • m').comp n = (1 - s) • m.comp n + s • m'.comp n := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;>
    simp [comp, app, lin] <;> ring

/-- Composition commutes with affine combinations of the inner block. -/
theorem comp_combo_right (s : ℝ) (m n n' : Block) :
    m.comp ((1 - s) • n + s • n') = (1 - s) • m.comp n + s • m.comp n' := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;>
    simp [comp, app, lin] <;> ring

/-- A family of blocks is a block configuration when every block preserves orientation and
maps the open unit square into itself, and distinct blocks have disjoint images of the open
unit square. -/
def IsConfig {ι : Type*} (c : ι → Block) : Prop :=
  (∀ i, 0 < (c i).det) ∧ (∀ i, ∀ p ∈ openSquare, (c i).app p ∈ openSquare) ∧
    ∀ i j, i ≠ j → ∀ p ∈ openSquare, ∀ q ∈ openSquare, (c i).app p ≠ (c j).app q

/-- Restricting a block configuration along an injective map of index types gives a block
configuration. -/
theorem IsConfig.comp_injective {ι κ : Type*} {c : ι → Block} (hc : IsConfig c) {f : κ → ι}
    (hf : Function.Injective f) : IsConfig (c ∘ f) :=
  ⟨fun i => hc.1 (f i), fun i => hc.2.1 (f i),
    fun i j hij => hc.2.2 (f i) (f j) (fun h => hij (hf h))⟩

/-- Substituting block configurations into the blocks of a block configuration gives a block
configuration, indexed by the pairs (outer block, inner block). -/
theorem IsConfig.sigma {ι : Type*} {κ : ι → Type*} {c : ι → Block} (hc : IsConfig c)
    {d : ∀ i, κ i → Block} (hd : ∀ i, IsConfig (d i)) :
    IsConfig (fun x : Sigma κ => (c x.1).comp (d x.1 x.2)) := by
  refine ⟨fun x => ?_, fun x p hp => ?_, fun x y hxy p hp q hq => ?_⟩
  · rw [det_comp]; exact mul_pos (hc.1 _) ((hd _).1 _)
  · rw [app_comp]; exact hc.2.1 _ _ ((hd _).2.1 _ _ hp)
  · rw [app_comp, app_comp]
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h => hxy (by rw [h])
      intro h
      exact (hd i).2.2 a b hab p hp q hq (app_injective (ne_of_gt (hc.1 i)) h)
    · exact hc.2.2 i j hij _ ((hd i).2.1 _ _ hp) _ ((hd j).2.1 _ _ hq)

/-- The one-block family consisting of the identity block is a block configuration. -/
theorem isConfig_one {ι : Type*} [Subsingleton ι] : IsConfig (fun _ : ι => one) :=
  ⟨fun _ => by simp, fun _ p hp => by simpa using hp,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end Block

end RibbonGraphB
