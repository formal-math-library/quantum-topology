/-
The blocks of an orbit of flags.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitFan

/-!
# The blocks of an orbit of flags

The flags at a corner bring a block: the own point of the first, the corner, the own point and
the joint of the second.  Blocks that each end where the next starts have the sides of their
paths, and their items are the corners of the chart with the middles over inner joints.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FanData.block`, `lastPoint`, `items`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.sidesFrom_flatMap`, `mem_sidesFrom_closed`.
* `LowDimensionalTopology.Tower.Bundle.IsPolygonChart.swap`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V Φ : Type*}

/-- The named middles may be read backwards. -/
theorem IsPolygonChart.swap [Fintype V] {K : Set (Finset V)} {l : List V}
    {M : Set (V × V × V)} (h : IsPolygonChart K l M) :
    IsPolygonChart K l (M ∪ {m | (m.2.2, m.2.1, m.1) ∈ M}) := fun p hp =>
  let ⟨q, h1, h2, h3⟩ := h p hp
  ⟨q, h1, fun m hm => hm.elim (h2 m) fun h' => (h2 _ h').trans (add_comm _ _), h3⟩

theorem getLastD_concat (t : List V) (z d : V) : (t ++ [z]).getLastD d = z := by
  simp

/-- The sides of joined blocks, each ending where the next starts. -/
theorem sidesFrom_flatMap {ι : Type*} (p : ι → V) (blk : ι → List V) : ∀ (L : List ι) (f₀ : ι),
    (∀ f ∈ f₀ :: L, ∃ t, blk f = t ++ [(blk f).getLastD (p f)] ∧ blk f ≠ []) →
    (∀ (i : ℕ) (h : i + 1 < (f₀ :: L).length),
      (blk (f₀ :: L)[i]).getLastD (p (f₀ :: L)[i]) = p (f₀ :: L)[i + 1]) →
    sidesFrom (p f₀ :: (f₀ :: L).flatMap blk) =
      (f₀ :: L).flatMap fun f => sidesFrom (p f :: blk f)
  | [], f₀, _, _ => by simp
  | f₁ :: L, f₀, hblk, hnext => by
    have ih := sidesFrom_flatMap p blk L f₁ (fun f hf => hblk f (List.mem_cons_of_mem _ hf))
      fun i h => hnext (i + 1) (by simpa using h)
    obtain ⟨t, ht, -⟩ := hblk f₀ List.mem_cons_self
    have h01 : (blk f₀).getLastD (p f₀) = p f₁ := hnext 0 (by simp)
    rw [h01] at ht
    rw [List.flatMap_cons, List.flatMap_cons (x := f₀), ← ih, ht, List.append_assoc,
      List.singleton_append, ← List.cons_append, sidesFrom_append_cons, List.cons_append]

/-- The sides of the closed list are those of the list after its last member. -/
theorem mem_sidesFrom_closed {l : List V} {z : V} {e : V × V} (hz : ∃ t, l = t ++ [z]) :
    e ∈ sidesFrom (l ++ l.take 1) ↔ e ∈ sidesFrom (z :: l) := by
  obtain ⟨t, rfl⟩ := hz
  rcases t with _ | ⟨x, t⟩
  · simp [sidesFrom]
  · rw [show (x :: t ++ [z]) ++ (x :: t ++ [z]).take 1 = (x :: t) ++ z :: [x] by simp,
      sidesFrom_append_cons, show z :: (x :: t ++ [z]) = z :: x :: (t ++ [z]) from rfl,
      sidesFrom_cons, List.cons_append]
    simp [sidesFrom, or_comm]

namespace FanData

variable (D : FanData V Φ)

/-- The path over the flags of a corner, from after its first joint to its second. -/
def block (f : Φ) : List V :=
  (D.q f).toList ++ D.c f :: ((D.q (D.a f)).toList ++ [D.j (D.a f)])

open Classical in
/-- The last corner of a flag towards its joint. -/
def lastPoint (g : Φ) : V :=
  if D.inner g then (D.q g).getD D.apex else D.j g

open Classical in
/-- The corners over the flags of a corner, with their middles. -/
def items (f : Φ) : List (V × Option V) :=
  (D.q f).toList.map (·, none) ++ (D.c f, none) ::
    if D.inner (D.a f) then (D.q (D.a f)).toList.map (·, some (D.j (D.a f)))
    else (D.q (D.a f)).toList.map (·, none) ++ [(D.j (D.a f), none)]

variable {D} {O : Set Φ}

theorem fullList_items (h : D.IsValidOn O) {f : Φ} (hf : D.a f ∈ O) :
    fullList (D.items f) = D.block f := by
  unfold items block
  by_cases hi : D.inner (D.a f)
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h.inner_q _ hf hi).2
    rcases D.q f with _ | w <;> simp [fullList, hi, hu]
  · rcases D.q f with _ | w <;> rcases D.q (D.a f) with _ | u <;> simp [fullList, hi]

theorem getLastD_items (h : D.IsValidOn O) {f : Φ} (hf : D.a f ∈ O) (z : V) :
    ((D.items f).map Prod.fst).getLastD z = D.lastPoint (D.a f) := by
  unfold items lastPoint
  by_cases hi : D.inner (D.a f)
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h.inner_q _ hf hi).2
    rcases D.q f with _ | w <;> simp [hi, hu]
  · rcases D.q f with _ | w <;> rcases D.q (D.a f) with _ | u <;> simp [hi]

/-- The members of a block. -/
theorem mem_block (D : FanData V Φ) (f : Φ) (u : V) : u ∈ D.block f ↔
    D.q f = some u ∨ u = D.c f ∨ D.q (D.a f) = some u ∨ u = D.j (D.a f) := by
  simp [block]

/-- The items at a corner. -/
theorem mem_items (D : FanData V Φ) (f : Φ) (p : V × Option V) : p ∈ D.items f ↔
    D.q f = some p.1 ∧ p.2 = none ∨ p = (D.c f, none) ∨
      (D.inner (D.a f) ∧ D.q (D.a f) = some p.1 ∧ p.2 = some (D.j (D.a f))) ∨
      (¬D.inner (D.a f) ∧
        ((D.q (D.a f) = some p.1 ∧ p.2 = none) ∨ p = (D.j (D.a f), none))) := by
  obtain ⟨x, y⟩ := p
  by_cases hi : D.inner (D.a f) <;>
    rcases hq : D.q f with _ | u <;> rcases hq' : D.q (D.a f) with _ | w <;>
      simp [items, hi, hq, hq', eq_comm, and_comm]

/-- The path of the flags at a corner. -/
theorem mem_sidesFrom_block (D : FanData V Φ) (f : Φ) (e : V × V) : e ∈ sidesFrom (D.j f :: D.block
  f) ↔
    ((D.q f = none ∧ e = (D.j f, D.c f)) ∨
      ∃ u, D.q f = some u ∧ (e = (D.j f, u) ∨ e = (u, D.c f))) ∨
    ((D.q (D.a f) = none ∧ e = (D.c f, D.j (D.a f))) ∨
      ∃ w, D.q (D.a f) = some w ∧ (e = (D.c f, w) ∨ e = (w, D.j (D.a f)))) := by
  rcases e₁ : D.q f with _ | u <;> rcases e₂ : D.q (D.a f) with _ | w <;>
    simp [block, e₁, e₂, sidesFrom, or_assoc]

end FanData

end LowDimensionalTopology.Tower.Bundle
