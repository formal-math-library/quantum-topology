import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.LocalTriangle
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSmoothing

/-!
# The corners of a triangle in an oriented diagram

When a frame reads off the orientations at the corners of a triangle and a pair reads off a
state there, they also tell which corners have the disoriented resolution, where the arcs go and
which slots are the sides of the marks.

## Main definitions

* `ClarkMorrisonWalker.IsFramedEnd`: a triangle in a diagram with a state, read by a frame.
-/

namespace Canon.ClarkMorrisonWalker

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle

/-- The slot of a diagram at a slot of a triangle. -/
def cornerSlot {n : ℕ} (ε : Bool) (v : Fin 3 ↪ Fin n) (base : Fin 3 → Fin 4) (x : Slot) :
    Fin n × Fin 4 :=
  (v x.1, base x.1 + orientSlot ε x.2)

theorem cornerSlot_injective {n : ℕ} {ε : Bool} {v : Fin 3 ↪ Fin n} {base : Fin 3 → Fin 4} :
    Function.Injective (cornerSlot ε v base) := by
  rintro ⟨k, r⟩ ⟨k', r'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain rfl := v.injective h₁
  exact Prod.ext rfl
    (Function.Involutive.injective (orientSlot_orientSlot ε) (add_left_cancel h₂))

theorem exists_cornerSlot_eq {n : ℕ} (ε : Bool) (v : Fin 3 ↪ Fin n) (base : Fin 3 → Fin 4)
    {z : Fin n × Fin 4} {k : Fin 3} (hk : v k = z.1) : ∃ x, cornerSlot ε v base x = z :=
  ⟨(k, orientSlot ε (z.2 - base k)), Prod.ext hk (by simp [cornerSlot, orientSlot_orientSlot])⟩

variable (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) (F : Frame) (π : Pair) (h : Bool)
  (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)

/-- The frame gives the orientations at the corners and the pair the state. -/
structure IsFramedEnd : Prop where
  /-- The orientations are those of the frame. -/
  isOutgoing_eq : ∀ x, D.isOutgoing (cornerSlot F.clockwise v base x) = F.outgoingAt π (h, x)
  /-- The sides are edges. -/
  edge_eq : ∀ x, ¬IsOut x → D.edge (cornerSlot F.clockwise v base x) =
    cornerSlot F.clockwise v base (side x)
  /-- The state is that of the pair. -/
  state_eq : ∀ k, π.state h k = true ↔ (v k ∈ B ↔ (base k : ℕ) % 2 = 0)

variable {D B F π h v base}

/-- The slot through the crossing from a slot of a triangle. -/
theorem opposite_cornerSlot (ε : Bool) (x : Slot) :
    D.opposite (cornerSlot ε v base x) = cornerSlot ε v base (x.1, x.2 + 2) :=
  Prod.ext rfl ((by decide : ∀ (ε : Bool) (b r : Fin 4),
    b + orientSlot ε r + 2 = b + orientSlot ε (r + 2)) ε _ _)

/-- The frame whose strands are those of a triangle reads their orientations. -/
theorem isOutgoing_cornerSlot
    (hforward : ∀ k, F.forward k = D.isOutgoing (cornerSlot F.clockwise v base (k, 1)))
    (hedge : ∀ x, ¬IsOut x → D.edge (cornerSlot F.clockwise v base x) =
      cornerSlot F.clockwise v base (side x)) (x : Slot) :
    D.isOutgoing (cornerSlot F.clockwise v base x) = F.outgoing x := by
  have h₀ : ∀ k, D.isOutgoing (cornerSlot F.clockwise v base (k, 0)) = !F.forward (k - 1) := by
    intro k
    rw [hforward, ← D.edge_edge (cornerSlot F.clockwise v base (k - 1, 1)),
      hedge _ (by simp [IsOut]), LinkDiagram.isOutgoing_edge, side]
    simp
  have hopp : ∀ k r, D.isOutgoing (cornerSlot F.clockwise v base (k, r + 2)) =
      !D.isOutgoing (cornerSlot F.clockwise v base (k, r)) := fun k r => by
    rw [← LinkDiagram.isOutgoing_opposite, opposite_cornerSlot]
  obtain ⟨k, r⟩ := x
  fin_cases r
  · simp [Frame.outgoing, h₀]
  · simp [Frame.outgoing, hforward]
  · exact (hopp k 0).trans (by simp [Frame.outgoing, h₀])
  · exact (hopp k 1).trans (by simp [Frame.outgoing, hforward])

namespace IsFramedEnd

variable (hE : IsFramedEnd D B F π h v base)
include hE

/-- Which corners have the disoriented resolution. -/
theorem isDisorientedAt_iff (k : Fin 3) :
    IsDisorientedAt D B (v k) ↔ F.IsDisoriented π h k := by
  have key : ∀ (ε p a c s : Bool) (q : Fin 4) (m sl : Bool),
      let out : Fin 4 → Bool := fun r => ![false, p, true, !p] (q + orientSlot ε r)
      out 0 = xor sl (!a) → out 1 = xor sl c → (s = true ↔ (m = true ↔ (q : ℕ) % 2 = 0)) →
        (m = p ↔ s = (a == c)) := by
    decide
  have h₀ := hE.isOutgoing_eq (k, 0)
  have h₁ := hE.isOutgoing_eq (k, 1)
  have hs : π.state h k = true ↔ (decide (v k ∈ B) = true ↔ (base k : ℕ) % 2 = 0) := by
    simpa using hE.state_eq k
  exact key _ _ _ _ _ _ _ (h && π.slid) h₀ h₁ hs

/-- Where the arcs at the corners lead. -/
theorem smoothPartner_eq (x : Slot) : D.smoothPartner B (cornerSlot F.clockwise v base x) =
    cornerSlot F.clockwise v base (partner (π.state h) x) := by
  have key : ∀ (ε s m : Bool) (q r : Fin 4), (s = true ↔ (m = true ↔ (q : ℕ) % 2 = 0)) →
      (if m = true then ![3, 2, 1, 0] (q + orientSlot ε r) else
        ![1, 0, 3, 2] (q + orientSlot ε r) : Fin 4) =
        q + orientSlot ε (if s = true then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r) := by
    decide
  obtain ⟨k, r⟩ := x
  have hs : π.state h k = true ↔ (decide (v k ∈ B) = true ↔ (base k : ℕ) % 2 = 0) := by
    simpa using hE.state_eq k
  refine Prod.ext rfl ?_
  have := key F.clockwise _ _ (base k) r hs
  simp only [UnorientedDiagram.smoothPartner, cornerSlot, partner]
  by_cases hm : v k ∈ B <;> simp_all

/-- The sides of the marks at the corners. -/
theorem markSlot_eq {k : Fin 3} (hk : IsDisorientedAt D B (v k)) (t b : Bool) :
    markSlot D B (⟨v k, hk⟩, t) b =
      cornerSlot F.clockwise v base (F.markSide π (h, k, t) b).2 := by
  have key : ∀ (F : Frame) (sl h : Bool) (k : Fin 3) (p : Bool) (q : Fin 4),
      let π : Pair := ⟨sl, fun _ => false, fun _ => false⟩
      (∀ r, (![false, p, true, !p] (q + orientSlot F.clockwise r) : Bool) =
        F.outgoingAt π (h, k, r)) → ∀ t b,
        (if p = true then cond t (cond b 0 3) (cond b 1 2)
          else cond t (cond b 1 0) (cond b 2 3) : Fin 4) =
          q + orientSlot F.clockwise (F.markSide π (h, k, t) b).2.2 := by
    decide +kernel
  exact Prod.ext rfl
    (key F π.slid h k (D.isPositive (v k)) (base k) (fun r => hE.isOutgoing_eq (k, r)) t b)

end IsFramedEnd

/-- The frame of a triangle: the directions of the strands of its sides. -/
def triangleFrame (D : LinkDiagram) (ε : Bool) (v : Fin 3 ↪ Fin D.numCrossings)
    (base : Fin 3 → Fin 4) : Frame :=
  ⟨ε, fun k => D.isOutgoing (cornerSlot ε v base (k, 1))⟩

variable {ε : Bool}

/-- A triangle is read by its frame, in a pair as the first one or as an unslid second one. -/
theorem isFramedEnd_triangleFrame (hslid : (h && π.slid) = false)
    (hedge : ∀ x, ¬IsOut x → D.edge (cornerSlot ε v base x) = cornerSlot ε v base (side x))
    (hstate : ∀ k, π.state h k = true ↔ (v k ∈ B ↔ (base k : ℕ) % 2 = 0)) :
    IsFramedEnd D B (triangleFrame D ε v base) π h v base where
  isOutgoing_eq x := by
    rw [isOutgoing_cornerSlot (fun _ => rfl) hedge, Frame.outgoingAt, hslid]
    simp
  edge_eq := hedge
  state_eq := hstate

/-- The slid triangle is read by the frame of the first one, the directions reversed. -/
theorem isFramedEnd_slid {D' : LinkDiagram} {B' : Finset (Fin D'.numCrossings)}
    {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} (hslid : π.slid = true)
    (hbase : ∀ k, base' k = base k + 2)
    (hpos : ∀ k, D'.isPositive (v' k) = D.isPositive (v k))
    (hedge : ∀ x, ¬IsOut x → D.edge (cornerSlot ε v base x) = cornerSlot ε v base (side x))
    (hedge' : ∀ x, ¬IsOut x → D'.edge (cornerSlot ε v' base' x) = cornerSlot ε v' base' (side x))
    (hstate : ∀ k, π.upper k = true ↔ (v' k ∈ B' ↔ (base' k : ℕ) % 2 = 0)) :
    IsFramedEnd D' B' (triangleFrame D ε v base) π true v' base' where
  isOutgoing_eq x := by
    have key : ∀ (p ε : Bool) (b r : Fin 4),
        (![false, p, true, !p] (b + 2 + orientSlot ε r) : Bool) =
          !(![false, p, true, !p] (b + orientSlot ε r)) := by decide
    rw [Frame.outgoingAt, hslid, ← isOutgoing_cornerSlot (F := triangleFrame D ε v base)
      (fun _ => rfl) hedge]
    simp only [LinkDiagram.isOutgoing, cornerSlot, triangleFrame, Bool.and_self, Bool.true_bne,
      hpos, hbase]
    rw [key]
  edge_eq := hedge'
  state_eq := hstate

end Canon.ClarkMorrisonWalker
