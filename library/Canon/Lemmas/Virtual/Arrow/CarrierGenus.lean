/-
Euler's formula for the carrier of a virtual link diagram of genus zero.
-/
import Canon.Virtual.LinkDiagram
import Canon.Lemmas.Virtual.Arrow.CarrierBound
import Canon.Lemmas.CombinatorialMap.Orbits
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Diagram.Checkerboard

/-!
# The carrier of genus zero

The carrier of a virtual link diagram is the map of `Virtual.LinkDiagram.turn` and the arcs.  A
classical crossing is one vertex of this map and a virtual one two.  So twice the genus of the
carrier is the number of classical crossings plus twice the number of pieces minus the number of
boundary circles, and genus zero, also when read with halving rounded down, gives Euler's formula.

## Main results

* `Virtual.Arrow.numOrbits_turn`: the vertices of the carrier.
* `Virtual.Arrow.numOrbits_le_card_image`: sets that contain their point and stay in its orbit
  are at least as many as the orbits.
* `Virtual.Arrow.euler_turn_of_genus_le_zero`: Euler's formula from genus zero.
-/

open Diagram CombinatorialMapB

namespace Virtual.Arrow

variable (X : Virtual.LinkDiagram)

/-- The turn keeps the crossing. -/
theorem turn_fst (d : X.code.Dart) : (X.turn d).1 = d.1 := by
  show (if X.isVirtual d.1 then X.code.opp d else X.code.rot d).1 = d.1
  split <;> rfl

/-- The vertices of the carrier: one for each classical crossing and two for each virtual one. -/
theorem numOrbits_turn :
    numOrbits ({X.turn} : Set (Equiv.Perm X.code.Dart)) =
      (Finset.univ.filter fun c => X.isVirtual c = false).card +
        2 * (Finset.univ.filter fun c => X.isVirtual c = true).card := by
  classical
  rw [numOrbits_singleton]
  -- the vertex of a dart: its crossing and, at a virtual crossing, the parity of its place
  let key : X.code.Dart → X.code.Crossing × Bool := fun d =>
    (d.1, X.isVirtual d.1 && decide (d.2 = 1 ∨ d.2 = 3))
  have hkey : ∀ d, key (X.turn d) = key d := by
    rintro ⟨c, i⟩
    have h2 : ∀ j : ZMod 4, decide (j + 2 = 1 ∨ j + 2 = 3) = decide (j = 1 ∨ j = 3) := by decide
    cases hc : X.isVirtual c
    · simp [key, turn_fst, hc]
    · have e : X.turn (c, i) = (c, i + 2) := by
        show (if X.isVirtual c then X.code.opp (c, i) else X.code.rot (c, i)) = _
        rw [hc]; rfl
      simp only [key, e, hc, h2 i]
  -- two darts of one vertex lie in one cycle of the turn
  have hclass : ∀ d d', key d = key d' → X.turn.SameCycle d d' := by
    rintro ⟨c, i⟩ ⟨c', j⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    cases hc : X.isVirtual c
    · have step : ∀ m : ZMod 4, X.turn.SameCycle (c, m) (c, m + 1) := fun m => by
        refine ⟨1, ?_⟩
        rw [zpow_one]
        show (if X.isVirtual c then X.code.opp (c, m) else X.code.rot (c, m)) = _
        rw [hc]; rfl
      have all : ∀ k : ℕ, ∀ m : ZMod 4, X.turn.SameCycle (c, m) (c, m + k) := by
        intro k
        induction k with
        | zero => intro m; rw [Nat.cast_zero, add_zero]
        | succ k ih =>
          intro m
          exact (ih m).trans (by rw [Nat.cast_succ, ← add_assoc]; exact step _)
      have := all (j - i).val i
      rwa [ZMod.natCast_val, ZMod.cast_id, add_sub_cancel] at this
    · simp only [hc, Bool.true_and] at h
      have key' : ∀ a b : ZMod 4, decide (a = 1 ∨ a = 3) = decide (b = 1 ∨ b = 3) →
          b = a ∨ b = a + 2 := by decide
      rcases key' i j h with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        show (if X.isVirtual c then X.code.opp (c, i) else X.code.rot (c, i)) = _
        rw [hc]; rfl
  have hinv : ∀ a b, X.turn.SameCycle a b → key a = key b := fun a b h =>
    eq_of_sameCycle (θ := X.turn) (o := key) hkey h
  let img : Finset (X.code.Crossing × Bool) :=
    (Finset.univ.filter fun c => X.isVirtual c = false) ×ˢ {false} ∪
      (Finset.univ.filter fun c => X.isVirtual c = true) ×ˢ Finset.univ
  have himg : Finset.univ.image key = img := by
    ext ⟨c, b⟩
    simp only [img, key, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨d, rfl, rfl⟩
      cases hd : X.isVirtual d.1 <;> simp
    · rintro (⟨hc, rfl⟩ | hc)
      · exact ⟨(c, 0), rfl, by simp [hc]⟩
      · cases b
        · exact ⟨(c, 0), rfl, by simp [hc]; decide⟩
        · exact ⟨(c, 1), rfl, by simp [hc]⟩
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid X.turn)) =
      (Finset.univ.image key).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective (fun q => Quotient.liftOn q
      (fun d => (⟨key d, Finset.mem_image_of_mem key (Finset.mem_univ d)⟩ :
        {x // x ∈ Finset.univ.image key})) fun a b h => Subtype.ext (hinv a b h)) ⟨?_, ?_⟩)
    · intro q q'
      induction q using Quotient.inductionOn with
      | h a =>
        induction q' using Quotient.inductionOn with
        | h b => exact fun h => Quotient.sound (hclass a b (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨⟦d⟧, rfl⟩
  rw [hcard, himg, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
  · ring
  · rw [Finset.disjoint_left]
    rintro ⟨c, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h1 h2
    rw [h1.1] at h2
    exact Bool.false_ne_true h2

/-- Sets attached to the points that contain their point and lie within its orbit are at least as
many as the orbits. -/
theorem numOrbits_le_card_image {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set (Equiv.Perm α)) (R : α → Finset α) (hself : ∀ d, d ∈ R d)
    (horbit : ∀ d, ∀ x ∈ R d, x ∈ MulAction.orbit (Subgroup.closure S) d) :
    numOrbits S ≤ (Finset.univ.image R).card := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.closure S) α) := Fintype.ofFinite _
  unfold numOrbits
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun q => R q.out)
    (fun q _ => Finset.mem_image_of_mem R (Finset.mem_univ _)) fun q _ q' _ h => ?_
  have h1 : q.out ∈ R q'.out := by
    have h2 := hself q.out
    simp only at h
    rwa [h] at h2
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact Quotient.sound (MulAction.orbitRel_apply.2 (horbit q'.out _ h1))

/-- A set grown from one point by steps along permutations of `S` stays in the orbit of the
point. -/
theorem mem_orbit_of_growing {α : Type*} [DecidableEq α] (σ τ : Equiv.Perm α)
    (R : ℕ → Finset α) (d : α) (h0 : R 0 = {d})
    (hsucc : ∀ k, R (k + 1) = R k ∪ (R k).image τ ∪ (R k).image σ) :
    ∀ k, ∀ x ∈ R k,
      x ∈ MulAction.orbit (Subgroup.closure ({σ, τ} : Set (Equiv.Perm α))) d := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [h0, Finset.mem_singleton] at hx
    rw [hx]
    exact MulAction.mem_orbit_self d
  | succ k ih =>
    intro x hx
    rw [hsucc, Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact ih x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g, rfl⟩ := ih y hy
      exact ⟨(⟨τ, Subgroup.subset_closure (Or.inr rfl)⟩ : Subgroup.closure ({σ, τ} : Set _)) * g,
        rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g, rfl⟩ := ih y hy
      exact ⟨(⟨σ, Subgroup.subset_closure (Or.inl rfl)⟩ : Subgroup.closure ({σ, τ} : Set _)) * g,
        rfl⟩

/-- **Genus zero gives Euler's formula.**  If the carrier has at most `P` pieces and the count
`V + 2 P - F` of its classical crossings, pieces and boundary circles halves to zero, it satisfies
Euler's formula. -/
theorem euler_turn_of_genus_le_zero (P : ℕ)
    (hP : numOrbits ({X.turn, X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) ≤ P)
    (h : ((Finset.univ.filter fun c => X.isVirtual c = false).card + 2 * P -
      numCycles X.nextCorner) / 2 = 0) :
    numOrbits ({X.turn} : Set (Equiv.Perm X.code.Dart)) +
        numOrbits ({X.turn * X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) =
      numOrbits ({X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) +
        2 * numOrbits ({X.turn, X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) := by
  classical
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus X.turn X.code.edgePerm
  rw [← numOrbits_singleton, ← numOrbits_singleton, ← numOrbits_singleton, ← numOrbits_pair,
    Nat.card_eq_fintype_card] at hg
  have hcard : Fintype.card X.code.Dart = X.code.numCrossings * 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hsplit : (Finset.univ.filter fun c => X.isVirtual c = false).card +
      (Finset.univ.filter fun c => X.isVirtual c = true).card = X.code.numCrossings := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X.code.Crossing))
      (fun c => X.isVirtual c = false)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    simpa using h1
  have hV := numOrbits_turn X
  have hE : numOrbits ({X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) =
      2 * X.code.numCrossings := X.code.numOrbits_edgePerm
  have hF : numCycles X.nextCorner =
      numOrbits ({X.turn * X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) :=
    numCycles_eq_numOrbits _
  omega

/-- **No arrow number on a diagram of genus zero.**  If the carrier satisfies Euler's formula,
every state that is straight at the virtual crossings has all its loop sums equal to zero. -/
theorem loopSums_sum_eq_zero_of_euler_turn (o : X.code.Orientation)
    (euler : numOrbits ({X.turn} : Set (Equiv.Perm X.code.Dart)) +
        numOrbits ({X.turn * X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) =
      numOrbits ({X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) +
        2 * numOrbits ({X.turn, X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)))
    (δ : Equiv.Perm X.code.Dart) (w : X.code.Dart → ℤ)
    (h : StateSplice o (Finset.univ.filter fun c => X.isVirtual c = true) δ w) :
    (loopSums X.code.edgePerm δ w).sum = 0 := by
  refine loopSums_sum_eq_zero_of_euler o _ X.turn (fun d hd => ?_) (fun d hd => ?_) euler δ w h
  · show (if X.isVirtual d.1 then X.code.opp d else X.code.rot d) = _
    rw [if_pos (Finset.mem_filter.1 hd).2]
  · show (if X.isVirtual d.1 then X.code.opp d else X.code.rot d) = _
    rw [if_neg fun h' => hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)]

end Virtual.Arrow
