import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Combinatorics.MatchingColouring

/-!
# States of a grid of parallels

When each component of a diagram `D` is replaced by `m` parallel copies, every crossing becomes an
`m × m` grid. `IsGridCable` records this shape of a code. In the all-`A` and all-`B` states of such
a code each circle of `D` becomes `m` parallel circles, and adequacy is inherited.
-/

open Finset


namespace Canon

namespace UnorientedDiagram

/-- The slot at which the parallel in position `p`, counted anticlockwise round the crossing,
leaves the `m × m` grid of a crossing through the side of the slot `x`. -/
def gridPort {n m : ℕ} [NeZero m] (x : Fin n × Fin 4) (p : Fin m) :
    (Fin n × Fin m × Fin m) × Fin 4 :=
  ((x.1, ![(p, 0), (Fin.rev 0, p), (p.rev, Fin.rev 0), (0, p.rev)] x.2), x.2)

/-- `E` has the shape of `m` blackboard parallels of `D`: a grid for each crossing, with the
parallels crossing it straight and following the edges of `D` outside. -/
def IsGridCable (D E : UnorientedDiagram) (m : ℕ) [NeZero m] : Prop :=
  E.numFreeCircles = m * D.numFreeCircles ∧
  ∃ φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m,
    (∀ (x : Fin D.numCrossings × Fin 4) (p : Fin m) (y : Fin E.numCrossings × Fin 4), Prod.map φ id y = gridPort x p →
      Prod.map φ id (E.edge y) = gridPort (D.edge x) p.rev) ∧
    (∀ (c : Fin D.numCrossings) (a b a' : Fin m), (a : ℕ) + 1 = a' →
      ∀ y : Fin E.numCrossings × Fin 4, Prod.map φ id y = ((c, a, b), 1) →
      Prod.map φ id (E.edge y) = ((c, a', b), 3)) ∧
    ∀ (c : Fin D.numCrossings) (a b b' : Fin m), (b : ℕ) + 1 = b' →
      ∀ y : Fin E.numCrossings × Fin 4, Prod.map φ id y = ((c, a, b), 2) →
      Prod.map φ id (E.edge y) = ((c, a, b'), 0)

/-- The diagram with every crossing reflected: slots `1` and `3` change places. -/
def reflect (D : UnorientedDiagram) : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 1 3)).trans
    (D.edge.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 1 3)))
  edge_edge x := by
    simp [Prod.map, D.edge_edge]
  edge_ne x h := D.edge_ne (Prod.map id (Equiv.swap 1 3) x) (by
    have := congrArg (Prod.map id (Equiv.swap (1 : Fin 4) 3)) h
    simpa [Prod.map] using this)

end UnorientedDiagram

section Transfer

/-- Maps in both directions that respect two equivalences and are inverse up to them give a
bijection of the classes. -/
theorem card_quotient_eq_of_inverse {α β : Type*} {R : Setoid α} {S : Setoid β} (F : α → β)
    (G : β → α) (hF : R ≤ S.comap F) (hG : S ≤ R.comap G) (hGF : ∀ x, R (G (F x)) x)
    (hFG : ∀ y, S (F (G y)) y) : Nat.card (Quotient R) = Nat.card (Quotient S) :=
  Nat.card_congr
    { toFun := Quotient.map' F fun _ _ h => hF h
      invFun := Quotient.map' G fun _ _ h => hG h
      left_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound' (hGF x)
      right_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound' (hFG x) }

variable {α : Type*} {f g : α → α} (hf : f.Involutive) (hf' : ∀ x, f x ≠ x) (hg : g.Involutive)
  (hg' : ∀ x, g x ≠ x) {m : ℕ}

include hf hf' hg hg'

omit hf hf' hg hg' in
/-- The parallels of the circles of two matchings stay apart: two points are on one circle exactly
when their base points are and their levels agree. -/
theorem parallels_rel_iff {χ : α → Bool} (hχ : ∀ x, χ (f x) = !χ x ∧ χ (g x) = !χ x)
    {u v : α × Fin m} :
    generatedSetoid (Prod.map f Fin.rev) (Prod.map g Fin.rev) u v ↔
      generatedSetoid f g u.1 v.1 ∧
        (if χ u.1 then u.2 else u.2.rev) = if χ v.1 then v.2 else v.2.rev := by
  set P := generatedSetoid (Prod.map f (Fin.rev : Fin m → Fin m)) (Prod.map g Fin.rev)
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | rel a b h =>
      obtain ⟨x, p⟩ := a
      rcases h with rfl | rfl
      · refine ⟨.rel _ _ (Or.inl rfl), ?_⟩
        rw [Prod.map_apply, (hχ x).1]
        cases χ x <;> simp
      · refine ⟨.rel _ _ (Or.inr rfl), ?_⟩
        rw [Prod.map_apply, (hχ x).2]
        cases χ x <;> simp
    | refl a => exact ⟨.refl _, rfl⟩
    | symm a b _ ih => exact ⟨.symm _ _ ih.1, ih.2.symm⟩
    | trans a b c _ _ ih1 ih2 => exact ⟨.trans _ _ _ ih1.1 ih2.1, ih1.2.trans ih2.2⟩
  · obtain ⟨x, p⟩ := u
    obtain ⟨y, q⟩ := v
    -- follow the circle, keeping the level
    have key : ∀ x y, generatedSetoid f g x y → ∀ p,
        P (x, p) (y, if χ x = χ y then p else p.rev) := by
      intro x y hxy
      induction hxy with
      | rel a b h =>
        intro p
        rcases h with rfl | rfl
        · rw [(hχ a).1, if_neg (by cases χ a <;> simp)]
          exact .rel _ _ (Or.inl rfl)
        · rw [(hχ a).2, if_neg (by cases χ a <;> simp)]
          exact .rel _ _ (Or.inr rfl)
      | refl a => intro p; rw [if_pos rfl]
      | symm a b _ ih =>
        intro p
        have := ih (if χ b = χ a then p else p.rev)
        refine P.symm' ?_
        revert this
        cases χ a <;> cases χ b <;> simp
      | trans a b c _ _ ih1 ih2 =>
        intro p
        refine P.trans' (ih1 p) ?_
        have := ih2 (if χ a = χ b then p else p.rev)
        revert this
        cases χ a <;> cases χ b <;> cases χ c <;> simp
    rintro ⟨hxy, hlev⟩
    have hq : (if χ x = χ y then p else p.rev) = q := by
      revert hlev
      cases χ x <;> cases χ y <;> simp +contextual
    exact hq ▸ key x y hxy p

/-- Parallel copies at different positions of one point are on different circles. -/
theorem not_parallels_rel {x : α} {p q : Fin m} (hpq : p ≠ q) :
    ¬ generatedSetoid (Prod.map f Fin.rev) (Prod.map g Fin.rev) (x, p) (x, q) := by
  obtain ⟨χ, hχ⟩ := hf.exists_twoColouring hf' hg hg'
  rw [parallels_rel_iff hχ]
  rintro ⟨-, h2⟩
  revert h2
  cases χ x <;> simp [hpq]

theorem card_quotient_parallels :
    Nat.card (Quotient (generatedSetoid (Prod.map f (Fin.rev : Fin m → Fin m))
      (Prod.map g Fin.rev))) = m * Nat.card (Quotient (generatedSetoid f g)) := by
  obtain ⟨χ, hχ⟩ := hf.exists_twoColouring hf' hg hg'
  let B : α × Fin m → Quotient (generatedSetoid f g) × Fin m :=
    fun u => (Quotient.mk _ u.1, if χ u.1 then u.2 else u.2.rev)
  have hB := fun u v => parallels_rel_iff hχ (u := u) (v := v) (m := m)
  let Bq : Quotient (generatedSetoid (Prod.map f (Fin.rev : Fin m → Fin m)) (Prod.map g Fin.rev)) →
      Quotient (generatedSetoid f g) × Fin m :=
    Quotient.lift B fun u v h => Prod.ext (Quotient.sound ((hB u v).1 h).1) ((hB u v).1 h).2
  rw [Nat.card_eq_of_bijective Bq ⟨fun u v h => ?_, fun ⟨q, l⟩ => ?_⟩, Nat.card_prod,
    Nat.card_fin, mul_comm]
  · induction u using Quotient.inductionOn with | _ u => ?_
    induction v using Quotient.inductionOn with | _ v => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Quotient.sound ((hB u v).2 ⟨Quotient.exact h1, h2⟩)
  · induction q using Quotient.inductionOn with | _ x => ?_
    refine ⟨Quotient.mk _ (x, if χ x then l else l.rev), Prod.ext rfl ?_⟩
    simp only [Bq, Quotient.lift_mk, B]
    cases χ x <;> simp

end Transfer

namespace UnorientedDiagram

variable {m : ℕ} [NeZero m] {D E : UnorientedDiagram}

/-- The parallel on which a slot of a grid lies in the all-`A` state, given by a slot of `D` and
its position there. -/
def gridLabel {n : ℕ} (u : (Fin n × Fin m × Fin m) × Fin 4) : (Fin n × Fin 4) × Fin m :=
  let a := (u.1.2.1 : ℕ)
  let b := (u.1.2.2 : ℕ) + if (u.2 : ℕ) < 2 then 0 else 1
  if h : b ≤ a then ((u.1.1, 0), ⟨a - b, (Nat.sub_le a b).trans_lt u.1.2.1.isLt⟩)
  else ((u.1.1, 2), ⟨b - a - 1, by
    have := u.1.2.2.isLt
    dsimp [a, b]
    split <;> omega⟩)

theorem gridLabel_gridPort_eq {n : ℕ} (c : Fin n) (p : Fin m) :
    gridLabel (gridPort (c, 0) p) = ((c, 0), p) ∧
    gridLabel (gridPort (c, 1) p) = ((c, 0), p.rev) ∧
    gridLabel (gridPort (c, 2) p) = ((c, 2), p) ∧
    gridLabel (gridPort (c, 3) p) = ((c, 2), p.rev) := by
  have hm := p.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [gridLabel, gridPort]
  · have h : (p : ℕ) ≤ m - 1 := by omega
    simp [gridLabel, gridPort, Fin.ext_iff, Fin.val_rev, h]
    omega
  · have h : ¬ m - 1 < m - (p + 1 : ℕ) := by omega
    simp [gridLabel, gridPort, Fin.ext_iff, Fin.val_rev, h]
    omega
  · simp [gridLabel, gridPort, Fin.ext_iff, Fin.val_rev]

theorem gridLabel_gridPort (x : Fin D.numCrossings × Fin 4) (p : Fin m) :
    generatedSetoid (Prod.map D.edge Fin.rev) (Prod.map (D.smoothPartner ∅) Fin.rev)
      (gridLabel (gridPort x p)) (x, p) := by
  obtain ⟨c, s⟩ := x
  obtain ⟨h0, h1, h2, h3⟩ := gridLabel_gridPort_eq c p
  fin_cases s
  · exact h0 ▸ .refl _
  · exact h1 ▸ .symm _ _ (.rel _ _ (Or.inr (by simp [smoothPartner])))
  · exact h2 ▸ .refl _
  · exact h3 ▸ .symm _ _ (.rel _ _ (Or.inr (by simp [smoothPartner])))

namespace IsGridCable

variable (φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m)
  (hport : ∀ (x : Fin D.numCrossings × Fin 4) (p : Fin m) (y : Fin E.numCrossings × Fin 4),
    Prod.map φ id y = gridPort x p → Prod.map φ id (E.edge y) = gridPort (D.edge x) p.rev)
  (hrow : ∀ (c : Fin D.numCrossings) (a b a' : Fin m), (a : ℕ) + 1 = a' →
    ∀ y : Fin E.numCrossings × Fin 4,
      Prod.map φ id y = ((c, a, b), 1) → Prod.map φ id (E.edge y) = ((c, a', b), 3))
  (hcol : ∀ (c : Fin D.numCrossings) (a b b' : Fin m), (b : ℕ) + 1 = b' →
    ∀ y : Fin E.numCrossings × Fin 4,
      Prod.map φ id y = ((c, a, b), 2) → Prod.map φ id (E.edge y) = ((c, a, b'), 0))

include hrow hcol

/-- Each slot of a grid is joined to the port that its label names. -/
theorem rel_gridPort_gridLabel (u : (Fin D.numCrossings × Fin m × Fin m) × Fin 4) :
    E.stateSetoid ∅ (Prod.map φ.symm id (gridPort (gridLabel u).1 (gridLabel u).2))
      (Prod.map φ.symm id u) := by
  set R := E.stateSetoid ∅
  let ψ : (Fin D.numCrossings × Fin m × Fin m) × Fin 4 → Fin E.numCrossings × Fin 4 :=
    Prod.map φ.symm id
  have harc : ∀ u s, E.smoothPartner ∅ (ψ (u, s)) = ψ (u, ![1, 0, 3, 2] s) := fun u s => by
    simp [ψ, smoothPartner]
  have hψ : ∀ v, Prod.map φ id (ψ v) = v := fun v => by simp [ψ, Prod.map]
  have hψ' : ∀ {y v}, Prod.map φ id y = v → y = ψ v := fun {y v} h => by
    subst h; simp [ψ, Prod.map]
  have hA : ∀ u, R (ψ (u, 0)) (ψ (u, 1)) := fun u => .rel _ _ (Or.inr (by simp [harc]))
  have hA' : ∀ u, R (ψ (u, 2)) (ψ (u, 3)) := fun u => .rel _ _ (Or.inr (by simp [harc]))
  have hR : ∀ c a b a', (a : Fin m).val + 1 = (a' : Fin m).val →
      R (ψ ((c, a, b), 1)) (ψ ((c, a', b), 3)) := fun c a b a' h =>
    .rel _ _ (Or.inl (hψ' (hrow c a b a' h _ (hψ _))))
  have hC : ∀ c a b b', (b : Fin m).val + 1 = (b' : Fin m).val →
      R (ψ ((c, a, b), 2)) (ψ ((c, a, b'), 0)) := fun c a b b' h =>
    .rel _ _ (Or.inl (hψ' (hcol c a b b' h _ (hψ _))))
  -- below the diagonal the staircase descends to the lower side
  have low : ∀ c (k : ℕ) (a b p : Fin m), b.val = k → p.val + k = a.val →
      R (ψ (gridPort (c, 0) p)) (ψ ((c, a, b), 0)) := by
    intro c k
    induction k with
    | zero =>
      intro a b p hb hp
      have hb' : b = 0 := Fin.ext (by simpa using hb)
      have ha : p = a := Fin.ext (by simpa using hp)
      subst hb' ha
      exact R.refl' _
    | succ k ih =>
      intro a b p hb hp
      let b' : Fin m := ⟨k, by omega⟩
      let a' : Fin m := ⟨a.val - 1, by omega⟩
      refine R.trans' ?_ (hC c a b' b (by simp [b', hb]))
      refine R.trans' ?_ (R.symm' (hA' (c, a, b')))
      refine R.trans' ?_ (hR c a' b' a (show a.val - 1 + 1 = a.val by omega))
      exact R.trans' (ih a' b' p rfl (show p.val + k = a.val - 1 by omega)) (hA _)
  -- above it the staircase climbs to the upper side
  have high : ∀ c (k : ℕ) (a b p : Fin m), b.val + k + 1 = m → p.val + a.val = b.val →
      R (ψ (gridPort (c, 2) p)) (ψ ((c, a, b), 2)) := by
    intro c k
    induction k with
    | zero =>
      intro a b p hb hp
      have hb' : b = Fin.rev 0 := Fin.ext (by simp [Fin.val_rev]; omega)
      have ha : a = p.rev := Fin.ext (by simp [Fin.val_rev]; omega)
      subst hb' ha
      exact R.refl' _
    | succ k ih =>
      intro a b p hb hp
      let b' : Fin m := ⟨b.val + 1, by omega⟩
      let a' : Fin m := ⟨a.val + 1, by omega⟩
      refine R.trans' ?_ (R.symm' (hC c a b b' rfl))
      refine R.trans' ?_ (R.symm' (hA (c, a, b')))
      refine R.trans' ?_ (R.symm' (hR c a b' a' rfl))
      exact R.trans' (ih a' b' p (show b.val + 1 + k + 1 = m by omega)
        (show p.val + (a.val + 1) = b.val + 1 by omega)) (hA' _)
  obtain ⟨⟨c, a, b⟩, s⟩ := u
  have bottom : R (ψ (gridPort (gridLabel ((c, a, b), (0 : Fin 4))).1
      (gridLabel ((c, a, b), (0 : Fin 4))).2)) (ψ ((c, a, b), 0)) := by
    by_cases h : b.val ≤ a.val
    · have : gridLabel ((c, a, b), (0 : Fin 4)) = ((c, 0), ⟨a.val - b.val, by omega⟩) := by
        simp [gridLabel, h]
      rw [this]
      exact low c _ a b _ rfl (by simp; omega)
    · have : gridLabel ((c, a, b), (0 : Fin 4)) = ((c, 2), ⟨b.val - a.val - 1, by omega⟩) := by
        simp [gridLabel, h]
      rw [this]
      refine R.trans' (high c (m - b.val) a ⟨b.val - 1, by omega⟩ _ (by simp; omega)
        (by simp; omega)) (hC c a _ b (by simp; omega))
  have top : R (ψ (gridPort (gridLabel ((c, a, b), (2 : Fin 4))).1
      (gridLabel ((c, a, b), (2 : Fin 4))).2)) (ψ ((c, a, b), 2)) := by
    by_cases h : b.val + 1 ≤ a.val
    · have : gridLabel ((c, a, b), (2 : Fin 4)) = ((c, 0), ⟨a.val - (b.val + 1), by omega⟩) := by
        simp [gridLabel, h]
      rw [this]
      refine R.trans' ?_ (R.symm' (hA' _))
      refine R.trans' ?_ (hR c ⟨a.val - 1, by omega⟩ b a (by simp; omega))
      exact R.trans' (low c _ ⟨a.val - 1, by omega⟩ b _ rfl (by simp; omega)) (hA _)
    · have : gridLabel ((c, a, b), (2 : Fin 4)) = ((c, 2), ⟨b.val + 1 - a.val - 1, by omega⟩) := by
        simp [gridLabel, h]
      rw [this]
      exact high c (m - b.val - 1) a b _ (by omega) (by simp; omega)
  fin_cases s
  · exact bottom
  · exact R.trans' bottom (hA _)
  · exact top
  · exact R.trans' top (hA' _)

include hport in
/-- Two slots on one circle of the all-`A` state have labels on one parallel. -/
theorem gridLabel_rel {y z : Fin E.numCrossings × Fin 4} (h : E.stateSetoid ∅ y z) :
    generatedSetoid (Prod.map D.edge Fin.rev) (Prod.map (D.smoothPartner ∅) Fin.rev)
      (gridLabel (Prod.map φ id y)) (gridLabel (Prod.map φ id z)) := by
  set S := generatedSetoid (Prod.map D.edge (Fin.rev : Fin m → Fin m))
    (Prod.map (D.smoothPartner ∅) Fin.rev)
  induction h with
  | rel y z h =>
    rcases h with rfl | rfl
    · obtain ⟨⟨c, a, b⟩, s, hy⟩ : ∃ u s, Prod.map φ id y = (u, s) := ⟨_, _, rfl⟩
      have port : ∀ x p, Prod.map φ id y = gridPort x p →
          S (gridLabel (Prod.map φ id y)) (gridLabel (Prod.map φ id (E.edge y))) := by
        intro x p hp
        rw [hp, hport x p y hp]
        exact S.trans' (gridLabel_gridPort x p)
          (S.trans' (.rel _ _ (Or.inl rfl)) (S.symm' (gridLabel_gridPort _ _)))
      fin_cases s
      · by_cases hb : b.val = 0
        · exact port (c, 0) a (by rw [hy]; simp [gridPort, Fin.ext_iff, hb])
        · let b' : Fin m := ⟨b.val - 1, by omega⟩
          have h1 := hcol c a b' b (show b.val - 1 + 1 = b.val by omega)
            (Prod.map φ.symm id ((c, a, b'), 2)) (by simp [Prod.map])
          have h2 : E.edge (Prod.map φ.symm id ((c, a, b'), 2)) = y := by
            refine (Equiv.prodCongr φ (Equiv.refl _)).injective ?_
            exact h1.trans hy.symm
          rw [← h2, E.edge_edge, h2, hy]
          simp only [Prod.map_apply, Equiv.apply_symm_apply, id_eq]
          convert S.refl' _ using 1
          simp [gridLabel, b', show b.val - 1 + 1 = b.val by omega]
      · by_cases ha : a.val + 1 = m
        · exact port (c, 1) b (by rw [hy]; simp [gridPort, Fin.ext_iff, Fin.val_rev]; omega)
        · have h1 := hrow c a b ⟨a.val + 1, by omega⟩ rfl y hy
          rw [hy, h1]
          convert S.refl' _ using 1
          simp [gridLabel]
      · by_cases hb : b.val + 1 = m
        · exact port (c, 2) a.rev
            (by rw [hy]; simp [gridPort, Fin.ext_iff, Fin.val_rev]; omega)
        · have h1 := hcol c a b ⟨b.val + 1, by omega⟩ rfl y hy
          rw [hy, h1]
          convert S.refl' _ using 1
          simp [gridLabel]
      · by_cases ha : a.val = 0
        · exact port (c, 3) b.rev (by rw [hy]; simp [gridPort, Fin.ext_iff, ha])
        · let a' : Fin m := ⟨a.val - 1, by omega⟩
          have h1 := hrow c a' b a (show a.val - 1 + 1 = a.val by omega)
            (Prod.map φ.symm id ((c, a', b), 1)) (by simp [Prod.map])
          have h2 : E.edge (Prod.map φ.symm id ((c, a', b), 1)) = y := by
            refine (Equiv.prodCongr φ (Equiv.refl _)).injective ?_
            exact h1.trans hy.symm
          rw [← h2, E.edge_edge, h2, hy]
          simp only [Prod.map_apply, Equiv.apply_symm_apply, id_eq]
          convert S.refl' _ using 1
          have : a = ⟨a.val - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [this]
          simp [gridLabel, a']
    · convert S.refl' _ using 1
      obtain ⟨d, s⟩ := y
      fin_cases s <;> simp [smoothPartner, gridLabel]
  | refl a => exact S.refl' _
  | symm a b _ ih => exact S.symm' ih
  | trans a b c _ _ ih1 ih2 => exact S.trans' ih1 ih2

include hport in
/-- Labels on one parallel of a circle name ports on one circle of the all-`A` state. -/
theorem gridPort_rel : generatedSetoid (Prod.map D.edge (Fin.rev : Fin m → Fin m))
    (Prod.map (D.smoothPartner ∅) Fin.rev) ≤
      (E.stateSetoid ∅).comap fun u => Prod.map φ.symm id (gridPort u.1 u.2) := by
  refine Setoid.eqvGen_le ?_
  rintro u v (rfl | rfl)
  · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
    refine (Equiv.prodCongr φ (Equiv.refl _)).injective ?_
    refine (hport u.1 u.2 _ (by simp [Prod.map])).trans ?_
    simp [Prod.map]
  · obtain ⟨⟨c, s⟩, p⟩ := u
    set R := E.stateSetoid ∅
    have key : ∀ s p t q, gridLabel (gridPort (c, s) p) = ((c, t), q) →
        R (Prod.map φ.symm id (gridPort (c, t) q)) (Prod.map φ.symm id (gridPort (c, s) p)) := by
      intro s p t q e
      have := IsGridCable.rel_gridPort_gridLabel φ hrow hcol (gridPort (c, s) p)
      rwa [e] at this
    show R _ _
    have h0 := gridLabel_gridPort_eq c p
    have h1 := gridLabel_gridPort_eq c p.rev
    simp only [Fin.rev_rev] at h1
    fin_cases s <;> simp only [Prod.map_apply, smoothPartner]
    · exact key 1 p.rev 0 p h1.2.1
    · exact R.symm' (key 1 p 0 p.rev h0.2.1)
    · exact key 3 p.rev 2 p h1.2.2.2
    · exact R.symm' (key 3 p 2 p.rev h0.2.2.2)

end IsGridCable

variable (h : IsGridCable D E m)

include h

theorem IsGridCable.numCrossings_eq : E.numCrossings = m ^ 2 * D.numCrossings := by
  obtain ⟨-, φ, -⟩ := h
  have := Fintype.card_congr φ
  simp only [Fintype.card_fin, Fintype.card_prod] at this
  rw [this]; ring

/-- Each circle of the all-`A` state of `D` gives `m` circles in that of its parallels. -/
theorem IsGridCable.stateCircles_empty : E.stateCircles ∅ = m * D.stateCircles ∅ := by
  obtain ⟨hfree, φ, hport, hrow, hcol⟩ := h
  rw [stateCircles_eq, stateCircles_eq, hfree, mul_add, ← card_quotient_parallels D.edge_edge
    D.edge_ne (D.smoothPartner_involutive ∅) (D.smoothPartner_ne ∅)]
  congr 1
  refine card_quotient_eq_of_inverse (fun y => gridLabel (Prod.map φ id y))
    (fun u => Prod.map φ.symm id (gridPort u.1 u.2))
    (fun y z hyz => IsGridCable.gridLabel_rel φ hport hrow hcol hyz)
    (IsGridCable.gridPort_rel φ hport hrow hcol) (fun y => ?_) fun u => ?_
  · have := IsGridCable.rel_gridPort_gridLabel φ hrow hcol (Prod.map φ id y)
    simpa [Prod.map] using this
  · simpa [Prod.map] using gridLabel_gridPort u.1 u.2

/-- Parallels of an `A`-adequate diagram are `A`-adequate. -/
theorem IsGridCable.isAAdequate (hD : D.IsAAdequate) : E.IsAAdequate := by
  obtain ⟨-, φ, hport, hrow, hcol⟩ := h
  intro d hd
  have hrel := IsGridCable.gridLabel_rel φ hport hrow hcol
    ((mem_closureUnder_iff E.edge_injective (E.smoothPartner_involutive ∅).injective).1 hd)
  obtain ⟨⟨c, a, b⟩, hc⟩ : ∃ v, φ d = v := ⟨_, rfl⟩
  simp only [Prod.map_apply, hc, id_eq] at hrel
  rcases lt_trichotomy b.val a.val with hlt | heq | hgt
  · refine not_parallels_rel D.edge_edge D.edge_ne (D.smoothPartner_involutive ∅)
      (D.smoothPartner_ne ∅) (m := m) (x := (c, 0)) (p := ⟨a.val - b.val, by omega⟩)
      (q := ⟨a.val - (b.val + 1), by omega⟩) (by simp [Fin.ext_iff]; omega) ?_
    simpa [gridLabel, hlt.le, Nat.succ_le_of_lt hlt] using hrel
  · refine hD c ((mem_closureUnder_iff D.edge_injective
      (D.smoothPartner_involutive ∅).injective).2 ?_)
    obtain ⟨χ, hχ⟩ := Function.Involutive.exists_twoColouring D.edge_edge D.edge_ne
      (D.smoothPartner_involutive ∅) (D.smoothPartner_ne ∅)
    have := ((parallels_rel_iff hχ).1 hrel).1
    simpa [gridLabel, heq] using this
  · refine not_parallels_rel D.edge_edge D.edge_ne (D.smoothPartner_involutive ∅)
      (D.smoothPartner_ne ∅) (m := m) (x := (c, 2)) (p := ⟨b.val - a.val - 1, by omega⟩)
      (q := ⟨b.val + 1 - a.val - 1, by omega⟩) (by simp [Fin.ext_iff]; omega) ?_
    simpa [gridLabel, not_le.2 hgt, not_le.2 (hgt.trans (Nat.lt_succ_self _))] using hrel

omit h

/-- Reflects the slots of every crossing: `1` and `3` change places. -/
def slotSwap {α : Type*} (x : α × Fin 4) : α × Fin 4 := (x.1, Equiv.swap 1 3 x.2)

theorem slotSwap_slotSwap {α : Type*} (x : α × Fin 4) : slotSwap (slotSwap x) = x :=
  Prod.ext rfl (Equiv.swap_apply_self _ _ _)

theorem reflect_edge (D : UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.reflect.edge x = slotSwap (D.edge (slotSwap x)) := rfl

/-- The `B`-smoothing of a diagram is the `A`-smoothing of its reflection. -/
theorem smoothPartner_reflect (D : UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    slotSwap (D.smoothPartner univ x) = D.reflect.smoothPartner ∅ (slotSwap x) := by
  obtain ⟨c, s⟩ := x
  show (c, Equiv.swap 1 3 (if c ∈ univ then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s)) =
    (c, if c ∈ (∅ : Finset (Fin D.numCrossings)) then ![3, 2, 1, 0] (Equiv.swap 1 3 s)
      else ![1, 0, 3, 2] (Equiv.swap 1 3 s))
  rw [if_pos (mem_univ c), if_neg (notMem_empty c)]
  refine congrArg (Prod.mk c) ?_
  revert s
  decide

theorem stateSetoid_reflect (D : UnorientedDiagram) (x y : Fin D.numCrossings × Fin 4) :
    D.reflect.stateSetoid ∅ (slotSwap x) (slotSwap y) ↔ D.stateSetoid univ x y := by
  constructor
  · suffices h : ∀ u v, D.reflect.stateSetoid ∅ u v →
        D.stateSetoid univ (slotSwap u) (slotSwap v) by
      intro hxy
      exact (congrArg₂ (fun u v => D.stateSetoid univ u v) (slotSwap_slotSwap x)
        (slotSwap_slotSwap y)).mp (h _ _ hxy)
    intro u v huv
    induction huv with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (Or.inl ((slotSwap_slotSwap (D.edge (slotSwap a))).symm.trans rfl))
      · refine .rel _ _ (Or.inr ?_)
        exact (slotSwap_slotSwap _).symm.trans (congrArg slotSwap
          ((D.smoothPartner_reflect (slotSwap a)).trans
            (congrArg (D.reflect.smoothPartner ∅) (slotSwap_slotSwap a))))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro hxy
    induction hxy with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (Or.inl ((D.reflect_edge _).trans
          (congrArg (fun x => slotSwap (D.edge x)) (slotSwap_slotSwap a))))
      · exact .rel _ _ (Or.inr (D.smoothPartner_reflect a).symm)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem stateCircles_reflect (D : UnorientedDiagram) :
    D.reflect.stateCircles ∅ = D.stateCircles univ := by
  rw [stateCircles_eq, stateCircles_eq]
  refine congrArg (· + D.numFreeCircles) (Nat.card_congr ?_).symm
  exact Quotient.congr (Function.Involutive.toPerm slotSwap slotSwap_slotSwap)
    fun a b => (D.stateSetoid_reflect a b).symm

theorem isAAdequate_reflect_iff (D : UnorientedDiagram) :
    D.reflect.IsAAdequate ↔ D.IsBAdequate := by
  have h : ∀ c : Fin D.numCrossings, D.reflect.stateSetoid ∅ (c, 0) (c, 2) ↔
      D.stateSetoid univ (c, 0) (c, 2) := fun c => D.stateSetoid_reflect (c, 0) (c, 2)
  constructor
  · intro hD c hc
    refine hD c ((mem_closureUnder_iff D.reflect.edge_injective
      (D.reflect.smoothPartner_involutive _).injective).2 ((h c).2 ?_))
    exact (mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective).1 hc
  · intro hD c hc
    refine hD c ((mem_closureUnder_iff D.edge_injective
      (D.smoothPartner_involutive _).injective).2 ((h c).1 ?_))
    exact (mem_closureUnder_iff D.reflect.edge_injective
      (D.reflect.smoothPartner_involutive _).injective).1 hc

theorem IsGridCable.reflect (h : IsGridCable D E m) : IsGridCable D.reflect E.reflect m := by
  obtain ⟨hfree, φ, hport, hrow, hcol⟩ := h
  let ρ : Fin D.numCrossings × Fin m × Fin m ≃ Fin D.numCrossings × Fin m × Fin m :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr Fin.revPerm (Equiv.refl _))
  let Θ : (Fin D.numCrossings × Fin m × Fin m) × Fin 4 →
      (Fin D.numCrossings × Fin m × Fin m) × Fin 4 := fun u => slotSwap (ρ u.1, u.2)
  have hΘ : ∀ u, Θ (Θ u) = u := fun u => by
    obtain ⟨⟨c, a, b⟩, s⟩ := u
    simp [Θ, ρ, slotSwap]
  have hφ : ∀ z : Fin E.numCrossings × Fin 4,
      Prod.map (φ.trans ρ) id (slotSwap z) = Θ (Prod.map φ id z) := fun z => rfl
  have hΘport : ∀ x p, Θ (gridPort x p) = gridPort (slotSwap x) p.rev := by
    rintro ⟨c, s⟩ p
    fin_cases s <;> simp [Θ, ρ, slotSwap, gridPort, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  have hstart : ∀ (y : Fin E.numCrossings × Fin 4) u,
      Prod.map (φ.trans ρ) id y = u → Prod.map φ id (slotSwap y) = Θ u := by
    intro y u hy
    rw [← hy, ← congrArg (Prod.map (φ.trans ρ) id) (slotSwap_slotSwap y), hφ, hΘ]
  have hend : ∀ (y : Fin E.numCrossings × Fin 4) v,
      Prod.map φ id (E.edge (slotSwap y)) = v →
        Prod.map (φ.trans ρ) id (E.reflect.edge y) = Θ v := by
    intro y v hv
    exact (hφ (E.edge (slotSwap y))).trans (congrArg Θ hv)
  refine ⟨hfree, φ.trans ρ, fun x p y hy => ?_, fun c a b a' ha y hy => ?_,
    fun c a b b' hb y hy => ?_⟩
  · have h1 := hport (slotSwap x) p.rev (slotSwap y) ((hstart y _ hy).trans (hΘport x p))
    rw [Fin.rev_rev] at h1
    exact (hend y _ h1).trans (hΘport _ _)
  · have h1 := hrow c a'.rev b a.rev (by simp [Fin.val_rev]; omega)
      (Prod.map φ.symm id ((c, a'.rev, b), 1)) (by simp [Prod.map])
    have h2 : E.edge (Prod.map φ.symm id ((c, a'.rev, b), 1)) = slotSwap y := by
      refine (Equiv.prodCongr φ (Equiv.refl _)).injective ?_
      exact h1.trans (((hstart y _ hy).trans (by simp [Θ, ρ, slotSwap, Prod.map])).symm)
    refine (hend y ((c, a'.rev, b), 1) ?_).trans (by simp [Θ, ρ, slotSwap, Prod.map]; rfl)
    exact (congrArg (fun z => Prod.map φ id z) ((congrArg E.edge h2.symm).trans
      (E.edge_edge _))).trans (by simp [Prod.map])
  · have h1 := hcol c a.rev b b' hb (slotSwap y)
      ((hstart y _ hy).trans (by simp [Θ, ρ, slotSwap, Prod.map, Equiv.swap_apply_of_ne_of_ne]))
    exact (hend y _ h1).trans
      (by simp [Θ, ρ, slotSwap, Prod.map, Equiv.swap_apply_of_ne_of_ne]; rfl)

/-- Each circle of the all-`B` state of `D` gives `m` circles in that of its parallels. -/
theorem IsGridCable.stateCircles_univ (h : IsGridCable D E m) :
    E.stateCircles univ = m * D.stateCircles univ := by
  rw [← stateCircles_reflect, ← stateCircles_reflect, h.reflect.stateCircles_empty]

/-- Parallels of a `B`-adequate diagram are `B`-adequate. -/
theorem IsGridCable.isBAdequate (h : IsGridCable D E m) (hD : D.IsBAdequate) : E.IsBAdequate :=
  (isAAdequate_reflect_iff E).1 (h.reflect.isAAdequate ((isAAdequate_reflect_iff D).2 hD))

end UnorientedDiagram

end Canon
