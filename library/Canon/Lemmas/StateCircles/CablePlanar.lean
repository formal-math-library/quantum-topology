import Canon.Lemmas.StateCircles.CableFaces
import Canon.Lemmas.StateCircles.CableLoop
import Canon.Lemmas.StateCircles.Faces
import Canon.Lemmas.StateCircles.GenusZero
import Canon.Lemmas.CombinatorialMap.Orientation

/-!
# The cable of a planar diagram is planar, and its loops split simultaneously

In the language of `Canon.Lemmas.StateCircles.Cable`, let the base diagram carry a two-colouring
`o` of its darts that is reversed by the arcs and by both smoothings (a checkerboard colouring of
the faces), and let it have genus zero: four times the number of its faces is the number of darts
plus eight times the number of connected components.

* `StateCircles.Cable.oE`: the induced two-colouring of the darts of the `m`-th cable.
* `StateCircles.Cable.card_cycles_facePerm`: the faces of the cable are the circles of the two
  smoothings sorted by colour.
* `StateCircles.Cable.card_connSetoid_le`: the cable has at most as many connected components as
  the base diagram.
* `StateCircles.Cable.exists_genus_zero_state`: the cable has genus zero.
* `StateCircles.Cable.numCircles_loops`: for `m ≥ 2`, switching any set of loops of the smoothing
  `a` of the cable raises the number of closed curves by the number of loops switched.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*}

/-- Two numbers with an odd sum have different parities. -/
theorem decide_mod_two_of_add_odd {x y : ℕ} (hxy : (x + y) % 2 = 1) :
    decide (x % 2 = 1) = !decide (y % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · have hx : x % 2 = 1 := by omega
    simp [hx, hy]
  · have hx : x % 2 = 0 := by omega
    simp [hx, hy]

/-- Two numbers with an even sum have the same parity. -/
theorem decide_mod_two_of_add_even {x y : ℕ} (hxy : (x + y) % 2 = 0) :
    decide (x % 2 = 1) = decide (y % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · have hx : x % 2 = 0 := by omega
    simp [hx, hy]
  · have hx : x % 2 = 1 := by omega
    simp [hx, hy]

section Defs

variable (a b : H → H) (t : H → Bool) (m : ℕ) (o : H → Bool)

/-- The two-colouring of the darts of the cable induced by a two-colouring `o` of the darts of
the base diagram: for odd `m` it is `o` changed along the rows and columns of each grid, for even
`m` the bit `t` changed in the same way. -/
def oE (x : H × Fin m × Fin m) : Bool :=
  xor (decide (((x.2.1 : ℕ) + x.2.2) % 2 = 1)) (if m % 2 = 1 then o x.1 else t x.1)

/-- The smoothing of the cable that turns clockwise at the darts of colour `true`. -/
def sortA (x : H × Fin m × Fin m) : H × Fin m × Fin m :=
  if xor (oE t m o x) (t x.1) then pairA a m x else pairB b m x

/-- The smoothing of the cable that turns counterclockwise at the darts of colour `true`. -/
def sortB (x : H × Fin m × Fin m) : H × Fin m × Fin m :=
  if xor (oE t m o x) (t x.1) then pairB b m x else pairA a m x

end Defs

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ) {o : H → Bool}
  (ho_α : ∀ d, o (α d) = !o d) (ho_a : ∀ d, o (a d) = !o d) (ho_b : ∀ d, o (b d) = !o d)

include h ho_a in
/-- The colouring of the cable is reversed by the smoothing `a`. -/
theorem oE_pairA (x : H × Fin m × Fin m) : oE t m o (pairA a m x) = !oE t m o x := by
  obtain ⟨d, r, s⟩ := x
  unfold oE pairA
  simp only
  rw [h.t_a, ho_a, Nat.add_comm (s : ℕ) r]
  split_ifs <;> cases decide (((r : ℕ) + s) % 2 = 1) <;> simp

include h ho_b in
/-- The colouring of the cable is reversed by the smoothing `b`. -/
theorem oE_pairB (x : H × Fin m × Fin m) : oE t m o (pairB b m x) = !oE t m o x := by
  obtain ⟨d, r, s⟩ := x
  unfold oE pairB
  simp only
  have hr := r.isLt
  have hs := s.isLt
  have e : decide ((((s.rev : Fin m) : ℕ) + (r.rev : Fin m)) % 2 = 1) =
      decide (((r : ℕ) + s) % 2 = 1) := by
    apply decide_mod_two_of_add_even
    rw [Fin.val_rev, Fin.val_rev]
    omega
  rw [e, h.t_b, ho_b]
  split_ifs <;> cases decide (((r : ℕ) + s) % 2 = 1) <;> simp

include h ho_α ho_a ho_b in
/-- The colouring of the cable is reversed by the arcs. -/
theorem oE_edge (x : H × Fin m × Fin m) : oE t m o (edge α a b t m x) = !oE t m o x := by
  obtain ⟨d, r, s⟩ := x
  have hr := r.isLt
  have hsl := s.isLt
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
    rw [e1]
    unfold oE
    simp only
    rw [ho_α]
    by_cases hm : m % 2 = 1
    · have e : decide (((flip α t m d r : ℕ) + s) % 2 = 1) = decide (((r : ℕ) + s) % 2 = 1) := by
        unfold flip
        split_ifs
        · apply decide_mod_two_of_add_even
          rw [Fin.val_rev]
          omega
        · rfl
      rw [e, if_pos hm, if_pos hm]
      cases decide (((r : ℕ) + s) % 2 = 1) <;> simp
    · rw [if_neg hm, if_neg hm]
      unfold flip
      by_cases ht : t d = t (α d)
      · rw [if_pos ht, ← ht]
        have e : decide ((((r.rev : Fin m) : ℕ) + s) % 2 = 1) = !decide (((r : ℕ) + s) % 2 = 1) := by
          apply decide_mod_two_of_add_odd
          rw [Fin.val_rev]
          omega
        rw [e]
        cases decide (((r : ℕ) + s) % 2 = 1) <;> simp
      · rw [if_neg ht]
        have e : t (α d) = !t d := by
          cases h1 : t d <;> cases h2 : t (α d) <;> simp_all
        rw [e]
        cases decide (((r : ℕ) + s) % 2 = 1) <;> simp
  · have e1 : edge α a b t m (d, r, s) =
        (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    unfold oE
    simp only
    have e : decide ((((r.rev : Fin m) : ℕ) + (m - s)) % 2 = 1) =
        !decide (((r : ℕ) + s) % 2 = 1) := by
      apply decide_mod_two_of_add_odd
      rw [Fin.val_rev]
      omega
    rw [e, t_ab h, ho_a, ho_b, Bool.not_not]
    split_ifs <;> cases decide (((r : ℕ) + s) % 2 = 1) <;> simp

include h ho_a in
/-- Whether the smoothing `a` turns clockwise at the darts of colour `true` is the same at the
two ends of an `a`-arc. -/
theorem xor_oE_pairA (x : H × Fin m × Fin m) :
    xor (oE t m o (pairA a m x)) (t (pairA a m x).1) = xor (oE t m o x) (t x.1) := by
  rw [oE_pairA h m ho_a]
  show xor (!oE t m o x) (t (a x.1)) = _
  rw [h.t_a]
  cases oE t m o x <;> cases t x.1 <;> rfl

include h ho_b in
/-- Whether the smoothing `a` turns clockwise at the darts of colour `true` is the same at the
two ends of a `b`-arc. -/
theorem xor_oE_pairB (x : H × Fin m × Fin m) :
    xor (oE t m o (pairB b m x)) (t (pairB b m x).1) = xor (oE t m o x) (t x.1) := by
  rw [oE_pairB h m ho_b]
  show xor (!oE t m o x) (t (b x.1)) = _
  rw [h.t_b]
  cases oE t m o x <;> cases t x.1 <;> rfl

include h ho_a ho_b in
/-- The smoothing sorted by colour is an involution. -/
theorem sortA_sortA (x : H × Fin m × Fin m) : sortA a b t m o (sortA a b t m o x) = x := by
  unfold sortA
  by_cases e : xor (oE t m o x) (t x.1) = true
  · rw [if_pos e, if_pos (by rw [xor_oE_pairA h m ho_a]; exact e), pairA_pairA h]
  · rw [if_neg e, if_neg (by rw [xor_oE_pairB h m ho_b]; exact e), pairB_pairB h]

include h ho_a ho_b in
/-- The complementary smoothing sorted by colour is an involution. -/
theorem sortB_sortB (x : H × Fin m × Fin m) : sortB a b t m o (sortB a b t m o x) = x := by
  unfold sortB
  by_cases e : xor (oE t m o x) (t x.1) = true
  · rw [if_pos e, if_pos (by rw [xor_oE_pairB h m ho_b]; exact e), pairB_pairB h]
  · rw [if_neg e, if_neg (by rw [xor_oE_pairA h m ho_a]; exact e), pairA_pairA h]

include h ho_a ho_b in
/-- The smoothing sorted by colour reverses the colouring. -/
theorem oE_sortA (x : H × Fin m × Fin m) : oE t m o (sortA a b t m o x) = !oE t m o x := by
  unfold sortA
  split_ifs
  · exact oE_pairA h m ho_a x
  · exact oE_pairB h m ho_b x

include h ho_a ho_b in
/-- The complementary smoothing sorted by colour reverses the colouring. -/
theorem oE_sortB (x : H × Fin m × Fin m) : oE t m o (sortB a b t m o x) = !oE t m o x := by
  unfold sortB
  split_ifs
  · exact oE_pairB h m ho_b x
  · exact oE_pairA h m ho_a x

include ho_α ho_a ho_b in
/-- A face step of the cable is an arc followed by one of the two smoothings sorted by colour,
according to the colour of the dart. -/
theorem facePerm_eq_ite (x : H × Fin m × Fin m) :
    facePerm h m x = if oE t m o x then sortA a b t m o (edge α a b t m x)
      else sortB a b t m o (edge α a b t m x) := by
  rw [facePerm_apply]
  have e := oE_edge h m ho_α ho_a ho_b x
  unfold rot sortA sortB
  cases hx : oE t m o x
  · rw [hx] at e
    rw [e]
    cases t (edge α a b t m x).1 <;> simp
  · rw [hx] at e
    rw [e]
    cases t (edge α a b t m x).1 <;> simp

include ho_α ho_a ho_b in
/-- **Faces of the cable as circles.** The faces of the cable are the closed curves of the two
smoothings sorted by colour. -/
theorem card_cycles_facePerm [Finite H] :
    Nat.card (Quotient (Perm.SameCycle.setoid (facePerm h m))) =
      numCircles (edge α a b t m) (sortA a b t m o) +
        numCircles (edge α a b t m) (sortB a b t m o) :=
  card_sameCycle_eq_numCircles_add (edge_edge h m) (sortA_sortA h m ho_a ho_b)
    (sortB_sortB h m ho_a ho_b) (oE_edge h m ho_α ho_a ho_b) (oE_sortA h m ho_a ho_b)
    (oE_sortB h m ho_a ho_b) (facePerm_eq_ite h m ho_α ho_a ho_b)

include h in
/-- Inside a grid of the cable every dart is connected to the dart of its row on the side. -/
theorem connSetoid_col (d : H) : ∀ (n : ℕ) (r s : Fin m), (s : ℕ) = n →
    connSetoid (edge α a b t m) (pairB b m) (pairA a m) (d, r, s) (d, r, ⟨0, s.pos⟩) := by
  intro n
  induction n with
  | zero =>
    intro r s hs
    have e : s = ⟨0, s.pos⟩ := Fin.ext hs
    rw [← e]
  | succ n ih =>
    intro r s hs
    have hs0 : (s : ℕ) ≠ 0 := by omega
    have hsl := s.isLt
    have h1 : connSetoid (edge α a b t m) (pairB b m) (pairA a m) (d, r, s)
        (edge α a b t m (d, r, s)) := Relation.EqvGen.rel _ _ (Or.inl rfl)
    have h2 : connSetoid (edge α a b t m) (pairB b m) (pairA a m) (edge α a b t m (d, r, s))
        (pairA a m (edge α a b t m (d, r, s))) := Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    have h3 : connSetoid (edge α a b t m) (pairB b m) (pairA a m)
        (pairA a m (edge α a b t m (d, r, s)))
        (pairB b m (pairA a m (edge α a b t m (d, r, s)))) :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    have e : pairB b m (pairA a m (edge α a b t m (d, r, s))) = (d, r, ⟨s - 1, by omega⟩) := by
      rw [← stepPerm_apply h m, stepPerm_of_ne_zero h m d r s hs0]
      show (b (b d), _, _) = _
      rw [h.b_b]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp only [Fin.rev_rev]
      · simp only [Fin.val_rev]
        omega
    rw [e] at h3
    exact Setoid.trans' _ h1 (Setoid.trans' _ h2 (Setoid.trans' _ h3
      (ih r ⟨s - 1, by omega⟩ (by simp only; omega))))

include h in
/-- Every dart of a grid of the cable is connected to the dart in its first row on the side. -/
theorem connSetoid_origin (hm : 0 < m) (d : H) (r s : Fin m) :
    connSetoid (edge α a b t m) (pairB b m) (pairA a m) (d, r, s) (d, ⟨0, hm⟩, ⟨0, hm⟩) := by
  have h1 := connSetoid_col h m d s r s rfl
  have h2 : connSetoid (edge α a b t m) (pairB b m) (pairA a m) (d, r, ⟨0, s.pos⟩)
      (pairA a m (d, r, ⟨0, s.pos⟩)) := Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  have h3 := connSetoid_col h m (a d) r ⟨0, hm⟩ r rfl
  have h4 : connSetoid (edge α a b t m) (pairB b m) (pairA a m) (a d, ⟨0, hm⟩, ⟨0, hm⟩)
      (pairA a m (a d, ⟨0, hm⟩, ⟨0, hm⟩)) := Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  have e : pairA a m (a d, (⟨0, hm⟩ : Fin m), (⟨0, hm⟩ : Fin m)) = (d, ⟨0, hm⟩, ⟨0, hm⟩) := by
    show (a (a d), _, _) = _
    rw [h.a_a]
  rw [e] at h4
  exact Setoid.trans' _ h1 (Setoid.trans' _ h2 (Setoid.trans' _ h3 h4))

include h in
/-- **The cable is as connected as the base diagram.** -/
theorem card_connSetoid_le [Finite H] (hm : 0 < m) :
    Nat.card (Quotient (connSetoid (edge α a b t m) (pairB b m) (pairA a m))) ≤
      Nat.card (Quotient (connSetoid α a b)) := by
  have hle : connSetoid α a b ≤ Setoid.comap
      (fun d : H => ((d, ⟨0, hm⟩, ⟨0, hm⟩) : H × Fin m × Fin m))
      (connSetoid (edge α a b t m) (pairB b m) (pairA a m)) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | rfl)
    · have h1 : connSetoid (edge α a b t m) (pairB b m) (pairA a m)
          (x, (⟨0, hm⟩ : Fin m), (⟨0, hm⟩ : Fin m))
          (edge α a b t m (x, ⟨0, hm⟩, ⟨0, hm⟩)) := Relation.EqvGen.rel _ _ (Or.inl rfl)
      have e : edge α a b t m (x, (⟨0, hm⟩ : Fin m), (⟨0, hm⟩ : Fin m)) =
          (α x, flip α t m x ⟨0, hm⟩, ⟨0, hm⟩) := dif_pos rfl
      rw [e] at h1
      exact (connSetoid (edge α a b t m) (pairB b m) (pairA a m)).trans' h1
        (connSetoid_origin h m hm _ _ _)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    · have h1 : connSetoid (edge α a b t m) (pairB b m) (pairA a m)
          (x, (⟨0, hm⟩ : Fin m), (⟨0, hm⟩ : Fin m))
          (pairB b m (x, ⟨0, hm⟩, ⟨0, hm⟩)) := Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      exact (connSetoid (edge α a b t m) (pairB b m) (pairA a m)).trans' h1
        (connSetoid_origin h m hm _ _ _)
  refine Nat.card_le_card_of_surjective
    (Quotient.map' (fun d : H => ((d, ⟨0, hm⟩, ⟨0, hm⟩) : H × Fin m × Fin m))
      fun _ _ hxy => hle hxy) ?_
  intro q
  induction q using Quotient.inductionOn' with
  | h x =>
    obtain ⟨d, r, s⟩ := x
    exact ⟨Quotient.mk'' d, Quotient.sound' (Setoid.symm' _ (connSetoid_origin h m hm d r s))⟩

section Crossings

variable {C : Type*} [Fintype C] [DecidableEq C] {cr : H × Fin m × Fin m → C}
  (hcr : IsSmoothingPair (edge α a b t m) (pairB b m) (pairA a m) cr)

include h ho_α ho_a ho_b hcr in
/-- **The cable of a diagram of genus zero has genus zero.** If four times the number of faces of
the base diagram is its number of darts plus eight times its number of connected components,
the crossings of the cable at which the smoothing `a` turns clockwise at the darts of colour
`true` form a state of genus zero. -/
theorem exists_genus_zero_state [Finite H] (hm : 0 < m)
    (hg : 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) =
      Nat.card H + 8 * Nat.card (Quotient (connSetoid α a b)))
    (hC : 4 * Fintype.card C = Nat.card H * (m * m)) :
    ∃ U : Finset C, (∀ x, cr x ∈ U ↔ xor (oE t m o x) (t x.1) = true) ∧
      numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr U) +
          numCircles (edge α a b t m) (statePairing (pairA a m) (pairB b m) cr U) =
        Fintype.card C +
          2 * Nat.card (Quotient (connSetoid (edge α a b t m) (pairB b m) (pairA a m))) := by
  classical
  have hmem : ∀ x, cr x ∈ (Finset.univ.filter fun c =>
      ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true) ↔ xor (oE t m o x) (t x.1) = true := by
    intro x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, x', hx', he⟩
      rcases hcr.fibre x x' hx' with rfl | rfl | rfl | rfl
      · exact he
      · rwa [xor_oE_pairB h m ho_b] at he
      · rwa [xor_oE_pairA h m ho_a] at he
      · rwa [xor_oE_pairB h m ho_b, xor_oE_pairA h m ho_a] at he
    · exact fun he => ⟨Finset.mem_univ _, x, rfl, he⟩
  refine ⟨_, hmem, ?_⟩
  have e1 : statePairing (pairB b m) (pairA a m) cr (Finset.univ.filter fun c =>
      ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true) = sortB a b t m o := by
    funext x
    unfold sortB
    by_cases hx : cr x ∈ (Finset.univ.filter fun c =>
        ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true)
    · rw [statePairing_of_mem hx, if_pos ((hmem x).mp hx)]
    · rw [statePairing_of_notMem hx, if_neg (fun he => hx ((hmem x).mpr he))]
  have e2 : statePairing (pairA a m) (pairB b m) cr (Finset.univ.filter fun c =>
      ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true) = sortA a b t m o := by
    funext x
    unfold sortA
    by_cases hx : cr x ∈ (Finset.univ.filter fun c =>
        ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true)
    · rw [statePairing_of_mem hx, if_pos ((hmem x).mp hx)]
    · rw [statePairing_of_notMem hx, if_neg (fun he => hx ((hmem x).mpr he))]
  have upper := (hcr.resort (Finset.univ.filter fun c =>
      ∃ x, cr x = c ∧ xor (oE t m o x) (t x.1) = true)).numCircles_add_numCircles_le
  rw [connSetoid_resort] at upper
  rw [e1, e2] at upper ⊢
  have faces := card_cycles_facePerm h m ho_α ho_a ho_b
  have count := card_add_card_cycles_baseFacePerm_le h m hm
  have conn := card_connSetoid_le h m hm
  omega

include h ho_α ho_a in
/-- On the antidiagonals of the grids, for `m ≥ 2`, two darts on one closed curve of the
smoothing `a` of the cable agree on whether `a` turns clockwise at the darts of colour `true`. -/
theorem xor_oE_eq_of_antidiagonal (hm : 2 ≤ m) (d d' : H) (r s r' s' : Fin m)
    (hrs : (r : ℕ) + s + 1 = m) (hrs' : (r' : ℕ) + s' + 1 = m)
    (hc : circleSetoid (edge α a b t m) (pairA a m) (d, r, s) (d', r', s')) :
    xor (oE t m o (d, r, s)) (t d) = xor (oE t m o (d', r', s')) (t d') := by
  unfold oE
  simp only
  by_cases hm2 : m % 2 = 1
  · rw [if_pos hm2, if_pos hm2, decide_eq_false (by omega), decide_eq_false (by omega)]
    simp only [Bool.false_bne]
    have ho : ∀ e, o (baseStepPerm h e) = o e := by
      intro e
      rw [baseStepPerm_apply, ho_a, ho_α, Bool.not_not]
    rw [circleSetoid_iff h m, sameCycle_iff h m, sameCycle_iff h m,
      phi_of_lt m d r s (by omega), phi_of_lt m d' r' s' (by omega)] at hc
    have hpa : phi b t m (pairA a m (d', r', s')) =
        (a d', lam t m (a d') ⟨(s' : ℕ) + r', by omega⟩) := phi_of_lt m (a d') s' r' (by omega)
    rw [hpa] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : o d = o d' := CombinatorialMapB.eq_of_sameCycle ho h1
      have e2 : t d = t d' := by
        simp only at h2
        unfold lam at h2
        cases htd : t d <;> cases htd' : t d' <;> simp only [htd, htd', if_true, if_false,
          Bool.false_eq_true] at h2 ⊢
        · have := congrArg Fin.val h2
          simp only [Fin.val_rev] at this
          omega
        · have := congrArg Fin.val h2
          simp only [Fin.val_rev] at this
          omega
      rw [e1, e2]
    · have e1 : o d = !o d' := by
        rw [← ho_a]
        exact CombinatorialMapB.eq_of_sameCycle ho h1
      have e2 : t d = !t d' := by
        simp only at h2
        unfold lam at h2
        rw [h.t_a] at h2
        cases htd : t d <;> cases htd' : t d' <;> simp only [htd, htd', if_true, if_false,
          Bool.false_eq_true, Bool.not_true, Bool.not_false] at h2 ⊢
        · have := congrArg Fin.val h2
          simp only [Fin.val_rev] at this
          omega
        · have := congrArg Fin.val h2
          simp only [Fin.val_rev] at this
          omega
      rw [e1, e2]
      cases o d' <;> cases t d' <;> rfl
  · rw [if_neg hm2, if_neg hm2, decide_eq_true (by omega), decide_eq_true (by omega)]
    cases t d <;> cases t d' <;> rfl

include h in
/-- Being a loop of the smoothing `a` does not depend on the dart chosen at the crossing. -/
theorem circleSetoid_pairB_of_fibre {x x' : H × Fin m × Fin m}
    (hx : x' = x ∨ x' = pairB b m x ∨ x' = pairA a m x ∨ x' = pairB b m (pairA a m x))
    (hl : circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x)) :
    circleSetoid (edge α a b t m) (pairA a m) x' (pairB b m x') := by
  have hA : ∀ y, circleSetoid (edge α a b t m) (pairA a m) y (pairA a m y) := fun y =>
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have h1 : circleSetoid (edge α a b t m) (pairA a m) (pairA a m x) (pairB b m (pairA a m x)) := by
    rw [← pairA_pairB h]
    exact Setoid.trans' _ (Setoid.symm' _ (hA x)) (Setoid.trans' _ hl (hA _))
  rcases hx with rfl | rfl | rfl | rfl
  · exact hl
  · rw [pairB_pairB h]
    exact Setoid.symm' _ hl
  · exact h1
  · rw [pairB_pairB h]
    exact Setoid.symm' _ h1

include h ho_α ho_a ho_b hcr in
/-- **The loops of the cable of a planar diagram split simultaneously.** Let the base diagram
have genus zero and let `m ≥ 2`.  If every crossing of the set `S` is a loop of the smoothing `a`
of the cable, then smoothing the crossings of `S` by `b` and all others by `a` gives `|S|` closed
curves more than smoothing all crossings by `a`. -/
theorem numCircles_loops [Finite H] (hm : 2 ≤ m)
    (hg : 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) =
      Nat.card H + 8 * Nat.card (Quotient (connSetoid α a b)))
    (hC : 4 * Fintype.card C = Nat.card H * (m * m)) (S : Finset C)
    (hS : ∀ y ∈ S, ∃ x, cr x = y ∧
      circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x)) :
    numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr S) =
      numCircles (edge α a b t m) (pairA a m) + S.card := by
  obtain ⟨U, hmem, hU⟩ := exists_genus_zero_state h m ho_α ho_a ho_b hcr (by omega) hg hC
  have h0 : statePairing (pairB b m) (pairA a m) cr ∅ = pairA a m := statePairing_empty
  have hloop : ∀ x, cr x ∈ S → circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x) := by
    intro x hx
    obtain ⟨x₀, hx₀, hl⟩ := hS _ hx
    exact circleSetoid_pairB_of_fibre h m (hcr.fibre x₀ x hx₀.symm) hl
  refine hcr.numCircles_of_loops U hU S ?_ ?_
  · intro y hy
    obtain ⟨x, rfl, hl⟩ := hS y hy
    have hle := Setoid.card_quotient_le_of_le
      (hcr.circleSetoid_insert_le (T := ∅) rfl (Finset.notMem_empty _) (by rw [h0]; exact hl))
    have hne := hcr.numCircles_insert_ne U hU ∅ (Finset.notMem_empty (cr x))
    have hup := hcr.numCircles_insert_le ∅ (cr x)
    have e : statePairing (pairB b m) (pairA a m) cr (insert (cr x) ∅) =
        statePairing (pairB b m) (pairA a m) cr {cr x} := rfl
    rw [e, h0] at hle hne hup
    unfold numCircles at hne hup ⊢
    omega
  · intro x x' hx hx' hc
    rw [hmem, hmem]
    have hl := hloop x hx
    have hl' := hloop x' hx'
    obtain ⟨d, r, s⟩ := x
    obtain ⟨d', r', s'⟩ := x'
    have hrs : (r : ℕ) + s + 1 = m := by
      rcases lt_trichotomy ((r : ℕ) + s + 1) m with hlt | heq | hgt
      · exact absurd hl (not_circleSetoid_pairB_of_lt h m d r s hlt)
      · exact heq
      · exact absurd hl (not_circleSetoid_pairB_of_gt h m d r s hgt)
    have hrs' : (r' : ℕ) + s' + 1 = m := by
      rcases lt_trichotomy ((r' : ℕ) + s' + 1) m with hlt | heq | hgt
      · exact absurd hl' (not_circleSetoid_pairB_of_lt h m d' r' s' hlt)
      · exact heq
      · exact absurd hl' (not_circleSetoid_pairB_of_gt h m d' r' s' hgt)
    rw [xor_oE_eq_of_antidiagonal h m ho_α ho_a hm d d' r s r' s' hrs hrs' hc]

end Crossings

include h ho_α ho_a in
/-- **A loop of the base diagram gives loops of the cable.** If the two `a`-arcs at the crossing
of `d` lie on one closed curve of the base diagram, which carries a two-colouring reversed by the
arcs and the smoothings, then for `m ≥ 2` the crossings on the antidiagonal of the grid at `d`
are loops of the cable. -/
theorem circleSetoid_pairB_of_base (hm : 2 ≤ m) (ho_b : ∀ d, o (b d) = !o d) (d : H)
    (r s : Fin m) (hrs : (r : ℕ) + s + 1 = m) (hl : circleSetoid α a d (b d)) :
    circleSetoid (edge α a b t m) (pairA a m) (d, r, s) (pairB b m (d, r, s)) := by
  rw [circleSetoid_pairB_iff h m hm d r s hrs]
  have ho : ∀ e, o (baseStepPerm h e) = o e := by
    intro e
    rw [baseStepPerm_apply, ho_a, ho_α, Bool.not_not]
  rcases (base_circleSetoid_iff h d (b d)).mp hl with h1 | h1
  · exfalso
    have e := CombinatorialMapB.eq_of_sameCycle ho h1
    rw [ho_b] at e
    cases hd : o d <;> simp [hd] at e
  · exact h1

section Count

variable {C : Type*} [Fintype C] [DecidableEq C] {cr : H × Fin m × Fin m → C}
  (hcr : IsSmoothingPair (edge α a b t m) (pairB b m) (pairA a m) cr)

include h ho_α ho_a ho_b hcr in
/-- **A loop of a planar base diagram splits a curve in every extreme state of the cable.** Let
the base diagram have genus zero, let `m ≥ 2`, and let the two `a`-arcs at the crossing of `d` lie
on one closed curve of the base diagram.  If the state of the cable that smooths the crossings of
`S` by `b` has `|S|` closed curves more than the smoothing by `a`, and `S` does not contain the
crossing `y` at a dart on the antidiagonal of the grid at `d`, then smoothing `y` by `b` as well
gives one more closed curve. -/
theorem numCircles_insert_of_base_loop [Finite H] (hm : 2 ≤ m)
    (hg : 4 * Nat.card (Quotient (Perm.SameCycle.setoid (baseFacePerm h))) =
      Nat.card H + 8 * Nat.card (Quotient (connSetoid α a b)))
    (hC : 4 * Fintype.card C = Nat.card H * (m * m)) (d : H) (hl : circleSetoid α a d (b d))
    (r s : Fin m) (hrs : (r : ℕ) + s + 1 = m) (S : Finset C) (hy : cr (d, r, s) ∉ S)
    (hS : numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr S) =
      numCircles (edge α a b t m) (pairA a m) + S.card) :
    numCircles (edge α a b t m)
        (statePairing (pairB b m) (pairA a m) cr (insert (cr (d, r, s)) S)) =
      numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr S) + 1 := by
  have h0 : statePairing (pairB b m) (pairA a m) cr ∅ = pairA a m := statePairing_empty
  have hadd : ∀ T U : Finset C,
      numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr (T ∪ U)) ≤
        numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr T) + U.card := by
    intro T U
    induction U using Finset.induction_on with
    | empty => simp
    | insert x U hx ih =>
      rw [Finset.union_insert, Finset.card_insert_of_notMem hx]
      have := hcr.numCircles_insert_le (T ∪ U) x
      omega
  have hloop : ∀ y ∈ insert (cr (d, r, s)) S, ∃ x, cr x = y ∧
      circleSetoid (edge α a b t m) (pairA a m) x (pairB b m x) := by
    intro y hy'
    rcases Finset.mem_insert.mp hy' with rfl | hyS
    · exact ⟨(d, r, s), rfl, circleSetoid_pairB_of_base h m ho_α ho_a hm ho_b d r s hrs hl⟩
    · have h1 := hadd {y} (S.erase y)
      have e1 : {y} ∪ S.erase y = S := by
        rw [← Finset.insert_eq, Finset.insert_erase hyS]
      have e2 : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hyS
      rw [e1] at h1
      have h2 : numCircles (edge α a b t m) (pairA a m) + 1 ≤
          numCircles (edge α a b t m) (statePairing (pairB b m) (pairA a m) cr {y}) := by
        omega
      have e : statePairing (pairB b m) (pairA a m) cr (insert y ∅) =
          statePairing (pairB b m) (pairA a m) cr {y} := rfl
      by_cases hex : ∃ x, cr x = y
      · obtain ⟨x, hx⟩ := hex
        refine ⟨x, hx, ?_⟩
        by_contra hne
        have h3 := (hcr.switch (T := ∅) (Finset.notMem_empty y) hx).2.2
          (by rw [h0]; exact hne)
        rw [e, h0] at h3
        omega
      · exfalso
        have e' : statePairing (pairB b m) (pairA a m) cr (insert y ∅) =
            statePairing (pairB b m) (pairA a m) cr ∅ :=
          statePairing_insert_of_forall_ne fun x hx => hex ⟨x, hx⟩
        rw [← e, e', h0] at h2
        omega
  have key := numCircles_loops h m ho_α ho_a ho_b hcr hm hg hC (insert (cr (d, r, s)) S) hloop
  rw [key, hS, Finset.card_insert_of_notMem hy]
  omega

end Count

end Cable

end StateCircles
