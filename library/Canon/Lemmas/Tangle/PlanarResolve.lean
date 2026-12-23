/-
The resolutions of a planar tangle code pair the end points without crossings.
-/
import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Tangle.EndTurn
import Canon.Lemmas.Tangle.Pieces
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# Resolutions of planar tangle codes

A code `D : TangleB.RawPD a b` is planar (`TangleB.RawPD.IsPlanar`) when the diagram drawn on the
sphere, with the outside of the strip contracted to a vertex, satisfies Euler's formula.  This file
shows that the curves of every resolution of a planar code join the end points in pairs without
crossing: `TangleB.RawPD.IsPlanar.isDiagram_partner`.  Hence every resolution contributes to the
bracket of a planar code.

The proof is a discrete form of the Jordan curve theorem.  On a planar code the darts have a
checkerboard colouring, and every flow is the difference of a function on the faces.  The flow
along the curve of the resolution through an end point `x` has a potential which is constant
along every other curve of the resolution, and which jumps by one between the two sides of the
curve on the boundary of the strip.  A curve whose two end points are separated on the boundary
by exactly one of the two end points of the first curve would have to cross it.

## Main results

* `TangleB.RawPD.sameCycle_walkPerm_inr_iff`: two different end points lie on one curve of a
  resolution exactly when they are partners.
* `TangleB.RawPD.isDiagram_partner_of_euler`, `TangleB.RawPD.IsPlanar.isDiagram_partner`: the
  pairing of the end points by a resolution of a code that satisfies Euler's formula, so of a planar
  code, is crossingless.
-/

open Equiv

/-- If `f * g * f = g`, the permutation `g` maps cycles of `f` to cycles of `f`. -/
theorem Equiv.Perm.sameCycle_apply_apply_of_mul_mul_eq {α : Type*} {f g : Perm α}
    (h : f * g * f = g) {x y : α} : f.SameCycle (g x) (g y) ↔ f.SameCycle x y := by
  have h1 : g * f * g⁻¹ = f⁻¹ := by
    calc g * f * g⁻¹ = f⁻¹ * (f * g * f) * g⁻¹ := by group
      _ = f⁻¹ := by rw [h]; group
  have h2 := Perm.sameCycle_conj (f := f) (g := g) (x := g x) (y := g y)
  rw [h1, Perm.sameCycle_inv] at h2
  simpa using h2

/-- A cycle of an involution consists of a point and its image. -/
theorem Equiv.Perm.SameCycle.eq_or_eq_of_involutive {α : Type*} [Finite α] {ρ : Perm α}
    (hρ : ∀ x, ρ (ρ x) = x) {p q : α} (h : ρ.SameCycle p q) : q = p ∨ q = ρ p := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  induction i with
  | zero => exact Or.inl (Eq.refl _)
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih ⟨i, Eq.refl _⟩ with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, hρ])

/-- The rotation of `Fin n` moves every point but the first one down by one. -/
theorem finRotate_symm_apply_succ {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (finRotate n).symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  cases n with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega)).symm

/-- Along a walk down the points `j, j - 1, …, i` of `Fin n` a function changes by the sum of a
second function; if the latter vanishes on the way, the two values agree. -/
theorem Fin.eq_of_forall_step {n : ℕ} (P Z : Fin n → ℚ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n), P ⟨k, by omega⟩ = P ⟨k + 1, hk⟩ - Z ⟨k + 1, hk⟩)
    (i j : Fin n) (hij : i ≤ j) (hZ : ∀ k : Fin n, i < k → k ≤ j → Z k = 0) : P i = P j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (j : ℕ) = i + m := ⟨j - i, by have := Fin.le_def.1 hij; omega⟩
  induction m generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ m ih =>
    have hj : (i : ℕ) + m + 1 < n := by have := j.2; omega
    have hje : j = ⟨(i : ℕ) + m + 1, hj⟩ := Fin.ext (by rw [hm]; rfl)
    have h1 := hstep ((i : ℕ) + m) hj
    have h2 : Z ⟨(i : ℕ) + m + 1, hj⟩ = 0 :=
      hZ _ (Fin.lt_def.2 (by simp)) (by rw [hje])
    rw [h2, sub_zero] at h1
    rw [hje, ← h1]
    refine ih ⟨(i : ℕ) + m, by omega⟩ (Fin.le_def.2 (by simp)) (fun k hk hk' => ?_) rfl
    exact hZ k hk (Fin.le_def.2 (by have := Fin.le_def.1 hk'; simp at this; rw [hm]; omega))

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-! ### The curves of a resolution as cycles of a permutation -/

/-- The permutation of the darts that follows the arc of the diagram at a dart and then, at a
crossing, the arc of the resolution `s`; an end point reached along an arc is kept. -/
def walkPerm (s : D.State) : Perm D.Dart :=
  Perm.sumCongr (D.smoothPerm s) 1 * D.edgePerm

/-- A walk along an arc that ends at a crossing continues along the arc of the resolution. -/
theorem walkPerm_of_edge_inl (s : D.State) {d : D.Dart} {x : D.Crossing × ZMod 4}
    (h : D.edge d = Sum.inl x) : D.walkPerm s d = Sum.inl (D.smooth s x) := by
  change Perm.sumCongr (D.smoothPerm s) 1 (D.edge d) = _
  rw [h]
  rfl

/-- A walk along an arc that ends at an end point stops there. -/
theorem walkPerm_of_edge_inr (s : D.State) {d : D.Dart} {p : Fin a ⊕ Fin b}
    (h : D.edge d = Sum.inr p) : D.walkPerm s d = Sum.inr p := by
  change Perm.sumCongr (D.smoothPerm s) 1 (D.edge d) = _
  rw [h]
  rfl

/-- The arcs of the diagram reverse the walk along the curves of a resolution. -/
theorem walkPerm_mul_edgePerm_mul_walkPerm (s : D.State) :
    D.walkPerm s * D.edgePerm * D.walkPerm s = D.edgePerm := by
  ext d
  change Perm.sumCongr (D.smoothPerm s) 1 (D.edge (D.edge
    (Perm.sumCongr (D.smoothPerm s) 1 (D.edge d)))) = D.edge d
  rw [D.edge_edge]
  rcases D.edge d with x | p
  · exact congrArg Sum.inl (D.smooth_involutive s x)
  · rfl

/-- The arcs of the resolution reverse the walk along its curves. -/
theorem walkPerm_mul_sumCongr_mul_walkPerm (s : D.State) :
    D.walkPerm s * Perm.sumCongr (D.smoothPerm s) 1 * D.walkPerm s =
      Perm.sumCongr (D.smoothPerm s) 1 := by
  ext d
  change Perm.sumCongr (D.smoothPerm s) 1 (D.edge (Perm.sumCongr (D.smoothPerm s) 1
    (Perm.sumCongr (D.smoothPerm s) 1 (D.edge d)))) = Perm.sumCongr (D.smoothPerm s) 1 d
  have h : ∀ e : D.Dart, Perm.sumCongr (D.smoothPerm s) 1
      (Perm.sumCongr (D.smoothPerm s) 1 e) = e := by
    rintro (x | p)
    · exact congrArg Sum.inl (D.smooth_involutive s x)
    · rfl
  rw [h, D.edge_edge]

/-- The arcs of the diagram map the cycles of the walk to cycles of the walk. -/
theorem sameCycle_walkPerm_edge_iff (s : D.State) (x y : D.Dart) :
    (D.walkPerm s).SameCycle (D.edge x) (D.edge y) ↔ (D.walkPerm s).SameCycle x y :=
  Perm.sameCycle_apply_apply_of_mul_mul_eq (g := D.edgePerm)
    (D.walkPerm_mul_edgePerm_mul_walkPerm s)

/-- The arcs of the resolution map the cycles of the walk to cycles of the walk. -/
theorem sameCycle_walkPerm_smooth_iff (s : D.State) (x y : D.Dart) :
    (D.walkPerm s).SameCycle (Sum.map (D.smooth s) id x) (Sum.map (D.smooth s) id y) ↔
      (D.walkPerm s).SameCycle x y :=
  Perm.sameCycle_apply_apply_of_mul_mul_eq (g := Perm.sumCongr (D.smoothPerm s) 1)
    (D.walkPerm_mul_sumCongr_mul_walkPerm s)

/-- **The end points of a curve of a resolution.**  Two different end points lie on one cycle of
the walk exactly when they are partners. -/
theorem sameCycle_walkPerm_inr_iff (s : D.State) {p q : Fin a ⊕ Fin b} (hpq : p ≠ q) :
    (D.walkPerm s).SameCycle (Sum.inr p) (Sum.inr q) ↔ q = D.partner s p := by
  classical
  have h1 := D.two_mul_numCircles_add_numCycles s 1
  have h2 := D.two_mul_numCircles_add_numCycles s (swap p q)
  have e : Perm.sumCongr (D.smoothPerm s) (swap p q) * D.edgePerm =
      swap (Sum.inr p) (Sum.inr q) * D.walkPerm s := by
    unfold walkPerm
    rw [← mul_assoc, ← Perm.sumCongr_refl_swap (α := D.Crossing × ZMod 4)]
    change _ = Perm.sumCongr (1 : Perm (D.Crossing × ZMod 4)) (swap p q) *
      Perm.sumCongr (D.smoothPerm s) 1 * D.edgePerm
    rw [Perm.sumCongr_mul, one_mul, mul_one]
  have hpq' : (Sum.inr p : D.Dart) ≠ Sum.inr q := fun h => hpq (Sum.inr_injective h)
  rw [e] at h2
  rw [one_mul] at h1
  change _ = 2 * D.loops + Diagram.numCycles (D.walkPerm s) at h1
  rw [Diagram.numCycles_eq_natCard, Diagram.numCycles_eq_natCard] at h1 h2
  constructor
  · intro h
    have h3 := Perm.card_cycles_swap_mul_of_sameCycle (D.walkPerm s) h hpq'
    by_contra hq
    have h4 : ¬ (D.partnerPerm s).SameCycle p q := by
      intro hs
      rcases hs.eq_or_eq_of_involutive (D.partner_partner s) with h | h
      · exact hpq h.symm
      · exact hq h
    have h5 := Perm.card_cycles_swap_mul_of_not_sameCycle (D.partnerPerm s) h4
    omega
  · intro h
    have h4 : (D.partnerPerm s).SameCycle p q := ⟨1, by rw [h]; rfl⟩
    have h5 := Perm.card_cycles_swap_mul_of_sameCycle (D.partnerPerm s) h4 hpq
    by_contra hn
    have h3 := Perm.card_cycles_swap_mul_of_not_sameCycle (D.walkPerm s) hn
    omega

/-! ### The checkerboard colouring of a planar code -/

/-- The place of an end point on the boundary is its position among the boundary points of a
Temperley–Lieb diagram. -/
theorem val_boundaryEquiv (p : Fin a ⊕ Fin b) :
    ((boundaryEquiv a b p : Fin (a + b)) : ℕ) = TemperleyLiebB.boundaryPos p := by
  rcases p with i | j
  · rfl
  · change a + (Fin.rev j : ℕ) = a + (b - 1 - j)
    rw [Fin.val_rev]
    omega

/-- **Checkerboard colouring.**  The darts of a code that satisfies Euler's formula have a
two-colouring that is constant around every face and takes different values at the two ends of
every arc. -/
theorem exists_checkerboard_of_euler {D : RawPD a b}
    (hE : CombinatorialMapB.numOrbits ({D.rotPerm} : Set (Perm D.Dart)) +
        CombinatorialMapB.numOrbits ({D.rotPerm * D.edgePerm} : Set (Perm D.Dart)) =
      CombinatorialMapB.numOrbits ({D.edgePerm} : Set (Perm D.Dart)) +
        2 * CombinatorialMapB.numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart))) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.rotPerm (D.edge d)) = χ d) ∧ ∀ d, χ (D.edge d) = !χ d := by
  classical
  refine CombinatorialMapB.exists_checkerboard D.rotPerm D.edgePerm
    (Perm.sumCongr (D.smoothPerm fun _ => false) (D.partnerPerm fun _ => false))
    D.edge_edge D.edge_ne ?_ ?_ ?_ hE
  · rintro (x | p)
    · exact congrArg Sum.inl (D.smooth_involutive _ x)
    · exact congrArg Sum.inr (D.partner_partner _ p)
  · rintro (x | p) h
    · exact D.smooth_ne_self (fun _ => false) x (Sum.inl_injective h)
    · exact D.partner_ne (fun _ => false) p (Sum.inr_injective h)
  · rintro (x | p)
    · change D.rotPerm.SameCycle (Sum.inl x) (Sum.inl (D.smooth (fun _ => false) x))
      unfold smooth
      split
      · exact ⟨1, by rw [zpow_one, rotPerm_apply_inl]⟩
      · refine Perm.SameCycle.symm ⟨1, ?_⟩
        rw [zpow_one, rotPerm_apply_inl]
        simp
    · exact D.sameCycle_rotPerm_inr _ _

/-- **Checkerboard colouring of a planar code.**  The darts of a planar code have a
two-colouring that is constant around every face and takes different values at the two ends of
every arc. -/
theorem IsPlanar.exists_checkerboard {D : RawPD a b} (hD : D.IsPlanar) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.rotPerm (D.edge d)) = χ d) ∧ ∀ d, χ (D.edge d) = !χ d :=
  exists_checkerboard_of_euler hD.euler

variable {D}

/-- A checkerboard colouring changes at every turn about a vertex. -/
theorem checkerboard_rotPerm {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rotPerm (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) : χ (D.rotPerm d) = !χ d := by
  have h := h1 (D.edge d)
  rw [D.edge_edge] at h
  rw [h, h2]

/-- A checkerboard colouring takes different values at the two ends of every arc of a
resolution. -/
theorem checkerboard_smooth {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rotPerm (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (x : D.Crossing × ZMod 4) :
    χ (Sum.inl (D.smooth s x)) = !χ (Sum.inl x) := by
  unfold smooth
  split
  · rw [← rotPerm_apply_inl, checkerboard_rotPerm h1 h2]
  · have h := checkerboard_rotPerm h1 h2 (Sum.inl (x.1, x.2 - 1))
    rw [rotPerm_apply_inl] at h
    simp only [sub_add_cancel] at h
    rw [h, Bool.not_not]

/-- A checkerboard colouring takes different values at the two end points of every curve of a
resolution. -/
theorem checkerboard_partner {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rotPerm (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (p : Fin a ⊕ Fin b) :
    χ (Sum.inr (D.partner s p)) = !χ (Sum.inr p) := by
  classical
  have hne : p ≠ D.partner s p := fun h => D.partner_ne s p h.symm
  obtain ⟨i, hi⟩ := ((D.sameCycle_walkPerm_inr_iff s hne).2 rfl).exists_nat_pow_eq
  have hex : ∃ n, 0 < n ∧ ∃ q, (D.walkPerm s ^ n) (Sum.inr p) = Sum.inr q := by
    refine ⟨i, Nat.pos_of_ne_zero fun h0 => ?_, _, hi⟩
    rw [h0, pow_zero] at hi
    exact hne (Sum.inr_injective hi)
  have hmin := fun m => Nat.find_min hex (m := m)
  obtain ⟨hpos, q, hq⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hcol : ∀ j, j < n → χ ((D.walkPerm s ^ j) (Sum.inr p)) = χ (Sum.inr p) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply]
      rcases h : D.edge ((D.walkPerm s ^ j) (Sum.inr p)) with y | q'
      · rw [D.walkPerm_of_edge_inl s h, checkerboard_smooth h1 h2, ← h, h2, Bool.not_not]
        exact ih (by omega)
      · exfalso
        refine hmin (j + 1) hj ⟨by omega, q', ?_⟩
        rw [pow_succ', Perm.mul_apply]
        exact D.walkPerm_of_edge_inr s h
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm, pow_succ', Perm.mul_apply] at hq
  have hχ : χ (Sum.inr q) = !χ (Sum.inr p) := by
    rcases h : D.edge ((D.walkPerm s ^ m) (Sum.inr p)) with y | q'
    · rw [D.walkPerm_of_edge_inl s h] at hq
      cases hq
    · rw [D.walkPerm_of_edge_inr s h] at hq
      rw [← hq, ← h, h2, hcol m (by omega)]
  have hqp : p ≠ q := by
    rintro rfl
    cases hc : χ (Sum.inr p) <;> rw [hc] at hχ <;> cases hχ
  have hsame : (D.walkPerm s).SameCycle (Sum.inr p) (Sum.inr q) :=
    ⟨(m + 1 : ℕ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact hq⟩
  rw [← (D.sameCycle_walkPerm_inr_iff s hqp).1 hsame]
  exact hχ

/-! ### The discrete Jordan curve argument -/

/-- The end points on the cycle of the walk through the end point `x` are `x` and its partner. -/
theorem sameCycle_walkPerm_inr_iff' (s : D.State) (x p : Fin a ⊕ Fin b) :
    (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr p) ↔ p = x ∨ p = D.partner s x := by
  by_cases h : x = p
  · subst h
    exact ⟨fun _ => Or.inl rfl, fun _ => Perm.SameCycle.refl _ _⟩
  · rw [D.sameCycle_walkPerm_inr_iff s h]
    exact ⟨Or.inr, fun h' => h'.resolve_left fun h'' => h h''.symm⟩

/-- The cycle of the walk through an end point is closed under the arcs of the diagram. -/
theorem sameCycle_walkPerm_inr_edge_iff (s : D.State) (x : Fin a ⊕ Fin b) (d : D.Dart) :
    (D.walkPerm s).SameCycle (Sum.inr x) (D.edge d) ↔ (D.walkPerm s).SameCycle (Sum.inr x) d := by
  have hA : (D.walkPerm s).SameCycle (Sum.inr x) (D.edge (Sum.inr x)) := by
    have h := (D.sameCycle_walkPerm_smooth_iff s (Sum.inr x) (D.walkPerm s (Sum.inr x))).2
      (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    have h' : Sum.map (D.smooth s) id (D.walkPerm s (Sum.inr x)) = D.edge (Sum.inr x) := by
      rcases h'' : D.edge (Sum.inr x) with y | q
      · rw [D.walkPerm_of_edge_inl s h'']
        exact congrArg Sum.inl (D.smooth_involutive s y)
      · rw [D.walkPerm_of_edge_inr s h'']
        rfl
    rwa [h'] at h
  rw [← D.sameCycle_walkPerm_edge_iff s (Sum.inr x) d]
  exact ⟨fun h => hA.symm.trans h, fun h => hA.trans h⟩

/-- **The curves of a resolution do not cross.**  In a code that satisfies Euler's formula, the
curves of every resolution pair the end points without crossing: no two pairs interlace along the
boundary of the strip. -/
theorem isDiagram_partner_of_euler
    (hE : CombinatorialMapB.numOrbits ({D.rotPerm} : Set (Perm D.Dart)) +
        CombinatorialMapB.numOrbits ({D.rotPerm * D.edgePerm} : Set (Perm D.Dart)) =
      CombinatorialMapB.numOrbits ({D.edgePerm} : Set (Perm D.Dart)) +
        2 * CombinatorialMapB.numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)))
    (s : D.State) :
    TemperleyLiebB.IsDiagram (D.partner s) := by
  classical
  refine ⟨D.partner_partner s, D.partner_ne s, ?_⟩
  intro x y hxy hyx hxx
  obtain ⟨χ, hχ1, hχ2⟩ := exists_checkerboard_of_euler hE
  -- the flow along the curve through `x`
  set z : D.Dart → ℚ := fun d =>
    if (D.walkPerm s).SameCycle (Sum.inr x) d then (if χ d then 1 else -1) else 0 with hz
  have hmemE := D.sameCycle_walkPerm_inr_edge_iff s x
  have hmemS : ∀ w : D.Crossing × ZMod 4, (D.walkPerm s).SameCycle (Sum.inr x)
      (Sum.inl (D.smooth s w)) ↔ (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inl w) :=
    fun w => D.sameCycle_walkPerm_smooth_iff s (Sum.inr x) (Sum.inl w)
  have hmemP := D.sameCycle_walkPerm_inr_iff' s x
  have hzE : ∀ d, z (D.edge d) = -z d := by
    intro d
    simp only [hz, hmemE d, hχ2 d]
    split_ifs <;> simp_all
  have hzS : ∀ w : D.Crossing × ZMod 4, z (Sum.inl (D.smooth s w)) = -z (Sum.inl w) := by
    intro w
    simp only [hz, hmemS w, checkerboard_smooth hχ1 hχ2 s w]
    split_ifs <;> simp_all
  have hzP : ∀ p : Fin a ⊕ Fin b, z (Sum.inr (D.partner s p)) = -z (Sum.inr p) := by
    intro p
    have hiff : (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr (D.partner s p)) ↔
        (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr p) := by
      rw [hmemP, hmemP]
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [← h, D.partner_partner])
        · exact Or.inl (by rw [← D.partner_partner s p, h, D.partner_partner])
      · rintro (h | h)
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, D.partner_partner])
    simp only [hz, hiff, checkerboard_partner hχ1 hχ2 s p]
    split_ifs <;> simp_all
  -- the flow is a cycle
  have hcycle : ∀ u : D.Dart → ℚ, (∀ d, u (D.rotPerm d) = u d) → ∑ d, u d * z d = 0 := by
    intro u hu
    rw [Fintype.sum_sum_type]
    have h1 : ∑ w : D.Crossing × ZMod 4, u (Sum.inl w) * z (Sum.inl w) = 0 := by
      refine Finset.sum_involution (fun w _ => D.smooth s w) ?_ ?_ ?_ ?_
      · intro w _
        have hu' : u (Sum.inl (D.smooth s w)) = u (Sum.inl w) := by
          unfold smooth
          split
          · rw [← rotPerm_apply_inl, hu]
          · have h := hu (Sum.inl (w.1, w.2 - 1))
            rw [rotPerm_apply_inl] at h
            simp only [sub_add_cancel] at h
            exact h.symm
        rw [hu', hzS]
        ring
      · intro w _ _
        exact D.smooth_ne_self s w
      · intro w _
        exact Finset.mem_univ _
      · intro w _
        exact D.smooth_involutive s w
    have h2 : ∑ p : Fin a ⊕ Fin b, u (Sum.inr p) * z (Sum.inr p) = 0 := by
      refine Finset.sum_involution (fun p _ => D.partner s p) ?_ ?_ ?_ ?_
      · intro p _
        rw [(D.sameCycle_rotPerm_inr (D.partner s p) p).apply_eq_of_invariant hu, hzP]
        ring
      · intro p _ _
        exact D.partner_ne s p
      · intro p _
        exact Finset.mem_univ _
      · intro p _
        exact D.partner_partner s p
    rw [h1, h2, add_zero]
  obtain ⟨g, hg1, hg2⟩ := CombinatorialMapB.exists_face_potential D.rotPerm D.edgePerm
    D.edge_edge D.edge_ne hE z hzE hcycle
  have hg1' : ∀ d, g (D.rotPerm (D.edge d)) = g d := hg1
  have hg2' : ∀ d, z d = g d - g (D.edge d) := hg2
  -- the potential changes by the flow at a turn about a vertex
  have hrot : ∀ e, g (D.rotPerm e) = g e - z e := by
    intro e
    have h := hg1' (D.edge e)
    rw [D.edge_edge] at h
    rw [h, hg2' e]
    exact eq_sub_iff_add_eq.2 (add_sub_cancel _ _)
  -- the potential is constant along the walk away from the curve through `x`
  have hwalk : ∀ d, ¬ (D.walkPerm s).SameCycle (Sum.inr x) d → g (D.walkPerm s d) = g d := by
    intro d hd
    have hzd : z d = 0 := by simp only [hz, if_neg hd]
    have hd' : ¬ (D.walkPerm s).SameCycle (Sum.inr x) (D.walkPerm s d) :=
      fun h => hd (Perm.sameCycle_apply_right.1 h)
    have hzd' : z (D.walkPerm s d) = 0 := by simp only [hz, if_neg hd']
    have hge : g (D.edge d) = g d := by
      have h := hg2' d
      rw [hzd] at h
      exact le_antisymm (sub_nonneg.1 h.le) (sub_nonpos.1 h.ge)
    rcases h : D.edge d with w | q
    · rw [D.walkPerm_of_edge_inl s h] at hzd' ⊢
      rw [h] at hge
      unfold smooth at hzd' ⊢
      split at hzd' <;> rename_i hsm
      · rw [if_pos hsm, ← rotPerm_apply_inl, ← h, hg1']
      · rw [if_neg hsm]
        have h3 := hrot (Sum.inl (w.1, w.2 - 1))
        rw [rotPerm_apply_inl] at h3
        simp only [sub_add_cancel] at h3
        rw [hzd', sub_zero] at h3
        rw [← h3, hge]
    · rw [D.walkPerm_of_edge_inr s h, ← h, hge]
  have hwalkpow : ∀ (y' : Fin a ⊕ Fin b), ¬ (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr y') →
      ∀ n : ℕ, g ((D.walkPerm s ^ n) (Sum.inr y')) = g (Sum.inr y') := by
    intro y' hy' n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, hwalk _ fun h => hy' ?_, ih]
      exact h.trans (Perm.SameCycle.symm ⟨n, rfl⟩)
  -- positions on the boundary
  have hpos := val_boundaryEquiv (a := a) (b := b)
  have hyA : ¬ (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr y) := by
    rw [hmemP]
    rintro (h | h)
    · rw [h] at hxy
      exact lt_irrefl _ hxy
    · rw [h] at hyx
      exact lt_irrefl _ hyx
  have hgy : g (Sum.inr (D.partner s y)) = g (Sum.inr y) := by
    have hne : y ≠ D.partner s y := fun h => D.partner_ne s y h.symm
    obtain ⟨n, hn⟩ := ((D.sameCycle_walkPerm_inr_iff s hne).2 rfl).exists_nat_pow_eq
    rw [← hn, hwalkpow y hyA n]
  -- the walk along the boundary
  set P : Fin (a + b) → ℚ := fun i => g (Sum.inr ((boundaryEquiv a b).symm i)) with hP
  set Z : Fin (a + b) → ℚ := fun i => z (Sum.inr ((boundaryEquiv a b).symm i)) with hZ
  have hstep : ∀ (k : ℕ) (hk : k + 1 < a + b),
      P ⟨k, by omega⟩ = P ⟨k + 1, hk⟩ - Z ⟨k + 1, hk⟩ := by
    intro k hk
    have h := hrot (Sum.inr ((boundaryEquiv a b).symm ⟨k + 1, hk⟩))
    rw [rotPerm_apply_inr, Equiv.apply_symm_apply, finRotate_symm_apply_succ k hk] at h
    exact h
  have hZ0 : ∀ k : Fin (a + b), (k : ℕ) ≠ TemperleyLiebB.boundaryPos x →
      (k : ℕ) ≠ TemperleyLiebB.boundaryPos (D.partner s x) → Z k = 0 := by
    intro k h1 h2
    have hk : ¬ (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr ((boundaryEquiv a b).symm k)) := by
      rw [hmemP]
      rintro (h | h)
      · exact h1 (by rw [← hpos, ← h, Equiv.apply_symm_apply])
      · exact h2 (by rw [← hpos, ← h, Equiv.apply_symm_apply])
    simp only [hZ, hz, if_neg hk]
  have hlt : TemperleyLiebB.boundaryPos (D.partner s x) < a + b := by
    rw [← hpos]
    exact (boundaryEquiv a b (D.partner s x)).2
  obtain ⟨m, hm⟩ : ∃ m, TemperleyLiebB.boundaryPos (D.partner s x) = m + 1 :=
    ⟨TemperleyLiebB.boundaryPos (D.partner s x) - 1, by omega⟩
  have hm' : m + 1 < a + b := by omega
  have e1 : P (boundaryEquiv a b y) = P ⟨m, by omega⟩ := by
    refine Fin.eq_of_forall_step P Z hstep _ _ (Fin.le_def.2 ?_) fun k hk hk' => hZ0 k ?_ ?_
    · rw [hpos]
      change TemperleyLiebB.boundaryPos y ≤ m
      omega
    · have := Fin.lt_def.1 hk
      rw [hpos] at this
      omega
    · have := Fin.le_def.1 hk'
      change (k : ℕ) ≤ m at this
      omega
  have e2 : P ⟨m, by omega⟩ = P ⟨m + 1, hm'⟩ - Z ⟨m + 1, hm'⟩ := hstep m hm'
  have e3 : P ⟨m + 1, hm'⟩ = P (boundaryEquiv a b (D.partner s y)) := by
    refine Fin.eq_of_forall_step P Z hstep _ _ (Fin.le_def.2 ?_) fun k hk hk' => hZ0 k ?_ ?_
    · rw [hpos]
      change m + 1 ≤ TemperleyLiebB.boundaryPos (D.partner s y)
      omega
    · have := Fin.lt_def.1 hk
      change m + 1 < (k : ℕ) at this
      omega
    · have := Fin.lt_def.1 hk
      change m + 1 < (k : ℕ) at this
      omega
  have e4 : (⟨m + 1, hm'⟩ : Fin (a + b)) = boundaryEquiv a b (D.partner s x) :=
    Fin.ext (by rw [hpos, hm])
  have hPy : P (boundaryEquiv a b y) = g (Sum.inr y) := by
    simp only [hP, Equiv.symm_apply_apply]
  have hPy' : P (boundaryEquiv a b (D.partner s y)) = g (Sum.inr (D.partner s y)) := by
    simp only [hP, Equiv.symm_apply_apply]
  have hZx : Z (boundaryEquiv a b (D.partner s x)) ≠ 0 := by
    have hmem : (D.walkPerm s).SameCycle (Sum.inr x) (Sum.inr (D.partner s x)) :=
      (hmemP _).2 (Or.inr rfl)
    simp only [hZ, hz, Equiv.symm_apply_apply, if_pos hmem]
    split_ifs <;> norm_num
  apply hZx
  rw [← e4]
  have := e1.trans e2
  rw [e3, hPy, hPy', hgy] at this
  linarith

/-- **The curves of a resolution of a planar code do not cross.**  The curves of every
resolution of a planar code pair the end points without crossing. -/
theorem IsPlanar.isDiagram_partner (hD : D.IsPlanar) (s : D.State) :
    TemperleyLiebB.IsDiagram (D.partner s) :=
  isDiagram_partner_of_euler hD.euler s

end RawPD

end TangleB
