/-
Least developing coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided
import Canon.Lemmas.NormalSurfaces.Haken.Normalise
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# Least developing coordinates

Of all states that develop and are no union of spheres one has least weight and is closed and
open.  Its coordinates have at most as many flags as any such state has crossings, fewer when
that state is not closed or not open, and the parities of their points on the edges are the
differences of the colours of the corners.

## Main results

* `NormalSurfaces.State.HasArcs.isExactCocycle_edgeParity`: the colours of the corners.
* `NormalSurfaces.Haken.exists_isLeastDeveloping`: least coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

namespace State

variable {n N : ℕ} {g : TetrahedralGluing (Fin n)} {Q : State g N}

open Classical in
/-- The colour of a point as a parity. -/
noncomputable def colourParity (Q : State g N) (t : Fin n) (p : Point N) : ZMod 2 :=
  if p ∈ Q.pts t then 1 else 0

/-- **The switches up to a place count the change of the colour.** -/
theorem switchesBefore_cast {t : Fin n} {p q : Fin 4} (hpq : p ≠ q) {j : ℕ} (hj : j ≤ N + 1)
    {x : Point N} (hx : x.OnEdge p q) (hxj : x.1 q = j) :
    (Q.switchesBefore t p q j : ZMod 2) =
      Q.colourParity t (Point.corner N p) + Q.colourParity t x := by
  classical
  induction j generalizing x with
  | zero =>
    have : x = Point.corner N p := Point.eq_of_edge hpq hx
      (fun c hp _ => Pi.single_eq_of_ne hp _)
      (hxj.trans (show (Point.corner N p).1 q = 0 from
        Pi.single_eq_of_ne (M := fun _ => ℕ) hpq.symm _).symm)
    rw [this, switchesBefore, Nat.count_zero, Nat.cast_zero, CharTwo.add_self_eq_zero]
  | succ j ih =>
    obtain ⟨y, hy, hyj⟩ := Point.exists_onEdge (N := N) hpq (by omega : j ≤ N + 1)
    have h := ih (by omega) hy hyj
    have hsw : Q.IsSwitch t p q j ↔ ¬(y ∈ Q.pts t ↔ x ∈ Q.pts t) := by
      refine ⟨?_, fun e => ⟨y, x, hy, hx, hyj, hxj, e⟩⟩
      rintro ⟨y', x', hy', hx', hy'j, hx'j, hne⟩
      rwa [Point.eq_of_edge hpq hy hy' (hyj.trans hy'j.symm),
        Point.eq_of_edge hpq hx hx' (hxj.trans hx'j.symm)]
    rw [switchesBefore, Nat.count_succ, Nat.cast_add,
      show (Nat.count (Q.IsSwitch t p q) j : ZMod 2) = _ from h]
    unfold colourParity
    by_cases h₁ : y ∈ Q.pts t <;> by_cases h₂ : x ∈ Q.pts t <;>
      simp [hsw, h₁, h₂, add_assoc, CharTwo.add_self_eq_zero]

/-- The number of switches of an edge counts the change of the colour of its ends. -/
theorem switchCount_cast {t : Fin n} {p q : Fin 4} (hpq : p ≠ q) :
    (Q.switchCount t p q : ZMod 2) =
      Q.colourParity t (Point.corner N q) - Q.colourParity t (Point.corner N p) := by
  rw [switchCount, switchesBefore_cast (x := Point.corner N q) hpq le_rfl
    (fun c _ hq => Pi.single_eq_of_ne (M := fun _ => ℕ) hq _)
    (Pi.single_eq_same (M := fun _ => ℕ) q (N + 1)), CharTwo.sub_eq_add,
    add_comm]

/-- **The parities of the coordinates of a state are the differences of the colours.** -/
theorem HasArcs.isExactCocycle_edgeParity {x : Fin n × Fin 10 → ℕ} (hx : Q.HasArcs x)
    (hn : Q.HasNoReturn) : IsExactCocycle g (edgeParity x) := by
  classical
  refine ⟨fun t i => Q.colourParity t (Point.corner N i), fun f i hi => ?_, fun t i j => ?_⟩
  · have hface : (Point.corner N i).OnFace f.2 := Pi.single_eq_of_ne hi.symm _
    have hmap : (Point.corner N i).map (g.vertexMap f) = Point.corner N (g.vertexMap f i) :=
      Subtype.ext (funext fun c => by
        simp [Point.map, Point.corner, Pi.single_apply, Equiv.symm_apply_eq])
    have h := Q.mem_map f _ hface
    rw [hmap] at h
    exact if_congr h.symm rfl rfl
  · unfold edgeParity
    split_ifs with h
    · rw [h, sub_self]
    · rw [HasArcs.edgeCount_eq hx hn]
      exact switchCount_cast h

end State

namespace Haken

/-- Coordinates of a developing surface, no union of spheres, with coloured corners, that have at
most as many flags as every state of this kind has crossings, fewer when that is not closed and
open. -/
structure IsLeastDeveloping {n : ℕ} {G : Type} [Group G] (g : TetrahedralGluing (Fin n))
    (κ : Fin n × Fin 4 → G) (x : Fin n × Fin 10 → ℕ) : Prop where
  /-- They solve the matching equations. -/
  matching : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)
  /-- They are compatible. -/
  compatible : IsCompatible x
  /-- They have no octagon. -/
  octagonFree : ∀ t k, 7 ≤ k.val → x (t, k) = 0
  /-- Their parities are differences of colours of the vertices. -/
  exact_edgeParity : IsExactCocycle g (edgeParity x)
  /-- They develop. -/
  develops : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm matching)
    fun φ => κ (φ.tetrahedron, φ.face)
  /-- They are no union of spheres. -/
  not_spherical : ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm matching)
  /-- No state of this kind has fewer crossings. -/
  le_weight : ∀ {N : ℕ} (R : State g N), R.Develops κ → ¬ R.IsSpherical →
    Nat.card (CellFlag x) ≤ R.weight
  /-- Such a state with as many crossings is closed and open. -/
  lt_weight : ∀ {N : ℕ} (R : State g N), R.Develops κ → ¬ R.IsSpherical →
    ¬(R.IsClosed ∧ R.IsOpen) → Nat.card (CellFlag x) < R.weight

/-- **Least developing coordinates exist** as soon as some state develops and is no union of
spheres. -/
theorem exists_isLeastDeveloping {n N : ℕ} {G : Type} [Group G]
    {g : TetrahedralGluing (Fin n)} (hrev : g.HasNoReversedEdge) {κ : Fin n × Fin 4 → G}
    (hκ : IsEdgePlaced g κ) (Q : State g N) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) :
    ∃ x, IsLeastDeveloping g κ x := by
  classical
  let S : Set ℕ := {m | ∃ (M : ℕ) (R : State g M),
    R.IsClosed ∧ R.IsOpen ∧ R.Develops κ ∧ ¬ R.IsSpherical ∧ R.weight = m}
  obtain ⟨R₁, h1, h2, h3, h4, -⟩ := State.exists_normal_of_develops hrev hκ Q hD hns
  obtain ⟨M, R, hc, ho, hRD, hRns, hw⟩ : Nat.find (p := (· ∈ S)) ⟨_, _, R₁, h1, h2, h3, h4, rfl⟩ ∈
      S := Nat.find_spec (p := (· ∈ S)) ⟨_, _, R₁, h1, h2, h3, h4, rfl⟩
  have hmin : ∀ {M' : ℕ} (T : State g M'), T.Develops κ → ¬ T.IsSpherical →
      R.weight ≤ T.weight ∧ (¬(T.IsClosed ∧ T.IsOpen) → R.weight < T.weight) := by
    intro M' T hTD hTns
    obtain ⟨T', k1, k2, k3, k4, hle, hlt⟩ := State.exists_normal_of_develops hrev hκ T hTD hTns
    have hT' : R.weight ≤ T'.weight :=
      hw ▸ Nat.find_min' _ ⟨_, T', k1, k2, k3, k4, rfl⟩
    exact ⟨hT'.trans hle, fun e => hT'.trans_lt (hlt e)⟩
  obtain ⟨x, hx, hxc, hx0⟩ := State.exists_hasArcs hc ho
  have hn := State.hasNoReturn_of_isClosed_of_isOpen hc ho
  have hcard : Nat.card (CellFlag x) = R.weight :=
    (Nat.card_congr (State.HasArcs.flagEquiv hx hn)).symm
  refine ⟨x, hx.matching, hxc, hx0, hx.isExactCocycle_edgeParity hn, ?_, fun e => hRns ?_,
    fun T h h' => hcard ▸ (hmin T h h').1, fun T h h' e => hcard ▸ (hmin T h h').2 e⟩
  · exact FlagMove.Develops.congr (State.HasArcs.flagEquiv hx hn)
      (State.HasArcs.flagEquiv_endPerm hx hn) (State.HasArcs.flagEquiv_sidePerm hx hn)
      (State.HasArcs.flagEquiv_sheetPerm hx hn) (fun _ => rfl) hRD
  · unfold State.IsSpherical
    rw [State.HasArcs.chi_eq hx hn, State.HasArcs.numComponents_eq hx hn]
    exact (sub_eq_zero.1 e).symm

end Haken

end NormalSurfaces
