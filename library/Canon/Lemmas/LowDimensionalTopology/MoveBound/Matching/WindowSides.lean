/-
Sides of tiles in a window of squares.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.EuclideanWindow.Chain
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.WindowShift

/-!
# Sides of tiles in a window

A window of good flags is read tile by tile.  A function on the flags that changes sign with the
end, does not change with the polygon or across a bigon, and is the same on parallel chords of one
sign, takes opposite values on the common side of two neighbouring tiles and the same values on the
sides of tiles of one kind and one sign.  An orientation is constant on a window.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsLadderInvariant`: the functions.
* `LowDimensionalTopology.Matching.Sheet.tileSum`: the sum round a tile.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsLadderInvariant.up`, `right`: the common sides.
* `LowDimensionalTopology.Matching.Sheet.orientation_windowAt`: the sign is constant.
-/

namespace LowDimensionalTopology.Matching

open Equiv EuclideanWindow Relation

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The function is a cochain that does not change across bigons and is the same on chords of one
level, side and sign between the same two gaps. -/
structure IsLadderInvariant (ε : R.Flag S.pts → Bool) (f : R.Flag S.pts → ℤ) : Prop where
  /-- It changes sign with the end. -/
  changeEnd : ∀ u, f (S.changeEnd u) = -f u
  /-- It does not change with the polygon. -/
  changePolygon : ∀ u, f (R.changePolygon S.pts u) = f u
  /-- It does not change across a bigon. -/
  changeSide : ∀ u, S.InBigon u → f (R.changeSide S.pts u) = f u
  /-- It is the same on parallel chords of one sign between two gaps. -/
  parallel : ∀ u v, S.IsInner u → S.IsInner (S.changeEnd u) → S.Aligned u v →
    S.endSite v = S.endSite u → ε v = ε u → f v = f u

/-- The sum of a function over the four flags that follow a flag round its tile. -/
def tileSum (f : R.Flag S.pts → ℤ) (u : S.Saddle) : ℤ :=
  f u.1 + f (S.polyTurn u).1 + f (S.polyTurn (S.polyTurn u)).1 +
    f (S.polyTurn (S.polyTurn (S.polyTurn u))).1

variable {S} [NeZero n] {ε : R.Flag S.pts → Bool} {f : R.Flag S.pts → ℤ}

/-- Turning around a point, the last chord is the first one across the slab. -/
theorem IsLadderInvariant.pointTurn (hf : S.IsLadderInvariant ε f) (u : S.Saddle) :
    f (S.pointTurn u).1 = f (R.changeSide S.pts u.1) := by
  obtain ⟨m, hm, hu, hlt⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) u
  rw [show (S.pointTurn u).1 = S.flagTurn^[m] u.1 from hu]
  have key : ∀ j, 0 < j → j ≤ m → f (S.flagTurn^[j] u.1) = f (R.changeSide S.pts u.1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hf.changePolygon _
    | succ j hj ih =>
      intro hjm
      rw [Function.iterate_succ_apply', ← ih (by omega)]
      exact (hf.changePolygon _).trans (hf.changeSide _ (not_not.1 (hlt j hj (by omega))))
  exact key m hm le_rfl

/-- The common side of a tile and the one above. -/
theorem IsLadderInvariant.up (hf : S.IsLadderInvariant ε f) (u : S.Saddle) :
    f (stepUp S.pointTurn S.polyTurn u).1 = -f (S.polyTurn (S.polyTurn u)).1 := by
  rw [stepUp, Perm.mul_apply, hf.pointTurn, ← hf.changeEnd]
  simp [Sheet.polyTurn, S.isBorderedSurface.invol₀]

/-- The common side of a tile and the one to the right. -/
theorem IsLadderInvariant.right (hf : S.IsLadderInvariant ε f) {u : S.Saddle} (hu : S.IsGood u) :
    -f (S.polyTurn (stepRight S.pointTurn S.polyTurn u)).1 =
      f (S.polyTurn (S.polyTurn (S.polyTurn u))).1 := by
  have e : S.polyTurn (S.polyTurn (S.polyTurn u)) =
      S.pointTurn (stepRight S.pointTurn S.polyTurn u) := by
    rw [stepRight, Perm.mul_apply, Perm.inv_def, Perm.inv_def, Equiv.apply_symm_apply,
      Equiv.eq_symm_apply]
    exact hu.1
  rw [e, hf.pointTurn]
  simp only [Sheet.polyTurn, Perm.subtypePerm_apply, Perm.mul_apply]
  rw [hf.changeEnd, neg_neg]

omit [NeZero n] in
/-- An orientation is kept within a polygon. -/
theorem orientation_polyTurn (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u) (u : S.Saddle) :
    ε (S.polyTurn u).1 = ε u.1 := by
  simp [Sheet.polyTurn, hε₀, hε₁]

/-- The functions take the same values on the tiles of one kind and sign. -/
theorem IsLadderInvariant.eq_of_tileKind (hf : S.IsLadderInvariant ε f) (hS : S.NoGapChord)
    (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u) (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    {u v : S.Saddle} (hu : S.IsGood u) (hv : S.IsGood v) (hk : S.tileKind v.1 = S.tileKind u.1)
    (he : ε v.1 = ε u.1) (i : ℕ) :
    f (S.polyTurn^[i] v).1 = f (S.polyTurn^[i] u).1 := by
  suffices key : S.IsGood (S.polyTurn^[i] u) ∧ S.IsGood (S.polyTurn^[i] v) ∧
      S.tileKind (S.polyTurn^[i] v).1 = S.tileKind (S.polyTurn^[i] u).1 ∧
      ε (S.polyTurn^[i] v).1 = ε (S.polyTurn^[i] u).1 by
    obtain ⟨hu', -, hk', he'⟩ := key
    obtain ⟨ha, hs, -⟩ := tileKind_eq_iff.1 hk'
    exact hf.parallel _ _ hu'.isTile.1 hu'.isTile.2.1 ha hs he'
  induction i with
  | zero => exact ⟨hu, hv, hk, he⟩
  | succ i ih =>
    obtain ⟨hu', hv', hk', he'⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hu'.polyTurn, hv'.polyTurn, ?_, ?_⟩
    · exact ((transports_polyTurn hS).2 _ _ _ hu' hv' hk' hk' (min_le_right _ _)
        (le_max_right _ _)).1
    · rw [orientation_polyTurn hε₀ hε₁, orientation_polyTurn hε₀ hε₁, he']

/-- An orientation is kept around an interior point. -/
theorem orientation_pointTurn (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    {u : S.Saddle} (hu : S.IsInner u.1) : ε (S.pointTurn u).1 = ε u.1 := by
  obtain ⟨m, -, hm, -⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) u
  rw [show (S.pointTurn u).1 = S.flagTurn^[m] u.1 from hm]
  have key : ∀ j, S.IsInner (S.flagTurn^[j] u.1) ∧ ε (S.flagTurn^[j] u.1) = ε u.1 := fun j => by
    induction j with
    | zero => exact ⟨hu, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(flagTurn_spec ih.1).1, ?_⟩
      obtain ⟨x, hx⟩ := ih.1.changeSide
      have hne : R.changePolygon S.pts (R.changeSide S.pts (S.flagTurn^[j] u.1)) ≠
          R.changeSide S.pts (S.flagTurn^[j] u.1) :=
        fun e => ((R.changePolygon_eq_self_iff _ _).1 e) (by rw [hx]; exact R.meets_inl _ _)
      show ε (R.changePolygon S.pts (R.changeSide S.pts (S.flagTurn^[j] u.1))) = _
      rw [hε₂ _ hne, hε₁, Bool.not_not, ih.2]
  exact (key m).2

/-- A point of a window is reached through the window. -/
theorem reach_zero_of_mem_box {r : ℤ} {z : ℤ × ℤ} (hz : z ∈ box r) :
    Reach {w | w ∈ box r} (0, 0) z := by
  obtain ⟨a, b⟩ := z
  rw [mem_box, abs_le, abs_le] at hz
  dsimp only at hz
  have seg : ∀ (g : ℤ → ℤ × ℤ), (∀ x, -r ≤ x → x ≤ r → g x ∈ box r) →
      (∀ x, Adj (g x) (g (x + 1))) → ∀ c, -r ≤ c → c ≤ r →
        Reach {w | w ∈ box r} (g 0) (g c) := by
    intro g hg hA c hc hc'
    rcases le_total 0 c with h | h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = m := ⟨c.toNat, by omega⟩
      exact reach_of_sequence (fun k : ℕ => g k) m (fun k hk => hg _ (by omega) (by omega))
        (fun k _ => by push_cast; exact hA k) m le_rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = -(m : ℤ) := ⟨(-c).toNat, by omega⟩
      have := reach_of_sequence (S := {w | w ∈ box r}) (fun k : ℕ => g (-(k : ℤ))) m
        (fun k hk => hg _ (by omega) (by omega))
        (fun k _ => by
          have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
          exact e ▸ (hA (-((k + 1 : ℕ) : ℤ))).symm) m le_rfl
      simpa using this
  refine (seg (fun x => (x, 0)) (fun x h h' => ?_) (fun x => Or.inl (by simp)) a hz.1.1
    hz.1.2).trans (seg (fun y => (a, y)) (fun y h h' => ?_)
      (fun y => Or.inr (Or.inr (Or.inl (by simp)))) b hz.2.1 hz.2.2) <;>
    simp only [mem_box, abs_le] <;> omega

/-- **An orientation is constant on a window.** -/
theorem orientation_windowAt (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u)
    (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    {r : ℕ} {x : S.Saddle} (hx : IsWindow S.pointTurn S.polyTurn S.IsGood r x) {z : ℤ × ℤ}
    (hz : z ∈ box (r : ℤ)) : ε (windowAt S.pointTurn S.polyTurn x z).1 = ε x.1 := by
  set y := windowAt S.pointTurn S.polyTurn x
  have hgood : ∀ w ∈ box (r : ℤ), S.IsGood (y w) := fun w hw =>
    hx w (mem_box.1 hw).1 (mem_box.1 hw).2
  have hup : ∀ w ∈ box (r : ℤ), ε (y (w + (0, 1))).1 = ε (y w).1 := by
    intro w hw
    have e : y (w + (0, 1)) = stepUp S.pointTurn S.polyTurn (y w) := by
      rw [up_windowAt]; simp [y, Prod.add_def]
    rw [e, stepUp, Perm.mul_apply, orientation_pointTurn hε₁ hε₂
      (hgood w hw).polyTurn.isTile.1, orientation_polyTurn hε₀ hε₁]
  have hright : ∀ w ∈ box (r : ℤ), w + (1, 0) ∈ box (r : ℤ) →
      ε (y (w + (1, 0))).1 = ε (y w).1 := by
    intro w hw hw'
    have e : stepRight S.pointTurn S.polyTurn (y w) = y (w + (1, 0)) := by
      rw [IsGood.right_windowAt hx (mem_box.1 hw).1 (mem_box.1 hw).2]
      simp [y, Prod.add_def]
    have e' : y w = S.polyTurn (S.pointTurn (y (w + (1, 0)))) := by
      rw [← e, stepRight, Perm.mul_apply, Perm.inv_def, Perm.inv_def, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    conv_rhs => rw [e', orientation_polyTurn hε₀ hε₁,
      orientation_pointTurn hε₁ hε₂ (hgood _ hw').isTile.1]
  induction reach_zero_of_mem_box hz with
  | refl => simp [y, windowAt]
  | @tail b c hb hbc ih =>
    obtain ⟨hadj, hbm, hcm⟩ := hbc
    rcases hadj with e | e | e | e <;> subst e
    · rw [hright b hbm hcm, ih hbm]
    · rw [← hright c hcm hbm, ih hbm]
    · rw [hup b hbm, ih hbm]
    · rw [← hup c hcm, ih hbm]

end Sheet

end LowDimensionalTopology.Matching
