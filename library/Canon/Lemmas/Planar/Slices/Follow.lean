/-
A string followed to a disc that is drawn at its place.
-/
import Canon.Lemmas.Planar.Slices.Strings

/-!
# Slices that are led around

When the first strands of a tangle are led around it, slices on these strands may be led around
with them. So a string that comes from a disc comes from one that can be drawn at the end, at the
place of the string, with all other strands of the disc joined to strands on its right.

## Main results

* `PlanarSlices.isoIn_turnBy_append`: slices are led around with their strands.
* `PlanarSlices.HasDisc.exists_isoIn`: the disc is drawn at the place of its string.
-/

open ShadedPlanar

namespace PlanarSlices

variable {ι : Type} {ν : ι → ℕ} {a b d s q : ℕ} {w v : List (Slice ι)}

/-- A slice on strands that are led around is led around with them. -/
theorem isoIn_turnBy_concat {g : Slice ι} (hg : Runs ν a [g] b) (hw : Runs ν 0 w (a + d + s)) :
    IsoIn ν 0 (b + d + s) (turnBy (b + d) (w ++ [g])) (turnBy (a + d) w ++ [g.shift s]) := by
  have h₁ : g.pos + g.inp ≤ a := hg.1
  have h₂ : a - g.inp + g.legs ν = b := hg.2
  have hr {u : List (Slice ι)} {m : ℕ} (hu : Runs ν 0 u (a + d + s)) (hm : m ≤ d + s) :
      Runs ν 0 (u ++ [g.shift m]) (b + d + s) :=
    hu.append (hg.sh_of (p := m) (by omega) (by omega))
  have e₀ : g.shift 0 = g := (setPos_eq_shift g 0 _ (Nat.zero_add _).symm).symm.trans (setPos_pos g)
  have hs : g.setPos (g.pos + s) = g.shift s := setPos_eq_shift g s _ (Nat.add_comm ..)
  have key (h₀ : g.inp = 0) (h : ∀ v c, Runs ν 0 v c →
      Red ν (turnBy (g.legs ν) (v ++ [g.setPos 0])) (v ++ [g.setPos c])) :
      IsoIn ν 0 (b + d + s) (turnBy (b + d) (w ++ [g])) (turnBy (a + d) w ++ [g.shift s]) := by
    have h₃ := Red.turnBy_concat (g := g) (d := a - g.pos + d) (r := g.pos + s)
      ((by omega : a + d + s = a - g.pos + d + (g.pos + s)) ▸ hw) fun v hv => h v _ hv
    rw [hs, (by omega : a - g.pos + d + (g.legs ν + g.pos) = b + d),
      (by omega : a - g.pos + d + g.pos = a + d)] at h₃
    exact (h₃ 0 _ ((e₀ ▸ hr hw (Nat.zero_le _)).led _)).2
  cases g with
  | min p => exact key rfl fun v c hv => Red.turnBy_two_min hv
  | disc p i => exact key rfl fun v c hv => Red.turnBy_disc hv i
  | max p =>
    simp only [Slice.pos, Slice.inp, Slice.legs] at h₁ h₂
    have h₃ := Red.turnBy_concat_max (d := a - 2 - p + d) (r := p + s) (ν := ν) (w := w)
      ((by omega : a + d + s = a - 2 - p + d + (p + s) + 2) ▸ hw) p
    rw [(by omega : a - 2 - p + d + (2 + p) = a + d), (by omega : a - 2 - p + d + p = b + d),
      Nat.add_comm p] at h₃
    exact (h₃ 0 _ (hr (hw.led _) (Nat.le_add_left ..))).2.symm

/-- **Slices are led around** with the strands on which they are. -/
theorem isoIn_turnBy_append (hv : Runs ν a v b) (hw : Runs ν 0 w (a + d + s)) :
    IsoIn ν 0 (b + d + s) (turnBy (b + d) (w ++ v)) (turnBy (a + d) w ++ sh s v) := by
  induction v using List.reverseRecOn generalizing b with
  | nil =>
    cases hv
    simpa using IsoIn.refl ν 0 _ _
  | append_singleton v g ih =>
    obtain ⟨c, hv, hg⟩ := hv.of_append
    have h := isoIn_turnBy_concat (d := d) (s := s) hg
      (hw.append (by simpa using hv.sh_of (p := 0) (a' := a + d + s) (by omega) (by omega)))
    have h' := (ih hv).append_right (hg.sh_of (p := s) (b' := b + d + s) (by omega) (by omega))
    simpa using h.trans h'

/-- **Following a string**: if it comes from a disc, then one can be drawn at its place. -/
theorem HasDisc.exists_isoIn (h : HasDisc ν b w q) (hw : Runs ν 0 w b) (hq : q < b) :
    ∃ i j k z, ν i = k + 1 ∧ j ≤ k ∧ IsoIn ν 0 b w (z ++ sh q (tied i j k)) := by
  obtain ⟨i, j, k, c, z, hk, hj, rfl, hz, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hq)
  refine ⟨i, j, k, turnBy (k + d) z, hk, hj, ?_⟩
  have h₁ := (isoIn_turnBy hw).symm
  have h₂ := isoIn_turnBy_append (d := d) (s := q) (runs_tied hk j)
    ((by omega : k + (q + d) = k + d + q) ▸ hz)
  have h₃ := h.led (1 + d)
  rw [← turnBy_add, (by omega : 1 + d + q = q + d + 1)] at h₃
  rw [(by omega : 1 + d + q = q + d + 1)] at h₂
  exact h₁.trans (h₃.trans h₂)

end PlanarSlices
