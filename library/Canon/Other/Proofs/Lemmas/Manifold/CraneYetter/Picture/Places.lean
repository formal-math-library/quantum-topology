import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Route

/-!
# Strands and legs of the picture of a four-dimensional state sum

In the picture of the Crane–Yetter link a block puts out five bundles of four strands, one bundle
for each tetrahedron of its simplex. The four strands of a bundle lie on a circle below the middle
of the disc of their leg. A leg rises upright from its place in the row of blocks, and from the
height `25` on it is the sorted leg of the chain-mail picture.

## Main definitions

* `Canon.CraneYetter.strandPlace`: the places of the four strands in the disc of a leg;
* `Canon.CraneYetter.rowLeg`: the point of a leg at a height, with disc coordinates.

## Main results

* `Canon.CraneYetter.rowLeg_eq_legPoint`, `Canon.CraneYetter.rowLeg_inj`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

/-- The places of the four strands of a bundle in the disc of their leg, from the left. -/
def strandPlace : Fin 4 → ℝ × ℝ :=
  ![(-1 / 50, -3 / 200), (-7 / 1000, -3 / 125), (7 / 1000, -3 / 125), (1 / 50, -3 / 200)]

theorem strictMono_strandPlace_fst : StrictMono fun m => (strandPlace m).1 :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [strandPlace] <;> norm_num

/-- The four places are below the middle on the circle of radius `1/40`. -/
theorem strandPlace_circle (m : Fin 4) :
    (strandPlace m).2 < 0 ∧ (strandPlace m).1 ^ 2 + (strandPlace m).2 ^ 2 = (1 / 40) ^ 2 := by
  fin_cases m <;> norm_num [strandPlace]

theorem abs_strandPlace_le (m : Fin 4) :
    |(strandPlace m).1| ≤ 1 / 40 ∧ |(strandPlace m).2| ≤ 1 / 40 := by
  fin_cases m <;> norm_num [strandPlace]

/-- The places are mirrored by reversing their order. -/
theorem strandPlace_rev (m : Fin 4) :
    (strandPlace m.rev).1 = -(strandPlace m).1 ∧ (strandPlace m.rev).2 = (strandPlace m).2 := by
  fin_cases m <;> norm_num [strandPlace, Fin.rev]

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The point of a leg at the height `h` with the disc coordinates `(u, v)`: upright below the
steps of the sorting, and then moved as they say. -/
def rowLeg (x : β) (h u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[16 * (L.idxOf x : ℝ) + 16 * (∑ k ∈ Finset.range L'.length,
        ((slot L L' (k + 1) x : ℝ) - slot L L' k x) * slideShare k h) + u,
    h, legLift L L' x h + v]

variable {L L'}

/-- From the first step on it is the leg of the chain-mail picture. -/
theorem rowLeg_eq_legPoint (x : β) {h : ℝ} (hh : 25 ≤ h) (u v : ℝ) :
    rowLeg L L' x h u v = legPoint L L' x h u v := by
  have e : uprightShare h = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [rowLeg, legPoint, legCentre, legScale, e]

/-- Below the first step it is upright. -/
theorem rowLeg_of_le (x : β) {h : ℝ} (hh : h ≤ 25) (u v : ℝ) :
    rowLeg L L' x h u v = !₂[16 * (L.idxOf x : ℝ) + u, h, v] := by
  have hs : ∀ k, slideShare k h = 0 := fun k => slideShare_eq_zero (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [stepStart]; linarith)
  simp [rowLeg, hs, legLift_eq_zero (L := L) (L' := L') x hh]

theorem rowLeg_apply_one (x : β) (h u v : ℝ) : rowLeg L L' x h u v 1 = h := by simp [rowLeg]

theorem contDiff_rowLeg (x : β) (u v : ℝ) : ContDiff ℝ ∞ fun h => rowLeg L L' x h u v := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_legLift (L := L) (L' := L') x
  have hs := contDiff_slideShare
  fin_cases i <;> simp [rowLeg] <;> fun_prop

theorem deriv_rowLeg_ne_zero (x : β) (h u v : ℝ) :
    deriv (fun s => rowLeg L L' x s u v) h ≠ 0 := fun e => by
  have hd := ((contDiff_rowLeg (L := L) (L' := L') x u v).differentiable (by simp) h).hasDerivAt
  rw [e] at hd
  have h1 := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := rowLeg L L' x h u v) (1 : Fin 3)
    ).hasFDerivAt.comp_hasDerivAt h hd
  exact one_ne_zero ((hasDerivAt_id' h).unique
    (by simpa [Function.comp_def, rowLeg_apply_one] using h1))

/-- Legs meet only in one leg, where they have one height and one place in the disc. -/
theorem rowLeg_inj (hp : L.Perm L') (hn : L'.Nodup) {x y : β} (hx : x ∈ L) (hy : y ∈ L)
    {h h' u u' v v' : ℝ} (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) (hv : |v| ≤ 1 / 8)
    (hv' : |v'| ≤ 1 / 8) (e : rowLeg L L' x h u v = rowLeg L L' y h' u' v') :
    x = y ∧ h = h' ∧ u = u' ∧ v = v' := by
  obtain rfl : h = h' := by simpa [rowLeg_apply_one] using congrArg (fun p => p 1) e
  rcases le_total h 25 with hh | hh
  · rw [rowLeg_of_le x hh, rowLeg_of_le y hh] at e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp at e0 e2
    obtain rfl : x = y := (List.idxOf_inj hx).1 (by
      obtain ⟨a, b⟩ := abs_le.1 hu
      obtain ⟨a', b'⟩ := abs_le.1 hu'
      rcases lt_trichotomy (L.idxOf x) (L.idxOf y) with c | c | c
      · have : (L.idxOf x : ℝ) + 1 ≤ L.idxOf y := by exact_mod_cast c
        linarith
      · exact c
      · have : (L.idxOf y : ℝ) + 1 ≤ L.idxOf x := by exact_mod_cast c
        linarith)
    exact ⟨rfl, rfl, by linarith, e2⟩
  · rw [rowLeg_eq_legPoint x hh, rowLeg_eq_legPoint y hh] at e
    exact legPoint_inj hp hn hx hy (by linarith) hu hu' hv hv' e

end Canon.CraneYetter

end
