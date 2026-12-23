/-
The closed state sum of a tangle diagram code with one more crossing at two neighbouring bottom
end points: the skein expansion at the new crossing.
-/
import Canon.Lemmas.Tangle.ClosureSum
import Canon.Lemmas.LinkPoly.Contraction

/-!
# The closed state sum and a crossing added at the bottom

Let `D` be a tangle diagram code and `κ` a pairing of its end points.  The diagram
`TangleB.RawPD.swap D k hk front` has one more crossing, between the strands that end at the bottom
end points `k` and `k + 1`.  Resolving the new crossing in its two ways expresses the closed state
sum of the new diagram by closed state sums of `D`:

* the resolution that keeps the two strands apart gives the state sum of `D` for the pairing `κ`;
* the resolution that joins the two end points below the crossing and the two strands above it
  gives the state sum of `D` for the pairing `TemperleyLiebB.cupCapAt` of `κ` at the two end
  points, with one more closed curve if `κ` joins the two end points to each other.

## Main results

* `TangleB.RawPD.numCircles_attach_vertical`, `TangleB.RawPD.numCircles_attach_horizontal`,
  `TangleB.RawPD.numCircles_attach_horizontal_succ`: the closed curves of a system of darts with
  four more darts attached at two darts and paired among themselves in one of the two ways.
* `TangleB.RawPD.numCircles_swap_snoc_eq`: the number of closed curves of a resolution of the
  diagram with one more crossing.
* `TangleB.RawPD.closedSum_swap`: the skein expansion of the closed state sum at the new crossing.
-/

open Equiv LaurentPolynomial

namespace TangleB

namespace RawPD

section Attach

open StateCircles StateCircles.Contraction

variable {W : Type*} [Finite W]

/-- **Four darts attached and joined vertically.**  Let `α` and `τ` be two maps on a set `W` of
darts and `u`, `v` two darts.  On `W` together with four new darts `0`, `1`, `2`, `3` let `θ` be
the exchange of `u` with the new dart `3` and of `v` with the new dart `2`, and let `α'` be the
map `α` on `W` and `revFour` on the new darts, carried along `θ`: so `α'` joins the new darts `0`
and `1` to `u` and `v`, and the new darts `3` and `2` take the places of `u` and `v` for `α`.
If the second map joins the new darts `0` and `3`, and `1` and `2`, the circles are as many as
those of `α` and `τ`. -/
theorem numCircles_attach_vertical (α τ : W → W) (u v : W) (θ α' : W ⊕ ZMod 4 → W ⊕ ZMod 4)
    (hθθ : ∀ x, θ (θ x) = x)
    (hθu : θ (Sum.inl u) = Sum.inr 3) (hθv : θ (Sum.inl v) = Sum.inr 2)
    (hθw : ∀ w, w ≠ u → w ≠ v → θ (Sum.inl w) = Sum.inl w)
    (hθ0 : θ (Sum.inr 0) = Sum.inr 0) (hθ1 : θ (Sum.inr 1) = Sum.inr 1)
    (hα' : ∀ x, α' (θ x) = θ (Sum.map α revFour x)) :
    StateCircles.numCircles α' (Sum.map τ revFour) = StateCircles.numCircles α τ := by
  classical
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hθ3 : θ (Sum.inr 3) = Sum.inl u := by rw [← hθu, hθθ]
  have hθ2 : θ (Sum.inr 2) = Sum.inl v := by rw [← hθv, hθθ]
  let lab : W ⊕ ZMod 4 → W := Sum.elim id fun i => if i = 0 ∨ i = 3 then u else v
  have lab0 : lab (Sum.inr 0) = u := by
    show (if (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3 then u else v) = u
    exact if_pos (Or.inl rfl)
  have lab3 : lab (Sum.inr 3) = u := by
    show (if (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 3 then u else v) = u
    exact if_pos (Or.inr rfl)
  have lab1 : lab (Sum.inr 1) = v := by
    show (if (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3 then u else v) = v
    exact if_neg (by decide)
  have lab2 : lab (Sum.inr 2) = v := by
    show (if (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 3 then u else v) = v
    exact if_neg (by decide)
  have labl : ∀ w, lab (Sum.inl w) = w := fun _ => rfl
  have hlabθ : ∀ x, lab (θ x) = lab x := by
    rintro (w | i)
    · by_cases hwu : w = u
      · rw [hwu, hθu, lab3, labl]
      · by_cases hwv : w = v
        · rw [hwv, hθv, lab2, labl]
        · rw [hθw w hwu hwv]
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [hθ0]
      · rw [hθ1]
      · rw [hθ2, lab2, labl]
      · rw [hθ3, lab3, labl]
  have hlabrev : ∀ i, lab (Sum.inr (revFour i)) = lab (Sum.inr i) := by
    intro i
    rcases h4 i with rfl | rfl | rfl | rfl
    · exact lab3.trans lab0.symm
    · exact lab2.trans lab1.symm
    · exact lab1.trans lab2.symm
    · exact lab0.trans lab3.symm
  have hstep : ∀ x, α' x = θ (Sum.map α revFour (θ x)) := fun x => by
    rw [← hα', hθθ]
  have hexit : ∀ h, (circleSetoid α' (Sum.map τ revFour)).r h (Sum.inl (lab h)) := by
    have e0 : (circleSetoid α' (Sum.map τ revFour)).r (Sum.inr 0) (Sum.inl u) := by
      have h := rel_fst α' (Sum.map τ revFour) (Sum.inr 0)
      rw [hstep, hθ0] at h
      exact hθ3 ▸ h
    have e1 : (circleSetoid α' (Sum.map τ revFour)).r (Sum.inr 1) (Sum.inl v) := by
      have h := rel_fst α' (Sum.map τ revFour) (Sum.inr 1)
      rw [hstep, hθ1] at h
      exact hθ2 ▸ h
    rintro (w | i)
    · exact rel_refl _ _ _
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [lab0]; exact e0
      · rw [lab1]; exact e1
      · rw [lab2]
        exact rel_trans (rel_snd α' (Sum.map τ revFour) (Sum.inr 2)) e1
      · rw [lab3]
        exact rel_trans (rel_snd α' (Sum.map τ revFour) (Sum.inr 3)) e0
  refine Contraction.numCircles_eq α' (Sum.map τ revFour) α τ Sum.inl lab labl (fun w => ?_)
    (fun w => rel_snd α' (Sum.map τ revFour) (Sum.inl w)) (fun h => ?_) (fun h => ?_) hexit
  · have h1 := hexit (θ (Sum.inl w))
    have h2 := hexit (θ (Sum.inl (α w)))
    rw [hlabθ, labl] at h1 h2
    have h3 := rel_fst α' (Sum.map τ revFour) (θ (Sum.inl w))
    rw [hα'] at h3
    exact rel_trans (rel_symm h1) (rel_trans h3 h2)
  · rw [hstep, hlabθ]
    rcases hx : θ h with w | i
    · right; left
      rw [Sum.map_inl, labl, ← hlabθ h, hx, labl]
    · left
      rw [Sum.map_inr, hlabrev, ← hx, hlabθ]
  · rcases h with w | i
    · right; right
      rfl
    · left
      exact hlabrev i

/-- **Four darts attached and joined horizontally, the two darts not paired.**  With `θ` and
`α'` as in `TangleB.RawPD.numCircles_attach_vertical`, let the second map join the new darts `0` and
`1`, and `2` and `3`.  If `τ` is an involution that fixes neither `u` nor `v` and does not join
`u` to `v`, the circles are as many as those of `α` and of the pairing that joins `u` to `v`,
the former partners of `u` and `v` to each other, and agrees with `τ` elsewhere. -/
theorem numCircles_attach_horizontal [DecidableEq W] (α τ : W → W) (u v : W)
    (θ α' : W ⊕ ZMod 4 → W ⊕ ZMod 4)
    (hθθ : ∀ x, θ (θ x) = x)
    (hθu : θ (Sum.inl u) = Sum.inr 3) (hθv : θ (Sum.inl v) = Sum.inr 2)
    (hθw : ∀ w, w ≠ u → w ≠ v → θ (Sum.inl w) = Sum.inl w)
    (hθ0 : θ (Sum.inr 0) = Sum.inr 0) (hθ1 : θ (Sum.inr 1) = Sum.inr 1)
    (hα' : ∀ x, α' (θ x) = θ (Sum.map α revFour x))
    (hτ : ∀ w, τ (τ w) = w) (hτu : τ u ≠ u) (hτv : τ v ≠ v) (huv' : τ u ≠ v) :
    StateCircles.numCircles α' (Sum.map τ fun i : ZMod 4 => 1 - i) =
      StateCircles.numCircles α (fun w => Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v w))) := by
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hθ3 : θ (Sum.inr 3) = Sum.inl u := by rw [← hθu, hθθ]
  have hθ2 : θ (Sum.inr 2) = Sum.inl v := by rw [← hθv, hθθ]
  have huv : u ≠ v := fun h => by
    rw [h, hθv] at hθu
    exact absurd (Sum.inr_injective hθu) (by decide)
  have hBu : τ v ≠ u := fun h => huv' (by rw [← h, hτ])
  have hAB : τ u ≠ τ v := fun h => huv (by rw [← hτ u, h, hτ])
  set τ' : W ⊕ ZMod 4 → W ⊕ ZMod 4 := Sum.map τ fun i : ZMod 4 => 1 - i with hτ'
  set τn : W → W := fun w => Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v w)) with hτn
  -- the new pairing
  have τn_u : τn u = v := by
    show Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v u)) = v
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hτu) huv, Equiv.swap_apply_left]
  have τn_v : τn v = u := by
    show Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v v)) = u
    rw [Equiv.swap_apply_right, hτ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hτu) huv]
  have τn_A : τn (τ u) = τ v := by
    show Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v (τ u))) = τ v
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hAB) hτv]
  have τn_B : τn (τ v) = τ u := by
    show Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v (τ v))) = τ u
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hAB) hτv, hτ, Equiv.swap_apply_right]
  have τn_w : ∀ w, w ≠ u → w ≠ v → w ≠ τ u → w ≠ τ v → τn w = τ w := by
    intro w h1 h2 h3 h4
    show Equiv.swap (τ u) v (τ (Equiv.swap (τ u) v w)) = τ w
    rw [Equiv.swap_apply_of_ne_of_ne h3 h2, Equiv.swap_apply_of_ne_of_ne
      (fun h => h1 (by rw [← hτ w, h, hτ])) (fun h => h4 (by rw [← h, hτ]))]
  -- the labelling
  let lab : W ⊕ ZMod 4 → W := Sum.elim (fun w => if w = u then τ u else if w = v then τ v else w)
    fun i => if i = 0 then τ u else if i = 1 then τ v else if i = 2 then v else u
  have lab0 : lab (Sum.inr 0) = τ u := by
    show (if (0 : ZMod 4) = 0 then τ u else if (0 : ZMod 4) = 1 then τ v
      else if (0 : ZMod 4) = 2 then v else u) = τ u
    exact if_pos rfl
  have lab1 : lab (Sum.inr 1) = τ v := by
    show (if (1 : ZMod 4) = 0 then τ u else if (1 : ZMod 4) = 1 then τ v
      else if (1 : ZMod 4) = 2 then v else u) = τ v
    rw [if_neg (by decide), if_pos rfl]
  have lab2 : lab (Sum.inr 2) = v := by
    show (if (2 : ZMod 4) = 0 then τ u else if (2 : ZMod 4) = 1 then τ v
      else if (2 : ZMod 4) = 2 then v else u) = v
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have lab3 : lab (Sum.inr 3) = u := by
    show (if (3 : ZMod 4) = 0 then τ u else if (3 : ZMod 4) = 1 then τ v
      else if (3 : ZMod 4) = 2 then v else u) = u
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have labu : lab (Sum.inl u) = τ u := by
    show (if u = u then τ u else if u = v then τ v else u) = τ u
    exact if_pos rfl
  have labv : lab (Sum.inl v) = τ v := by
    show (if v = u then τ u else if v = v then τ v else v) = τ v
    rw [if_neg (Ne.symm huv), if_pos rfl]
  have labw : ∀ w, w ≠ u → w ≠ v → lab (Sum.inl w) = w := by
    intro w h1 h2
    show (if w = u then τ u else if w = v then τ v else w) = w
    rw [if_neg h1, if_neg h2]
  have hlabj : ∀ w, lab (θ (Sum.inl w)) = w := by
    intro w
    by_cases hwu : w = u
    · rw [hwu, hθu, lab3]
    · by_cases hwv : w = v
      · rw [hwv, hθv, lab2]
      · rw [hθw w hwu hwv, labw w hwu hwv]
  have hstep : ∀ x, α' x = θ (Sum.map α revFour (θ x)) := fun x => by
    rw [← hα', hθθ]
  -- paths
  have e0 : (StateCircles.circleSetoid α' τ').r (Sum.inr 0) (Sum.inl u) := by
    have h := rel_fst α' τ' (Sum.inr 0)
    rw [hstep, hθ0] at h
    exact hθ3 ▸ h
  have e1 : (StateCircles.circleSetoid α' τ').r (Sum.inr 1) (Sum.inl v) := by
    have h := rel_fst α' τ' (Sum.inr 1)
    rw [hstep, hθ1] at h
    exact hθ2 ▸ h
  have e01 : (StateCircles.circleSetoid α' τ').r (Sum.inr 0) (Sum.inr 1) :=
    rel_snd α' τ' (Sum.inr 0)
  have e32 : (StateCircles.circleSetoid α' τ').r (Sum.inr 3) (Sum.inr 2) :=
    rel_snd α' τ' (Sum.inr 3)
  have euv : (StateCircles.circleSetoid α' τ').r (Sum.inl u) (Sum.inl v) :=
    rel_trans (rel_symm e0) (rel_trans e01 e1)
  have eτ : ∀ w, (StateCircles.circleSetoid α' τ').r (Sum.inl w) (Sum.inl (τ w)) :=
    fun w => rel_snd α' τ' (Sum.inl w)
  have hjA : θ (Sum.inl (τ u)) = Sum.inl (τ u) := hθw _ hτu huv'
  have hjB : θ (Sum.inl (τ v)) = Sum.inl (τ v) := hθw _ hBu hτv
  refine Contraction.numCircles_eq α' τ' α τn (fun w => θ (Sum.inl w)) lab hlabj (fun w => ?_)
    (fun w => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · have h3 := rel_fst α' τ' (θ (Sum.inl w))
    rw [hα'] at h3
    exact h3
  · by_cases hwu : w = u
    · rw [hwu, τn_u, hθu, hθv]
      exact e32
    by_cases hwv : w = v
    · rw [hwv, τn_v, hθu, hθv]
      exact rel_symm e32
    by_cases hwA : w = τ u
    · rw [hwA, τn_A, hjA, hjB]
      have h1 := eτ (τ u)
      rw [hτ] at h1
      exact rel_trans h1 (rel_trans euv (eτ v))
    by_cases hwB : w = τ v
    · rw [hwB, τn_B, hjA, hjB]
      have h1 := eτ (τ v)
      rw [hτ] at h1
      exact rel_trans h1 (rel_trans (rel_symm euv) (eτ u))
    rw [τn_w w hwu hwv hwA hwB, hθw w hwu hwv, hθw (τ w)
      (fun h => hwA (by rw [← h, hτ])) (fun h => hwB (by rw [← h, hτ]))]
    exact eτ w
  · rw [hstep]
    rcases hx : θ h with w | i
    · right; left
      have hh : h = θ (Sum.inl w) := by rw [← hx, hθθ]
      rw [Sum.map_inl, hlabj, hh, hlabj]
    · left
      have hh : h = θ (Sum.inr i) := by rw [← hx, hθθ]
      rcases h4 i with rfl | rfl | rfl | rfl
      · rw [hh, hθ0]
        show lab (θ (Sum.inr 3)) = _
        rw [hθ3, labu, lab0]
      · rw [hh, hθ1]
        show lab (θ (Sum.inr 2)) = _
        rw [hθ2, labv, lab1]
      · rw [hh, hθ2]
        show lab (θ (Sum.inr 1)) = _
        rw [hθ1, labv, lab1]
      · rw [hh, hθ3]
        show lab (θ (Sum.inr 0)) = _
        rw [hθ0, labu, lab0]
  · rcases h with w | i
    · show lab (Sum.inl (τ w)) = _ ∨ lab (Sum.inl (τ w)) = _ ∨ lab (Sum.inl (τ w)) = _
      by_cases hwu : w = u
      · left
        rw [hwu, labu, labw _ hτu huv']
      by_cases hwv : w = v
      · left
        rw [hwv, labv, labw _ hBu hτv]
      by_cases hwA : w = τ u
      · left
        rw [hwA, hτ, labu, labw _ hτu huv']
      by_cases hwB : w = τ v
      · left
        rw [hwB, hτ, labv, labw _ hBu hτv]
      right; right
      rw [labw w hwu hwv, τn_w w hwu hwv hwA hwB, labw (τ w)
        (fun h => hwA (by rw [← h, hτ])) (fun h => hwB (by rw [← h, hτ]))]
    · right; right
      rcases h4 i with rfl | rfl | rfl | rfl
      · show lab (Sum.inr 1) = _
        rw [lab1, lab0, τn_A]
      · show lab (Sum.inr 0) = _
        rw [lab1, lab0, τn_B]
      · show lab (Sum.inr 3) = _
        rw [lab3, lab2, τn_v]
      · show lab (Sum.inr 2) = _
        rw [lab3, lab2, τn_u]
  · rcases h with w | i
    · by_cases hwu : w = u
      · rw [hwu, labu, hjA]
        exact eτ u
      by_cases hwv : w = v
      · rw [hwv, labv, hjB]
        exact eτ v
      rw [labw w hwu hwv, hθw w hwu hwv]
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [lab0, hjA]
        exact rel_trans e0 (eτ u)
      · rw [lab1, hjB]
        exact rel_trans e1 (eτ v)
      · rw [lab2, hθv]
      · rw [lab3, hθu]

/-- **Four darts attached and joined horizontally, the two darts paired.**  With `θ` and `α'`
as in `TangleB.RawPD.numCircles_attach_vertical`, let the second map join the new darts `0` and `1`,
and `2` and `3`.  If `τ` is an involution that joins `u` to `v`, there is one more circle than
`α` and `τ` have: the circle through `u`, the new darts `0` and `1`, and `v`. -/
theorem numCircles_attach_horizontal_succ (α τ : W → W) (u v : W)
    (θ α' : W ⊕ ZMod 4 → W ⊕ ZMod 4)
    (hθθ : ∀ x, θ (θ x) = x)
    (hθu : θ (Sum.inl u) = Sum.inr 3) (hθv : θ (Sum.inl v) = Sum.inr 2)
    (hθw : ∀ w, w ≠ u → w ≠ v → θ (Sum.inl w) = Sum.inl w)
    (hθ0 : θ (Sum.inr 0) = Sum.inr 0) (hθ1 : θ (Sum.inr 1) = Sum.inr 1)
    (hα' : ∀ x, α' (θ x) = θ (Sum.map α revFour x))
    (hτ : ∀ w, τ (τ w) = w) (huv' : τ u = v) :
    StateCircles.numCircles α' (Sum.map τ fun i : ZMod 4 => 1 - i) =
      StateCircles.numCircles α τ + 1 := by
  classical
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hθ3 : θ (Sum.inr 3) = Sum.inl u := by rw [← hθu, hθθ]
  have hθ2 : θ (Sum.inr 2) = Sum.inl v := by rw [← hθv, hθθ]
  have hvu : τ v = u := by rw [← huv', hτ]
  set τ' : W ⊕ ZMod 4 → W ⊕ ZMod 4 := Sum.map τ fun i : ZMod 4 => 1 - i with hτ'
  -- the labelling
  let lab : W ⊕ ZMod 4 → Option W := Sum.elim (fun w => if w = u ∨ w = v then none else some w)
    fun i => if i = 2 then some v else if i = 3 then some u else none
  have lab0 : lab (Sum.inr 0) = none := by
    show (if (0 : ZMod 4) = 2 then some v else if (0 : ZMod 4) = 3 then some u else none) = none
    rw [if_neg (by decide), if_neg (by decide)]
  have lab1 : lab (Sum.inr 1) = none := by
    show (if (1 : ZMod 4) = 2 then some v else if (1 : ZMod 4) = 3 then some u else none) = none
    rw [if_neg (by decide), if_neg (by decide)]
  have lab2 : lab (Sum.inr 2) = some v := by
    show (if (2 : ZMod 4) = 2 then some v else if (2 : ZMod 4) = 3 then some u else none) = some v
    exact if_pos rfl
  have lab3 : lab (Sum.inr 3) = some u := by
    show (if (3 : ZMod 4) = 2 then some v else if (3 : ZMod 4) = 3 then some u else none) = some u
    rw [if_neg (by decide), if_pos rfl]
  have labu : lab (Sum.inl u) = none := by
    show (if u = u ∨ u = v then none else some u) = none
    exact if_pos (Or.inl rfl)
  have labv : lab (Sum.inl v) = none := by
    show (if v = u ∨ v = v then none else some v) = none
    exact if_pos (Or.inr rfl)
  have labw : ∀ w, w ≠ u → w ≠ v → lab (Sum.inl w) = some w := by
    intro w h1 h2
    show (if w = u ∨ w = v then none else some w) = some w
    exact if_neg (fun h => h.elim h1 h2)
  have hlabj : ∀ w, lab (θ (Sum.inl w)) = some w := by
    intro w
    by_cases hwu : w = u
    · rw [hwu, hθu, lab3]
    · by_cases hwv : w = v
      · rw [hwv, hθv, lab2]
      · rw [hθw w hwu hwv, labw w hwu hwv]
  have hstep : ∀ x, α' x = θ (Sum.map α revFour (θ x)) := fun x => by
    rw [← hα', hθθ]
  -- paths
  have e0 : (StateCircles.circleSetoid α' τ').r (Sum.inr 0) (Sum.inl u) := by
    have h := rel_fst α' τ' (Sum.inr 0)
    rw [hstep, hθ0] at h
    exact hθ3 ▸ h
  have e1 : (StateCircles.circleSetoid α' τ').r (Sum.inr 1) (Sum.inl v) := by
    have h := rel_fst α' τ' (Sum.inr 1)
    rw [hstep, hθ1] at h
    exact hθ2 ▸ h
  have e01 : (StateCircles.circleSetoid α' τ').r (Sum.inr 0) (Sum.inr 1) :=
    rel_snd α' τ' (Sum.inr 0)
  have e32 : (StateCircles.circleSetoid α' τ').r (Sum.inr 3) (Sum.inr 2) :=
    rel_snd α' τ' (Sum.inr 3)
  have eτ : ∀ w, (StateCircles.circleSetoid α' τ').r (Sum.inl w) (Sum.inl (τ w)) :=
    fun w => rel_snd α' τ' (Sum.inl w)
  refine Contraction.numCircles_eq_succ α' τ' α τ (fun w => θ (Sum.inl w)) lab (Sum.inl u) hlabj
    (fun w => ?_) (fun w => ?_) (fun h => ?_) (fun h => ?_) (fun h w hw => ?_) labu
    (fun h hh => ?_)
  · have h3 := rel_fst α' τ' (θ (Sum.inl w))
    rw [hα'] at h3
    exact h3
  · by_cases hwu : w = u
    · rw [hwu, huv', hθu, hθv]
      exact e32
    by_cases hwv : w = v
    · rw [hwv, hvu, hθu, hθv]
      exact rel_symm e32
    rw [hθw w hwu hwv, hθw (τ w)
      (fun h => hwv (by rw [← hτ w, h, huv'])) (fun h => hwu (by rw [← hτ w, h, hvu]))]
    exact eτ w
  · rw [hstep]
    rcases hx : θ h with w | i
    · have hh : h = θ (Sum.inl w) := by rw [← hx, hθθ]
      rw [Sum.map_inl, hlabj, hh, hlabj]
      exact Or.inr ⟨w, rfl, Or.inl rfl⟩
    · left
      have hh : h = θ (Sum.inr i) := by rw [← hx, hθθ]
      rcases h4 i with rfl | rfl | rfl | rfl
      · rw [hh, hθ0]
        show _ = lab (θ (Sum.inr 3))
        rw [hθ3, labu, lab0]
      · rw [hh, hθ1]
        show _ = lab (θ (Sum.inr 2))
        rw [hθ2, labv, lab1]
      · rw [hh, hθ2]
        show _ = lab (θ (Sum.inr 1))
        rw [hθ1, labv, lab1]
      · rw [hh, hθ3]
        show _ = lab (θ (Sum.inr 0))
        rw [hθ0, labu, lab0]
  · rcases h with w | i
    · show Contraction.LabStep α τ (lab (Sum.inl w)) (lab (Sum.inl (τ w)))
      by_cases hwu : w = u
      · left
        rw [hwu, huv', labu, labv]
      by_cases hwv : w = v
      · left
        rw [hwv, hvu, labu, labv]
      rw [labw w hwu hwv, labw (τ w)
        (fun h => hwv (by rw [← hτ w, h, huv'])) (fun h => hwu (by rw [← hτ w, h, hvu]))]
      exact Or.inr ⟨w, rfl, Or.inr rfl⟩
    · rcases h4 i with rfl | rfl | rfl | rfl
      · left
        show _ = lab (Sum.inr 1)
        rw [lab1, lab0]
      · left
        show _ = lab (Sum.inr 0)
        rw [lab1, lab0]
      · show Contraction.LabStep α τ _ (lab (Sum.inr 3))
        rw [lab3, lab2]
        exact Or.inr ⟨v, rfl, Or.inr (by rw [hvu])⟩
      · show Contraction.LabStep α τ _ (lab (Sum.inr 2))
        rw [lab3, lab2]
        exact Or.inr ⟨u, rfl, Or.inr (by rw [huv'])⟩
  · rcases h with w' | i
    · by_cases hwu : w' = u
      · rw [hwu, labu] at hw
        exact absurd hw (by simp)
      by_cases hwv : w' = v
      · rw [hwv, labv] at hw
        exact absurd hw (by simp)
      rw [labw w' hwu hwv] at hw
      obtain rfl := Option.some.inj hw
      rw [hθw w' hwu hwv]
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [lab0] at hw
        exact absurd hw (by simp)
      · rw [lab1] at hw
        exact absurd hw (by simp)
      · rw [lab2] at hw
        obtain rfl := Option.some.inj hw
        rw [hθv]
      · rw [lab3] at hw
        obtain rfl := Option.some.inj hw
        rw [hθu]
  · rcases h with w | i
    · by_cases hwu : w = u
      · rw [hwu]
      by_cases hwv : w = v
      · rw [hwv]
        exact rel_symm (rel_trans (rel_symm e0) (rel_trans e01 e1))
      rw [labw w hwu hwv] at hh
      exact absurd hh (by simp)
    · rcases h4 i with rfl | rfl | rfl | rfl
      · exact e0
      · exact rel_trans (rel_symm e01) e0
      · rw [lab2] at hh
        exact absurd hh (by simp)
      · rw [lab3] at hh
        exact absurd hh (by simp)

end Attach

section Swap

variable {a b : ℕ}

/-- A sum over the resolutions of a diagram with one more crossing, split along the resolution
at the last crossing. -/
theorem sum_snoc_bool {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → Bool) → M) :
    ∑ s' : Fin (n + 1) → Bool, F s' =
      ∑ s : Fin n → Bool, (F (Fin.snoc (α := fun _ => Bool) s true) +
        F (Fin.snoc (α := fun _ => Bool) s false)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

/-- The number of `1`-resolutions with one more crossing. -/
theorem card_filter_snoc_bool (n : ℕ) (s : Fin n → Bool) (bit : Bool) :
    (Finset.univ.filter fun c => Fin.snoc (α := fun _ => Bool) s bit c = true).card =
      (Finset.univ.filter fun c => s c = true).card + if bit then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The resolution at a crossing of `D` in the diagram with one more crossing. -/
theorem smooth_swap_castSucc (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front bit : Bool)
    (s : D.State) (x : D.Crossing × ZMod 4) :
    (D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s bit) (x.1.castSucc, x.2) =
      ((D.smooth s x).1.castSucc, (D.smooth s x).2) := by
  unfold smooth isOver
  simp only [swap_oddOver_castSucc, Fin.snoc_castSucc]
  split_ifs <;> rfl

/-- The resolution at the new crossing: the ends `0` and `3`, `1` and `2` are joined when the
bit of the new crossing is `front`, the ends `0` and `1`, `2` and `3` otherwise. -/
theorem smooth_swap_last (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front bit : Bool)
    (s : D.State) (i : ZMod 4) :
    (D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s bit)
        (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, if front = bit then revFour i else 1 - i) := by
  have key : ∀ (i : ZMod 4) (front bit : Bool),
      (if ((decide (i = 1 ∨ i = 3)) == front) = bit then i + 1 else i - 1) =
        if front = bit then revFour i else 1 - i := by decide
  unfold smooth isOver
  simp only [swap_oddOver_last, Fin.snoc_last]
  rw [← key]
  split_ifs <;> rfl

/-- The closed curves of a resolution of the diagram with one more crossing, counted on the darts
of `D` together with the four new ends. -/
theorem numCircles_swap_snoc (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front bit : Bool)
    (s : D.State) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) :
    StateCircles.numCircles (D.swap k hk front).edge
        (Sum.map ((D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s bit)) κ) =
      StateCircles.numCircles (D.swapEdge ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
        (Sum.map (Sum.map (D.smooth s) κ)
          fun i : ZMod 4 => if front = bit then revFour i else 1 - i) := by
  refine StateCircles.Contraction.numCircles_congr _ _ _ _ (snocDart D.numCrossings a b)
    (fun x => (D.swap_edge_snocDart k hk front x).symm) (fun x => ?_)
  rcases x with (x | p) | i
  · show (Sum.inl ((D.smooth s x).1.castSucc, (D.smooth s x).2) :
      (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = Sum.inl _
    rw [← smooth_swap_castSucc D k hk front bit s x]
    rfl
  · rfl
  · show (Sum.inl (Fin.last D.numCrossings, if front = bit then revFour i else 1 - i) :
      (Fin (D.numCrossings + 1) × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = Sum.inl _
    rw [← smooth_swap_last D k hk front bit s i]
    rfl

/-- The closed curves of a resolution of the diagram with one more crossing, in terms of the
closed curves of the resolution of `D`: the same number if the new crossing is resolved
vertically, and otherwise the number for the pairing with a cup and a cap at the two end points,
plus one if the pairing joins the two end points. -/
theorem numCircles_swap_snoc_eq (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front bit : Bool)
    (s : D.State) (κ : Perm (Fin a ⊕ Fin b)) (hκ : ∀ p, κ (κ p) = p) (hκf : ∀ p, κ p ≠ p) :
    StateCircles.numCircles (D.swap k hk front).edge
        (Sum.map ((D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s bit)) ⇑κ) =
      if front = bit then StateCircles.numCircles D.edge (Sum.map (D.smooth s) ⇑κ)
      else StateCircles.numCircles D.edge (Sum.map (D.smooth s)
          ⇑(TemperleyLiebB.cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) κ)) +
        if κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) = Sum.inl ⟨k + 1, hk⟩ then 1 else 0 := by
  rw [numCircles_swap_snoc]
  have hne := fin_mk_ne_succ hk
  have hθθ := swapRoles_swapRoles D.numCrossings a b hne
  have hθu := swapRoles_left D.numCrossings a b hne
  have hθv := swapRoles_right D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
  have hθw : ∀ w : D.Dart, w ≠ Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) →
      w ≠ Sum.inr (Sum.inl ⟨k + 1, hk⟩) →
      swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inl w) =
        Sum.inl w := fun w hu hv =>
    swapRoles_of_ne D.numCrossings a b _ _ (Sum.inl w) (fun e => hu (Sum.inl_injective e))
      (fun e => hv (Sum.inl_injective e)) (fun e => by cases e) (fun e => by cases e)
  have hθ0 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 0) =
      Sum.inr 0 :=
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))
  have hθ1 : swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Sum.inr 1) =
      Sum.inr 1 :=
    swapRoles_of_ne _ _ _ _ _ _ (fun e => by cases e) (fun e => by cases e)
      (fun e => absurd (Sum.inr_injective e) (by decide))
      (fun e => absurd (Sum.inr_injective e) (by decide))
  have hα' : ∀ x, D.swapEdge ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
      (swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ x) =
      swapRoles D.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
        (Sum.map D.edge revFour x) := fun x => by
    simp only [swapEdge, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hτ : ∀ w : D.Dart, Sum.map (D.smooth s) ⇑κ (Sum.map (D.smooth s) ⇑κ w) = w := by
    rintro (x | p)
    · exact congrArg Sum.inl (D.smooth_involutive s x)
    · exact congrArg Sum.inr (hκ p)
  by_cases hfb : front = bit
  · rw [if_pos hfb]
    have h1 : (fun i : ZMod 4 => if front = bit then revFour i else 1 - i) = ⇑revFour :=
      funext fun i => if_pos hfb
    rw [h1]
    exact numCircles_attach_vertical D.edge _ _ _ _ _ hθθ hθu hθv hθw hθ0 hθ1 hα'
  · rw [if_neg hfb]
    have h1 : (fun i : ZMod 4 => if front = bit then revFour i else 1 - i) = fun i => 1 - i :=
      funext fun i => if_neg hfb
    rw [h1]
    by_cases hj : κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) = Sum.inl ⟨k + 1, hk⟩
    · rw [if_pos hj]
      have h2 : TemperleyLiebB.cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) κ
          = κ := by
        unfold TemperleyLiebB.cupCapAt
        rw [hj, Equiv.swap_self]
        rfl
      rw [h2]
      exact numCircles_attach_horizontal_succ D.edge _ _ _ _ _ hθθ hθu hθv hθw hθ0 hθ1 hα' hτ
        (congrArg Sum.inr hj)
    · rw [if_neg hj, add_zero]
      have h2 : Sum.map (D.smooth s)
          ⇑(TemperleyLiebB.cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) κ) =
          fun w : D.Dart => Equiv.swap
            (Sum.map (D.smooth s) ⇑κ (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))
            (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
            (Sum.map (D.smooth s) ⇑κ (Equiv.swap
              (Sum.map (D.smooth s) ⇑κ (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))
              (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) w)) := by
        funext w
        rcases w with x | p
        · show Sum.inl (D.smooth s x) = Equiv.swap
              (Sum.inr (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))) (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
              (Sum.map (D.smooth s) ⇑κ (Equiv.swap
                (Sum.inr (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))) (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
                (Sum.inl x)))
          rw [Equiv.swap_apply_of_ne_of_ne (x := (Sum.inl x : D.Dart)) (fun e => by cases e)
            (fun e => by cases e), Sum.map_inl,
            Equiv.swap_apply_of_ne_of_ne (fun e => by cases e) (fun e => by cases e)]
        · show Sum.inr (Equiv.swap (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) (Sum.inl ⟨k + 1, hk⟩)
              (κ (Equiv.swap (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) (Sum.inl ⟨k + 1, hk⟩) p))) =
            Equiv.swap
              (Sum.inr (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))) (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
              (Sum.map (D.smooth s) ⇑κ (Equiv.swap
                (Sum.inr (κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))) (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
                (Sum.inr p)))
          rw [Sum.inr_injective.swap_apply, Sum.map_inr, Sum.inr_injective.swap_apply]
      rw [h2]
      exact numCircles_attach_horizontal D.edge _ _ _ _ _ hθθ hθu hθv hθw hθ0 hθ1 hα' hτ
        (fun e => hκf _ (Sum.inr_injective e)) (fun e => hκf _ (Sum.inr_injective e))
        (fun e => hj (Sum.inr_injective e))

/-- **The closed state sum of a diagram with one more crossing at two neighbouring bottom end
points.**  The resolution of the new crossing that keeps the two strands apart gives the state
sum of `D` for the same pairing; the other resolution gives the state sum of `D` for the pairing
with a cup and a cap at the two end points, and one more closed curve if the pairing joins the
two end points to each other. -/
theorem closedSum_swap (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (κ : Perm (Fin a ⊕ Fin b)) (hκ : ∀ p, κ (κ p) = p) (hκf : ∀ p, κ p ≠ p) :
    closedSum (D.swap k hk front) ⇑κ =
      (if front then -T (-1) else 1) * closedSum D ⇑κ +
        (if front then 1 else -T (-1)) *
          (if κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) = Sum.inl ⟨k + 1, hk⟩ then T 1 + T (-1)
            else 1) *
          closedSum D ⇑(TemperleyLiebB.cupCapAt (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)
            (Sum.inl ⟨k + 1, hk⟩) κ) := by
  have hsum : closedSum (D.swap k hk front) ⇑κ = ∑ s : D.State,
      ((-T (-1)) ^ (Finset.univ.filter fun c =>
            Fin.snoc (α := fun _ => Bool) s true c = true).card *
          (T 1 + T (-1)) ^ (D.loops + StateCircles.numCircles (D.swap k hk front).edge
            (Sum.map ((D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s true)) ⇑κ)) +
        (-T (-1)) ^ (Finset.univ.filter fun c =>
            Fin.snoc (α := fun _ => Bool) s false c = true).card *
          (T 1 + T (-1)) ^ (D.loops + StateCircles.numCircles (D.swap k hk front).edge
            (Sum.map ((D.swap k hk front).smooth (Fin.snoc (α := fun _ => Bool) s false)) ⇑κ))) :=
    sum_snoc_bool D.numCrossings _
  rw [hsum]
  unfold closedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_filter_snoc_bool, card_filter_snoc_bool,
    numCircles_swap_snoc_eq D k hk front true s κ hκ hκf,
    numCircles_swap_snoc_eq D k hk front false s κ hκ hκf]
  by_cases hj : κ (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) = Sum.inl ⟨k + 1, hk⟩
  · rw [if_pos hj, if_pos hj]
    cases front
    · simp only [Bool.false_eq_true, if_true, if_false, add_zero]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, add_zero]
      ring
  · rw [if_neg hj, if_neg hj]
    cases front
    · simp only [Bool.false_eq_true, if_true, if_false, add_zero]
      ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, add_zero]
      ring

end Swap

end RawPD

end TangleB
