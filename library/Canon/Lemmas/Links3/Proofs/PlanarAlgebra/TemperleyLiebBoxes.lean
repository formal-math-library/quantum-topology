import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.Lemmas.TemperleyLieb.ShadedStack
import Canon.Published3.PlanarAlgebra.ElementaryOperations

/-!
# Temperley–Lieb boxes and the Temperley–Lieb planar algebra

The boxes of the Temperley–Lieb calculus are the elements of all spaces of the Temperley–Lieb planar
algebra together.  For a real loop value, caps, insertions, cups and the reflection of boxes are the
elementary operations and the involution of the planar algebra.  Caps, insertions and cups beyond
the last point of a box, which the planar algebra does not have, are zero.

## Main results

* `Published3.Links.TemperleyLiebBoxes.iSup_range_boxEmb`: the elements of the planar algebra span
  the boxes.
* `Published3.Links.TemperleyLiebBoxes.boxCap_eq`, `boxIns_eq`, `boxCup_eq`, `boxAdj_eq`: the
  operations agree.
-/

namespace Published3.Links.TemperleyLiebBoxes

open TemperleyLiebB _root_.ShadedPlanar

variable (δ : ℝ) {s : Bool} {n m p : ℕ}

/-- Boxes have an even number of points, so they are sums of elements of the planar algebra. -/
theorem iSup_range_boxEmb : ⨆ n, LinearMap.range (boxEmb (2 * n)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single e r =>
    obtain ⟨m, D⟩ := e
    obtain ⟨n, hn⟩ := Diagram.even_add D
    obtain rfl : m = 2 * n := by omega
    exact Submodule.mem_iSup_of_mem n ⟨_, boxEmb_single D r⟩

/-- A cap beyond the last point of a box is zero. -/
theorem boxCap_eq_zero (h : 2 * n < p + 2) (x : Diagram 0 (2 * n) →₀ ℂ) :
    boxCap δ p (boxEmb (2 * n) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single D r =>
    rw [boxEmb_single]
    cases n with
    | zero => simp [boxCap]
    | succ n =>
      have h' : ¬ p ≤ 2 * n := by omega
      simp [boxCap, h', Nat.mul_succ]

/-- An insertion beyond the last point of a box is zero. -/
theorem boxIns_eq_zero (h : 2 * n < p) (x : Diagram 0 (2 * n) →₀ ℂ) (y : Boxes) :
    boxIns δ p y (boxEmb (2 * n) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', add_zero]
  | single D r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', add_zero]
    | single E t => simp [boxEmb_single, boxIns, h.not_ge]

/-- **Caps.**  The cap at the places `p` and `p + 1` of a box joins these marked points. -/
theorem boxCap_eq (hp : p ≤ 2 * n) (x : TemperleyLiebSpace (s, n + 1)) :
    boxCap δ p (boxEmb (2 * (n + 1)) x) =
      boxEmb (2 * n) (ShadedPlanar.cap (temperleyLieb δ) (some ⟨p, Nat.lt_succ_of_le hp⟩) x) := by
  refine Eq.trans ?_ (boxEmb_stackWord δ (fun _ => x) _
    (ShadedPlanar.capTangle s n (some ⟨p, Nat.lt_succ_of_le hp⟩)).valid _).symm
  exact congrArg (boxCap δ p) (boxIns_unit δ x).symm

/-- **Insertions.**  The insertion of a box after `p` points of another one is that of the planar
algebra. -/
theorem boxIns_eq (hp : p ≤ 2 * n) (x : TemperleyLiebSpace (s, n))
    (y : TemperleyLiebSpace (shade s p, m)) :
    boxIns δ p (boxEmb (2 * m) y) (boxEmb (2 * n) x) =
      boxEmb (2 * (n + m)) (ShadedPlanar.insert (temperleyLieb δ) p hp x y) := by
  refine Eq.trans ?_ (boxEmb_stackWord δ _ _ (ShadedPlanar.insertTangle s n m p hp).valid _).symm
  exact congrArg (boxIns δ p (boxEmb (2 * m) y)) (boxIns_unit δ x).symm

/-- **Cups.**  The cup after `p` points of a box is the new arc of the planar algebra. -/
theorem boxCup_eq (hp : p ≤ 2 * n) (x : TemperleyLiebSpace (s, n)) :
    boxCup δ p (boxEmb (2 * n) x) =
      boxEmb (2 * (n + 1)) (ShadedPlanar.cup (temperleyLieb δ) p hp x) := by
  refine Eq.trans ?_ (boxEmb_stackWord δ (fun _ => x) _ (ShadedPlanar.cupTangle s n p hp).valid
    _).symm
  exact congrArg (boxCup δ p) (boxIns_unit δ x).symm

/-- **The reflection** of a box is the involution of the planar algebra. -/
theorem boxAdj_eq (x : TemperleyLiebSpace (s, n)) :
    boxAdj (boxEmb (2 * n) x) = boxEmb (2 * n) ((temperleyLieb δ).star x) :=
  (boxEmb_star δ x).symm

end Published3.Links.TemperleyLiebBoxes
