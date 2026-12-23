/-
The weights that the meetings with a ray give to the arcs of a diagram read off curves.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Canon.Lemmas.Reidemeister.Weighted.Moves

/-!
# Alternating sums of meetings along a ray

Let signed Gauss data be read off a family of closed curves and let finitely many points of the
circles, not passages, be listed: the meetings of the shadow with a path, in their order along
the path.  The arc out of a passage gets the alternating sum of the meetings that lie on it, and
so does a curve without passages.  For the shadow of a link in the thickened annulus and a ray
from the axis these are the weights by which the annular grading is defined.

## Main definitions

* `Reidemeister.IsRayHits`: the meetings of a plane diagram with a ray, all transversal, listed
  by their distance from the origin.
* `Reidemeister.ArcContains`: a point of the circles lies on the arc out of a passage.
* `Reidemeister.arcHitWeight`, `Reidemeister.circleHitWeight`: the alternating sums on an arc and
  on a circle.
* `Reidemeister.GaussReadOff.hitCode`: the weighted code of Gauss data and a list of meetings.
-/

open scoped Manifold

namespace Reidemeister

variable {κ : Type*} {N : ℕ}

/-- The points `x m` of the circles are the meetings of the plane diagram `P` with the open ray of
direction `α`, listed by their distance from the origin, and all of them are transversal. -/
structure IsRayHits {k : ℕ} (P : Diagram.PlaneDiagram k) (α : ℝ) (x : Fin N → Fin k × ℝ) :
    Prop where
  /-- The meetings are listed by their distance from the origin. -/
  strictMono : StrictMono fun m => ‖P (x m).1 (x m).2‖
  /-- Every listed point is on the ray. -/
  onRay : ∀ m, ∃ r > 0, P (x m).1 (x m).2 = Diagram.AnnularPD.rayPoint α r
  /-- Every point on the ray is listed. -/
  exhaust : ∀ i t, (∃ r > 0, P i t = Diagram.AnnularPD.rayPoint α r) →
    ∃ m, Diagram.SameParam i (x m).1 t (x m).2
  /-- The ray is transversal to the diagram. -/
  transversal : ∀ m,
    Diagram.planeDet (deriv (P (x m).1) (x m).2) (P (x m).1 (x m).2) ≠ 0

/-- The point `y` of the circles lies on the arc out of the passage `q`, for passages at the
points `p`: it is on the circle of `p q`, and one of its copies is met after `p q` with no copy
of a passage in between or at the same place. -/
def ArcContains {Q : Type*} (T : κ → ℝ) (p : Q → κ × ℝ) (q : Q) (y : κ × ℝ) : Prop :=
  y.1 = (p q).1 ∧ ∃ j : ℤ, (p q).2 < y.2 + j * T (p q).1 ∧
    ∀ (c : Q) (l : ℤ), (p c).1 = (p q).1 →
      ¬ ((p q).2 < (p c).2 + l * T (p q).1 ∧
        (p c).2 + l * T (p q).1 ≤ y.2 + j * T (p q).1)

open Classical in
/-- The alternating sum of the listed points on the arc out of the passage `q`. -/
noncomputable def arcHitWeight {Q : Type*} (T : κ → ℝ) (p : Q → κ × ℝ) (x : Fin N → κ × ℝ)
    (q : Q) : ℤ :=
  ∑ m : Fin N, if ArcContains T p q (x m) then (-1) ^ (m : ℕ) else 0

open Classical in
/-- The alternating sum of the listed points on the circle `i`. -/
noncomputable def circleHitWeight (x : Fin N → κ × ℝ) (i : κ) : ℤ :=
  ∑ m : Fin N, if (x m).1 = i then (-1) ^ (m : ℕ) else 0

open Classical in
/-- The alternating sums on the circles without passages. -/
noncomputable def loopHitWeights [Fintype κ] {Q : Type*} (p : Q → κ × ℝ) (x : Fin N → κ × ℝ) :
    Multiset ℤ :=
  ({i | ∀ q, (p q).1 ≠ i} : Finset κ).val.map (circleHitWeight x)

namespace GaussReadOff

variable {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℕ}
  {pt : Fin n → Bool → κ × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
  {loops : ℕ}

/-- One alternating sum for every component without crossings. -/
theorem card_loopHitWeights [Fintype κ] (h : GaussReadOff T γ pt sgn nxt loops)
    (x : Fin N → κ × ℝ) :
    (loopHitWeights (fun q : Fin n × Bool => pt q.1 q.2) x).card = h.toGaussCode.loops := by
  classical
  rw [loopHitWeights, Multiset.card_map, toGaussCode_loops, h.loops_eq, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card]
  congr 2
  ext i
  simp

/-- **The weighted code of Gauss data and a list of meetings.** -/
noncomputable def hitCode [Fintype κ] (h : GaussReadOff T γ pt sgn nxt loops)
    [h.toGaussCode.Planar] (x : Fin N → κ × ℝ) : WeightedCode ℤ where
  n := n
  code := h.toGaussCode
  planar := inferInstance
  weight := arcHitWeight T (fun q : Fin n × Bool => pt q.1 q.2) x
  loopWeight := loopHitWeights (fun q : Fin n × Bool => pt q.1 q.2) x
  card_loopWeight := h.card_loopHitWeights x

end GaussReadOff

end Reidemeister
