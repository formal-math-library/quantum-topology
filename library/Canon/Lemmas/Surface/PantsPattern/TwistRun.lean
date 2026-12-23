/-
The twist along the push-off of a curve of a pants pattern: the run of corners.
-/
import Canon.Lemmas.Surface.PantsPattern.PushOff
import Canon.Lemmas.Surface.VertexSlide.TwistItinerary

/-!
# The twist along the push-off of a curve of a pants pattern

Five corners of a pair of pants `p` of a pants pattern meet at the vertex on its boundary curve
at the port `j`: the two corners of the hole triangle of the port, at the ends of the loop, and
three corners in between.  These three corners are a run in the sense of
`Surface.IsTwistRun`, from one end of the loop to the other, and the closed curve of that
file — one arc around each of them and one around the far corner of the hole triangle — is the
push-off of the curve into `p` (`Surface.PantsPattern.pushOffCorners`).  So the lemmas on the
twist around a loop edge (`Canon/Lemmas/Surface/VertexSlide/TwistStates.lean`,
`Canon/Lemmas/Surface/VertexSlide/TwistItinerary.lean`) apply to the twist around the push-off.

## Main results

* `Surface.PantsPattern.isTwistRun`: the run of the push-off.
* `Surface.PantsPattern.twistNumbers_portCorner`,
  `Surface.PantsPattern.twistNumbers_add_portCorner`: the corner numbers and the numbers of
  points after the twist are the old ones plus the numbers of the push-off, once for every
  point on the loop.
* `Surface.PantsPattern.isTwistRun_of_side_eq`,
  `Surface.PantsPattern.ncard_sideParams_eq_twistNumbers`: the same for an ideal triangulation
  with the sides of the pattern, and for a subset given by its numbers of points on the edges.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- The corner permutation moves along the five corners of a pair of pants at a port. -/
theorem cornerPerm_pow_portCorner (p : P) (j : Fin 3) (n : ℕ) :
    ∀ i i' : Fin 5, (i : ℕ) + n = i' →
      (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ n) (Q.portCorner p j i) =
        Q.portCorner p j i' := by
  induction n with
  | zero =>
    intro i i' h
    rw [pow_zero, Equiv.Perm.one_apply, Fin.ext (by omega : (i : ℕ) = i')]
  | succ n ih =>
    intro i i' h
    have h1 : (i : ℕ) + n < 4 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih i ⟨i + n, by omega⟩ rfl]
    have h2 := Q.cornerPerm_portCorner_castSucc p j ⟨i + n, h1⟩
    rw [Fin.castSucc_mk, Fin.succ_mk] at h2
    rw [h2]
    exact congrArg (Q.portCorner p j) (Fin.ext (show (i : ℕ) + n + 1 = i' by omega))

/-- No corner of a pair of pants at a port is the far corner of the hole triangle of the
port. -/
theorem localCorner_ne_apex :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 5), localCorner c j i ≠ (inr j, 0) := by
  decide

/-- **The run of the push-off.**  The three middle corners of a pair of pants at a port run
from one end of the loop in the hole triangle of the port to the other; when no arc of the
corner numbers `x` goes around the corner of the hole triangle at the start of the loop, the
arcs across the loop can be twisted around the push-off of the curve. -/
theorem isTwistRun (p : P) (j : Fin 3) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (h0 : x (p, inr j) 1 = 0) :
    IsTwistRun (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x (Q.portCorner p j 1) 3
      (p, inr j) 1 where
  le := by rw [minimalPeriod_cornerPerm]; norm_num
  inv := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (Q.cornerPerm_pow_portCorner p j 1 0 1 rfl).symm
  pow := Q.cornerPerm_pow_portCorner p j 3 1 4 rfl
  apex := fun i hi h1 => by
    rw [Q.cornerPerm_pow_portCorner p j i 1 ⟨1 + i, by omega⟩ rfl] at h1
    exact localCorner_ne_apex (Q.colour p) j _
      (Prod.ext (congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.2) h1)
        (congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.2) h1))
  zero := h0

/-- **The corner numbers after the twist around the push-off**: the old numbers plus as many
copies of the corner numbers of the push-off as there are points on the loop. -/
theorem twistNumbers_portCorner (p : P) (j : Fin 3) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ)
    (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    twistNumbers (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x (Q.portCorner p j 1) 3
        (p, inr j) 1 f k =
      x f k + x (p, inr j) 2 * Q.pushOffCorners p j f k := by
  classical
  have h1 : ((∃ i < 3, (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ i)
        (Q.portCorner p j 1) = (f, k)) ∨ (f, k) = ((p, inr j), 1 + 2)) ↔
      ((f, k) = Q.portCorner p j 1 ∨ (f, k) = Q.portCorner p j 2 ∨ (f, k) = Q.portCorner p j 3 ∨
        (f, k) = ((p, inr j), 0)) := by
    constructor
    · rintro (⟨i, hi, hq⟩ | h2)
      · interval_cases i
        · exact Or.inl (hq.symm.trans (Q.cornerPerm_pow_portCorner p j 0 1 1 rfl))
        · exact Or.inr (Or.inl (hq.symm.trans (Q.cornerPerm_pow_portCorner p j 1 1 2 rfl)))
        · exact Or.inr (Or.inr (Or.inl
            (hq.symm.trans (Q.cornerPerm_pow_portCorner p j 2 1 3 rfl))))
      · exact Or.inr (Or.inr (Or.inr h2))
    · rintro (h2 | h2 | h2 | h2)
      · exact Or.inl ⟨0, by norm_num, (Q.cornerPerm_pow_portCorner p j 0 1 1 rfl).trans h2.symm⟩
      · exact Or.inl ⟨1, by norm_num, (Q.cornerPerm_pow_portCorner p j 1 1 2 rfl).trans h2.symm⟩
      · exact Or.inl ⟨2, by norm_num, (Q.cornerPerm_pow_portCorner p j 2 1 3 rfl).trans h2.symm⟩
      · exact Or.inr h2
  rw [twistNumbers, pushOffCorners_eq_ite]
  by_cases hC : (∃ i < 3, (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ i)
      (Q.portCorner p j 1) = (f, k)) ∨ (f, k) = ((p, inr j), 1 + 2)
  · rw [if_pos hC, if_pos (h1.1 hC), mul_one]
    rfl
  · rw [if_neg hC, if_neg fun h2 => hC (h1.2 h2), mul_zero]

/-- **The numbers of points after the twist around the push-off**: on every side, the old
number plus the number of points on the loop times the number of points of the push-off. -/
theorem twistNumbers_add_portCorner (p : P) (j : Fin 3) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ)
    (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    ((twistNumbers (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x (Q.portCorner p j 1)
          3 (p, inr j) 1 f k +
        twistNumbers (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
          (Q.portCorner p j 1) 3 (p, inr j) 1 f (k + 1) : ℕ) : ℤ) =
      (x f k + x f (k + 1) : ℕ) + x (p, inr j) 2 * pushOffNumbers p j (Q.side f k) := by
  rw [twistNumbers_portCorner, twistNumbers_portCorner, pushOffNumbers_side]
  push_cast
  ring

/-- The side which starts at one of the last four corners of a pair of pants at a port is the
partner of the side which ends at the corner before it. -/
theorem partner_portCorner_succ (p : P) (j : Fin 3) (i : Fin 4) :
    partner Q.side (Q.portCorner p j i.succ).1 (Q.portCorner p j i.succ).2 =
      ((Q.portCorner p j i.castSucc).1, (Q.portCorner p j i.castSucc).2 + 2) := by
  rw [← Q.cornerPerm_portCorner_castSucc p j i]
  exact partner_cornerPerm _ _ _

/-! ### Triangulations with the sides of the pattern -/

/-- The run of the push-off, for a labelling of the sides of the triangles which is that of the
pants pattern. -/
theorem isTwistRun_of_side_eq {side : P × (Bool ⊕ Fin 3) → Fin 3 → Γ ⊕ P × Fin 3 × Bool}
    (hside : side = Q.side) (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (p : P) (j : Fin 3) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} (h0 : x (p, inr j) 1 = 0) :
    IsTwistRun (cornerPerm hs hb) x (Q.portCorner p j 1) 3 (p, inr j) 1 := by
  subst hside
  exact Q.isTwistRun p j h0

/-- **The numbers of points after the twist around the push-off, from the edge numbers.**
Let `lam` be an ideal triangulation with the sides of the pants pattern `Q`, and `C` a subset
whose numbers of points on the sides come from the corner numbers `x`.  If a subset `C'` has on
every edge as many points as `C` and, for every point of `C` on the loop of the hole triangle
of the port `j` of the pair of pants `p`, as many as the push-off of the curve into `p`, then
its numbers of points on the sides come from the corner numbers after the twist. -/
theorem ncard_sideParams_eq_twistNumbers {S : Type*} [TopologicalSpace S]
    {lam : IdealTriangulation S (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hside : lam.side = Q.side) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (p : P) (j : Fin 3)
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} {C C' : Set S}
    (hx : ∀ g k, (lam.sideParams C g k).ncard = x g k + x g (k + 1))
    (hC' : ∀ e, ((C' ∩ lam.edgeSet e).ncard : ℤ) =
      (C ∩ lam.edgeSet e).ncard + x (p, inr j) 2 * pushOffNumbers p j e)
    (g : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    (lam.sideParams C' g k).ncard =
      twistNumbers (cornerPerm lam.sideLeTwo hb) x (Q.portCorner p j 1) 3 (p, inr j) 1 g k +
        twistNumbers (cornerPerm lam.sideLeTwo hb) x (Q.portCorner p j 1) 3 (p, inr j) 1 g
          (k + 1) := by
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    Equiv.ext fun c => by rw [cornerPerm_apply, cornerPerm_apply, hside]
  have h1 := Q.twistNumbers_add_portCorner p j x g k
  have h2 := hC' (lam.side g k)
  rw [← IdealTriangulation.ncard_sideParams, ← IdealTriangulation.ncard_sideParams, hx,
    hside] at h2
  rw [hσ]
  exact_mod_cast h2.trans h1.symm

end PantsPattern

end Surface
