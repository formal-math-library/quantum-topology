/-
The orientation matrix of a dart pattern at a boundary dart.
-/
import Canon.Lemmas.Surface.DartPattern.OrientationKernel

/-!
# The orientation matrix at a boundary edge

At a vertex, a boundary edge comes before all other edges at its one end and after all of them at
its other end. So an entry of the orientation matrix in the column of a boundary edge is the number
of ends of the other edge at the vertex at which the boundary edge ends, less the number of its ends
at the vertex at which the boundary edge starts.

## Main results

* `Surface.DartPattern.IsLabelling.ori_apply_lab_of_bdry`.
-/

open Finset

namespace Surface.DartPattern

variable {D E ι : Type*} {P : DartPattern D} {lab : D → E}

/-- The corners of the class of the last corner at a vertex come before it. -/
theorem before_nx_of_eqvGen_of_bdry {o c : D} (ho : P.tw o = o)
    (h : Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) (P.nx o) c) :
    P.Before c (P.nx o) := by
  suffices ∀ a b, Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) a b →
      (P.Before a (P.nx o) ↔ P.Before b (P.nx o)) from (this _ c h).1 (before_refl P _)
  intro a b hab
  induction hab with
  | rel p q hpq =>
    obtain ⟨hp, rfl⟩ := hpq
    refine ⟨fun h => (before_rot_iff hp).2 (.inr h), fun h => ?_⟩
    refine ((before_rot_iff hp).1 h).resolve_left fun h => P.tw_tw_ne hp ?_
    rw [← P.nx.injective h, ho]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable [Fintype D] [DecidableEq E]

open Classical in
/-- The ends of a label at the vertex at which a boundary dart ends: the end of the boundary dart,
if it has the label, and the darts that start at or before the last corner. -/
theorem IsLabelling.ends_at_nx_eq (hlab : IsLabelling P lab) {g : D → ι}
    (hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q) {o : D} (ho : P.tw o = o)
    (hsep : ∀ c, g c = g (P.nx o) → P.Before c (P.nx o)) (d : D) :
    ((if g d = g (P.nx o) then 1 else 0) + if g (P.nx d) = g (P.nx o) then 1 else 0 : ℤ) =
      ind (lab o) (lab d) + startsBefore P lab (lab d) (P.nx o) := by
  have hstart : startsBefore P lab (lab d) (P.nx o) =
      ∑ e, ind (lab e) (lab d) * if g e = g (P.nx o) then 1 else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_congr ⟨fun h => h.apply_eq hg, hsep c⟩ rfl rfl, mul_ite, mul_one, mul_zero]
  rw [hstart]
  by_cases hd : P.tw d = d
  · rw [hlab.sum_ind_of_bdry hd, add_comm]
    congr 1
    by_cases h : g (P.nx d) = g (P.nx o)
    · rw [if_pos h, ← P.nx.injective ((before_nx_iff_of_bdry hd).1 (hsep _ h)), ind_self]
    · rw [if_neg h, ind_of_ne fun h' => ?_]
      rcases (hlab d o).1 h'.symm with rfl | rfl
      exacts [h rfl, h (by rw [hd])]
  · rw [hlab.sum_ind_of_interior hd, ind_of_ne fun h => ?_, zero_add, ← P.rot_tw d,
      hg _ (P.tw_tw_ne hd)]
    rcases (hlab d o).1 h.symm with rfl | rfl
    exacts [hd ho, P.tw_tw_ne hd ho]

open Classical in
/-- **The orientation matrix at a boundary dart** counts the ends at the vertex at which the dart
ends, less those at the vertex at which it starts. -/
theorem IsLabelling.ori_apply_lab_of_bdry (hlab : IsLabelling P lab) {g : D → ι}
    (hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q) {o : D} (ho : P.tw o = o)
    (hsep : ∀ c, g c = g o → P.Before o c) (hsep' : ∀ c, g c = g (P.nx o) → P.Before c (P.nx o))
    (d : D) :
    ori P lab (lab d) (lab o) =
      ((if g d = g (P.nx o) then 1 else 0) + if g (P.nx d) = g (P.nx o) then 1 else 0) -
        ((if g d = g o then 1 else 0) + if g (P.nx d) = g o then 1 else 0) := by
  rw [hlab.ends_at_eq hg ho hsep, hlab.ends_at_nx_eq hg ho hsep', ori_apply, sum_ind_nx_nx,
    hlab.sum_ind_of_bdry ho, hlab.sum_ind_of_bdry ho]
  ring

end Surface.DartPattern
