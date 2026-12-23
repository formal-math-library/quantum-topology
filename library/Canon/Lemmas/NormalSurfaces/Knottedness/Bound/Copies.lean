/-
Signed copies of the curves of a carrier.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier

/-!
# Signed copies of curves

A signing of the copies that changes along arcs and edges and at opposite positions of glued
edges makes their pattern two-sided.  A pattern without returning arcs has one copy of each of
its points.

## Main results

* `PatternedComplex.Carrier.isCoorientation_blow`, `PatternedComplex.Carrier.signedCount_blow`.
* `PatternedComplex.Pattern.blow_one`: one copy of each point is the pattern again.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Carrier

variable {R : C.Carrier} {w : Point R.count → ℕ}

/-- The copies of an earlier point of a dart end before those of a later one begin. -/
theorem copyStart_add_le {p q : Point R.count} (h₁ : p.1 = q.1) (h₂ : p.2.1 < q.2.1) :
    R.copyStart w p + w p ≤ R.copyStart w q := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  subst h₁
  have hsub : insert i (Finset.univ.filter fun k => k < i) ⊆
      Finset.univ.filter fun k => k < j := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact h₂
    · exact lt_trans hk h₂
  have hle := Finset.sum_le_sum_of_subset (f := fun k => w ⟨d, k⟩) hsub
  rw [Finset.sum_insert (by simp)] at hle
  simp only [copyStart]
  omega

/-- The signed number of copies on a dart. -/
theorem signedCount_blow (h : R.SolvesMatching w)
    (σ : (Σ p : Point R.count, Fin (w p)) → Bool) (d : Fin C.size) :
    (blow h).signedCount (σ ∘ (R.copyPoint w).symm) d =
      ∑ i : Fin (R.count d), ∑ c : Fin (w ⟨d, i⟩), Pattern.sideSign (σ ⟨⟨d, i⟩, c⟩) := by
  rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (R.count d)))
    (fun i => (Finset.univ : Finset (Fin (w ⟨d, i⟩))))
    (fun x => Pattern.sideSign (σ ⟨⟨d, x.1⟩, x.2⟩))]
  refine (Fintype.sum_equiv (finSigmaFinEquiv (n := fun i => w ⟨d, i⟩)) _ _ fun x => ?_).symm
  show _ = Pattern.sideSign (σ ((R.copyPoint w).symm (R.copyPoint w ⟨⟨d, x.1⟩, x.2⟩)))
  rw [Equiv.symm_apply_apply]

/-- **A signing of the copies coorientates them**, when it changes along arcs and edges and at
opposite positions of glued edges. -/
theorem isCoorientation_blow (h : R.SolvesMatching w)
    {σ : (Σ p : Point R.count, Fin (w p)) → Bool}
    (harc : ∀ x, σ (arcCopy h.toIsWeight x) = !σ x)
    (hflip : ∀ p c, σ ⟨R.flipPoint p, Fin.cast (h.flip p).symm c.rev⟩ = !σ ⟨p, c⟩)
    (hglue : ∀ x y, C.kind x.1.1 = .glued → y.1.1 = C.glue x.1.1 →
      (R.copyPoint w x).2.1 + (R.copyPoint w y).2.1 + 1 = R.blownCount w x.1.1 → σ y = !σ x) :
    (blow h).IsCoorientation (σ ∘ (R.copyPoint w).symm) where
  flip p := by
    obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    rw [flipPoint_blow_copyPoint]
    show σ ((R.copyPoint w).symm _) = !σ ((R.copyPoint w).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hflip p c
  arc p := by
    obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    rw [blow_arc_copyPoint]
    show σ ((R.copyPoint w).symm _) = !σ ((R.copyPoint w).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact harc ⟨p, c⟩
  glue p hp := by
    obtain ⟨x, rfl⟩ := (R.copyPoint w).surjective p
    obtain ⟨y, hy⟩ := (R.copyPoint w).surjective ((blow h).gluePoint (R.copyPoint w x))
    have h₁ : y.1.1 = C.glue x.1.1 := by
      rw [← R.copyPoint_fst w y.1 y.2, hy]
      exact (blow h).fst_gluePoint _
    rw [← hy]
    show σ ((R.copyPoint w).symm _) = !σ ((R.copyPoint w).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine hglue x y hp h₁ ?_
    rw [hy, (blow h).val_gluePoint hp]
    have : (R.copyPoint w x).2.1 < R.blownCount w x.1.1 := (R.copyPoint w x).2.2
    show _ + (R.blownCount w x.1.1 - 1 - _) + 1 = _
    omega

end Carrier

namespace Pattern

variable (P : C.Pattern)

/-- One copy of each point solves the matching. -/
theorem solvesMatching_one (hA : IsArcSystem P.arc) :
    (P.selfCarrier hA).SolvesMatching fun _ => 1 where
  arc _ := rfl
  flip _ := rfl
  matching d hd e := by
    classical
    simp only [Carrier.pairWeight, Finset.sum_const, smul_eq_mul, mul_one]
    show (Finset.univ.filter fun i : Fin (P.count d) => (P.arc ⟨d, i⟩).1 = e).card =
      (Finset.univ.filter fun i : Fin (P.count (C.glue d)) =>
        (P.arc ⟨C.glue d, i⟩).1 = C.glue e).card
    refine Finset.card_equiv (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨C.glue d, (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) i⟩ : Point P.count) =
      P.gluePoint ⟨d, i⟩ from Point.ext_val (P.fst_gluePoint ⟨d, i⟩).symm (by
        rw [P.val_gluePoint hd]
        have := i.2
        simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
        omega), P.arc_gluePoint, fst_gluePoint, C.glue.apply_eq_iff_eq]

/-- One copy of each point is the pattern again. -/
theorem blow_one (hA : IsArcSystem P.arc) : Carrier.blow (P.solvesMatching_one hA) = P := by
  refine eq_of_arcNumber (Carrier.isArcSystem_blownArc _) hA
    (funext fun d => by simp [Carrier.blownCount, selfCarrier]) fun d e => ?_
  refine (Carrier.arcNumber_blownArc _ d e).trans ?_
  simp only [Carrier.pairWeight, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
