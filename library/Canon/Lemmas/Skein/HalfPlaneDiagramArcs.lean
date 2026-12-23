/-
Two arcs of the half-plane as positively ordered stated diagrams.
-/
import Canon.Lemmas.Skein.DiagramClass.BoundaryLine
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs

/-!
# The trivial arc and the exchange arc of the half-plane are diagrams

The standard trivial arc (`Skein.returnTangle`) and the exchange arc (`Skein.exchangeArc`) of the
thickened half-plane are vertical bands over embedded arcs, so they stand in diagram position,
and their higher end comes later along the boundary, so they are positively ordered.

## Main statements

* `Skein.isDiagramPosition_returnArc`, `Skein.isDiagramPosition_exchangeArc`: the bands of the
  two arcs stand in diagram position.
* `Skein.isInDiagramPosition_returnTangle`, `Skein.isInDiagramPosition_exchangeArc`: so do the
  two stated tangles.
* `Skein.isPositivelyOrdered_returnTangle`, `Skein.isPositivelyOrdered_exchangeArc`: the two
  stated tangles are positively ordered.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBoundary

variable {L : Type*}

namespace HalfPlaneBoundary

/-- Two points of the half-plane of which one comes before the other in the direction of the
boundary are boundary points: their first coordinates vanish. -/
theorem val_zero_eq_zero_of_boundaryPrecedes {v w : EuclideanHalfSpace 2}
    (h : BoundaryPrecedes halfPlaneOrientation v w) : v.1 0 = 0 ∧ w.1 0 = 0 := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, rfl, rfl⟩ := h
  exact ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hψ.2.2.2 x).2 hx),
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hψ.2.2.2 y).2 hy)⟩

end HalfPlaneBoundary

/-! ### The standard trivial arc -/

/-- The band of the standard trivial arc of the half-plane stands in diagram position: its
shadow is an embedded arc of parabola. -/
theorem isDiagramPosition_returnArc :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
  have hinj : Function.Injective (arch fun t => 2 * t - 1) := by
    intro t t' h
    have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) h
    simp only [arch_val_one] at this
    linarith
  refine isDiagramPosition_verticalArcs (γ := fun _ => arch fun t => 2 * t - 1)
    (η := fun _ t => 1 + (0 - 1) * t) (r := fun _ => 1 / 4) _ isTangleParam_returnArc ?_ ?_ ?_
  · intro j t ht
    refine mfderivWithin_arch_ne_zero (g := fun t => 2 * t - 1) (by fun_prop) ht (Or.inr ?_)
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    rw [h1.deriv]
    norm_num
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (hinj (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (hinj heq)) hne

/-- The standard trivial arc of the half-plane stands in diagram position. -/
theorem isInDiagramPosition_returnTangle (μ ν : L) : (returnTangle μ ν).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_returnArc, rfl⟩

/-- The standard trivial arc of the half-plane is positively ordered. -/
theorem isPositivelyOrdered_returnTangle (μ ν : ℤˣ) :
    (returnTangle μ ν).IsPositivelyOrdered halfPlaneOrientation := by
  rintro p hp q hq hpq
  obtain ⟨hp0, hq0⟩ := val_zero_eq_zero_of_boundaryPrecedes hpq
  have hlt := val_one_lt_of_boundaryPrecedes hpq
  rw [returnTangle_bands] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [hp0] at hp1
  rw [hq0] at hq1
  have hp' : (p.1.1 1 - 1) * (p.1.1 1 + 1) = 0 := by linear_combination hp1
  have hq' : (q.1.1 1 - 1) * (q.1.1 1 + 1) = 0 := by linear_combination hq1
  have ep : p.1.1 1 = 1 := by
    rcases mul_eq_zero.1 hp' with h | h
    · linarith
    · rcases mul_eq_zero.1 hq' with h' | h' <;> linarith
  have eq : q.1.1 1 = -1 := by
    rcases mul_eq_zero.1 hq' with h | h <;> linarith
  rw [ep, abs_le] at hp2
  rw [eq, abs_le] at hq2
  linarith [hp2.2, hq2.1]

/-! ### The exchange arc -/

/-- The band of the exchange arc of the half-plane stands in diagram position: its shadow is
an embedded arc. -/
theorem isDiagramPosition_exchangeArc :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4)) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => scaledArch 16 exchangeCoord)
    (η := fun _ => exchangeHeight) (r := fun _ => 1 / 4) _ isTangleParam_exchangeArc ?_ ?_ ?_
  · intro j t ht
    refine mfderivWithin_scaledArch_ne_zero (by norm_num) contDiff_exchangeCoord ht ?_
    by_cases e : t = 1 / 2
    · right
      rw [e, deriv_exchangeCoord_half]
      norm_num
    · exact Or.inl e
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _)
      (injOn_scaledArch_exchangeCoord ht ht' (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _)
      (injOn_scaledArch_exchangeCoord ht ht' heq)) hne

/-- The exchange arc of the half-plane stands in diagram position. -/
theorem isInDiagramPosition_exchangeArc (μ ν : L) : (exchangeArc μ ν).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_exchangeArc, rfl⟩

/-- The exchange arc of the half-plane is positively ordered. -/
theorem isPositivelyOrdered_exchangeArc (μ ν : ℤˣ) :
    (exchangeArc μ ν).IsPositivelyOrdered halfPlaneOrientation := by
  rintro p hp q hq hpq
  obtain ⟨hp0, hq0⟩ := val_zero_eq_zero_of_boundaryPrecedes hpq
  have hlt := val_one_lt_of_boundaryPrecedes hpq
  rw [mem_exchangeArc_bands] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [hp0] at hp1 hp2
  rw [hq0] at hq1 hq2
  have hsq : p.1.1 1 ^ 2 = q.1.1 1 ^ 2 := hp1.trans hq1.symm
  have hst : Real.smoothTransition (1 - 0) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hmul : (p.1.1 1 - q.1.1 1) * (p.1.1 1 + q.1.1 1) = 0 := by linear_combination hsq
  have hsum : p.1.1 1 + q.1.1 1 = 0 :=
    (mul_eq_zero.1 hmul).resolve_left (sub_pos.2 hlt).ne'
  rcases hp2 with ⟨hpn, -⟩ | ⟨-, hph⟩
  · linarith
  rcases hq2 with ⟨-, hqh⟩ | ⟨hqn, -⟩
  · rw [hst, abs_le] at hqh
    rw [abs_le] at hph
    linarith [hph.2, hqh.1]
  · linarith

end Skein
