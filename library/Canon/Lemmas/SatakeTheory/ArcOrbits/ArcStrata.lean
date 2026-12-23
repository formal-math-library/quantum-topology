import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.ArcOrbits.ClosedArcs
import Canon.Lemmas.SatakeTheory.ArcOrbits.FarPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# The loops near a translate of `t^m`

Let `l` be a dominant cocharacter, `m` a cocharacter far in the dominant chamber and `u` an arc in
the unipotent radical.  The loops `h` for which the class of `(u t^m)⁻¹ h` lies in the closure of
the orbit of `t^l` under all arcs have the classes of translates `n t^(m + c)` by arcs, for finitely
many `c`.  For `c = l` the arc `n` is determined by `u` up to deep arcs.

## Main results

* `HopfAlgebra.BorelTorus.exists_finite_arcLoops`: these translates.
* `HopfAlgebra.BorelTorus.eq_of_arcLoop_eq`: they have different classes for different `c`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PositiveGradedBialgebra SatakeTheory SatakeTheory.OneLabel

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] (hH : IsReductive k H) [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {l : X →+ ℤ} (hl : P.IsDominant l)

omit [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Translates of `t^m` by arcs lie in the semi-infinite orbit. -/
private theorem arcLoop_mem_semiInfiniteOrbit (m : X →+ ℤ)
    (n : Points k (H ⧸ P.radical) (PowerSeries k)) :
    loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) m n) ∈ P.semiInfiniteOrbit m := by
  rw [arcLoop_ground]
  refine ⟨_, fun a ha => ?_, rfl⟩
  exact (congrArg (HahnSeries.ofPowerSeries ℤ k) (subgroupPoints_vanish P.radical n ha)).trans
    (map_zero _)

include hH

omit [Algebra.FinitePresentation k H] in
/-- Translates of different `t^m` have different classes. -/
theorem eq_of_arcLoop_eq {m m' : X →+ ℤ} {n n' : Points k (H ⧸ P.radical) (PowerSeries k)}
    (h : loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) m n) =
      loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) m' n')) : m = m' :=
  P.eq_of_mem_semiInfiniteOrbit hH (arcLoop_mem_semiInfiniteOrbit m n)
    (h.symm ▸ arcLoop_mem_semiInfiniteOrbit m' n')

include hl

/-- **The loops near a translate of `t^m`.** -/
theorem exists_finite_arcLoops : ∃ (S : Set (X →+ ℤ)) (d : ℤ), S.Finite ∧
    ∀ m : X →+ ℤ, (∀ α ∈ P.positiveRoots, d ≤ m α) →
      ∀ (u : Points k (H ⧸ P.radical) (PowerSeries k)) (h : LoopGroup k H k),
        loopQuotientPoint k H (.of k k) ((P.arcLoop (R := .of k k) m u)⁻¹ * h) ∈
          closure (P.arcOrbit l) →
        ∃ c ∈ S, P.IsDominant (m + c) ∧ ∃ n, loopQuotientPoint k H (.of k k) h =
          loopQuotientPoint k H (.of k k) (P.arcLoop (R := .of k k) (m + c) n) ∧
            (c = l → IsDeep P.radicalGrading m (u⁻¹ * n)) := by
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint l)
  obtain ⟨S, hS, hS'⟩ := exists_eq_mul_loopPoint_mul (P := P) hH ρ N
  obtain ⟨d, hd⟩ := exists_loopPoint_mul_eq_arcLoop (P := P) hH ρ N
  refine ⟨S, max d 0, hS, fun m hm u h hh => ?_⟩
  set w := (P.arcLoop (R := .of k k) m u)⁻¹ * h with hw
  have h1 : HasLevel ρ N w := by
    obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hH P (N := N)
      ⟨_, P.loopPoint l, ⟨hasLevel_iff_isBounded.1 (hN N le_rfl), 1, by simp⟩, rfl⟩ hh
    exact hasLevel_iff_isBounded.2 (ρ.isBounded_of_class_eq hH P he hg)
  obtain ⟨c, hc, v, a, hv, -, h2⟩ := hS' w h1
  obtain ⟨c', hc', hdom, n, a', h3⟩ := hd m (fun α hα => (le_max_left _ _).trans (hm α hα)) w h1
  obtain rfl : c' = c := P.eq_of_mem_semiInfiniteOrbit hH hc'
    ⟨v, hv, loopQuotientPoint_ground_eq_iff.2 ⟨a, by simp [h2, mul_assoc]⟩⟩
  have h4 : h = P.arcLoop (R := .of k k) (m + c') (u * n) * ArcGroup.toLoopGroup k H k a' := by
    rw [← mul_inv_cancel_left (P.arcLoop (R := .of k k) m u) h, ← hw, arcLoop_ground, mul_assoc, h3,
      arcLoop_ground, arcLoop_ground, map_mul, map_mul]
    simp only [mul_assoc]
  refine ⟨c', hc, hdom, u * n, loopQuotientPoint_ground_eq_iff.2 ⟨a'⁻¹, by simp [h4]⟩, ?_⟩
  rintro rfl
  rw [inv_mul_cancel_left, ← mem_closure_arcOrbit_iff_isDeep hH hl fun α hα =>
    (le_max_right _ _).trans (hm α hα)]
  have h5 : loopQuotientPoint k H (.of k k) ((P.loopPoint m)⁻¹ *
      P.arcLoop (R := .of k k) (m + c') n) = loopQuotientPoint k H (.of k k) w :=
    loopQuotientPoint_ground_eq_iff.2 ⟨a', by
      rw [mul_inv_rev, inv_inv, mul_assoc, h3, inv_mul_cancel_left]⟩
  exact h5 ▸ hh

end HopfAlgebra.BorelTorus

end
