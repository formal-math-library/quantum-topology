import Canon.Lemmas.WFoam.Classify.Equivalence
import Canon.Lemmas.WFoam.Classify.FromSolution

/-!
# The expansions and the solutions without their Duflo functions

A solution of the Kashiwara–Vergne problem determines its Duflo function, so the bijection of
Bar-Natan–Dancso II, Theorem 4.23, is also one with the solutions alone, which sends an expansion
to the tangential automorphism attached to its value on the vertex. The expansions that commute
with all the operations go to the solutions whose Duflo function is even.

## Main results

* `WFoamB.exists_equiv_isSolution`.
-/

open KV

namespace WFoamB

open ArrowAlgebra ArrowSpace

variable (K : Type*) [Field K] [CharZero K]

/-- **The bijection with the solutions alone**, and the solutions of the expansions that commute
with all the operations. -/
theorem exists_equiv_isSolution :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃ {u : tder K 2 // IsSolution u},
      (∀ Z, ∃ V : Series K 2,
        IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1) ∧
      ∀ Z, IsHomomorphicExpansionO K Z.1 ↔
        ∀ a, IsDufloFunction (e Z).1 a → PowerSeries.evalNegHom a = a := by
  obtain ⟨e, he⟩ := exists_equiv_solutions (K := K) fun hL _ ha =>
    exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  let f : {p : tder K 2 × PowerSeries K // IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
      PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0} → {u : tder K 2 // IsSolution u} :=
    fun p => ⟨p.1.1, p.2.1⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => Subtype.ext ?_, fun u => ?_⟩
    · have h1 : p.1.1 = q.1.1 := congrArg Subtype.val h
      exact Prod.ext h1 (eq_of_isDufloFunction p.2.2.1 (h1 ▸ q.2.2.1))
    · obtain ⟨a, ha⟩ := u.2.2
      exact ⟨⟨(u.1, a), u.2, ha, PowerSeries.X_pow_dvd_iff.1 ha.1 0 (by norm_num),
        PowerSeries.X_pow_dvd_iff.1 ha.1 1 (by norm_num)⟩, Subtype.ext rfl⟩
  refine ⟨e.trans (Equiv.ofBijective f hf), fun Z => ?_, fun Z => ?_⟩
  · obtain ⟨V, -, hV, hu, -, -⟩ := he Z
    exact ⟨V, hV, hu⟩
  · exact ((he Z).isHomomorphicExpansionO_iff (e Z).2.1 (e Z).2.2.1 Z.2.1 Z.2.2.1 Z.2.2.2).trans
      ⟨fun h a ha => (eq_of_isDufloFunction (e Z).2.2.1 ha) ▸ h, fun h => h _ (e Z).2.2.1⟩

end WFoamB
