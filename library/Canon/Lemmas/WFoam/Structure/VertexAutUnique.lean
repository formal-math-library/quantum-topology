import Canon.Lemmas.WFoam.Structure.NormalFormUnique
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.WFoam.VertexAut

/-!
# The tangential automorphism of a vertex value

The derivation attached to `V = e^b e^{uD}` is unique, and an exponential of trees and wheels
without short arrows has one (Bar-Natan–Dancso II, Section 4.5).

## Main results

* `WFoamB.StrandWords.exp_wheelSum_add_upper_eq`: `e^{b + uD}` in the form `e^{b'} e^{uD}`.
* `WFoamB.StrandWords.isVertexTangentialAut_unique`: the derivation attached to a vertex value is
  unique.
-/

open GradedCompletion (exp)

namespace WFoamB

namespace StrandWords

variable {K : Type*} [Field K] [CharZero K]

/-- The exponential of trees and wheels, with the wheels below the trees. -/
theorem exp_wheelSum_add_upper_eq {n : ℕ} (b : KV.tr K (Fin n)) (D : KV.tder K n) :
    ∃ b' : KV.tr K (Fin n), exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0) =
      exp (ArrowAlgebra.wheelsOfTr b') * exp (ArrowAlgebra.upper D 0) := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  rw [add_comm, ← treeSeries_eq_upper]
  exact ⟨_, exp_treeSeries_add_wheelSum (upper_series_mem_lie D 0) f⟩

/-- Two tangential derivations attached to one vertex value are equal. -/
theorem isVertexTangentialAut_unique {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L L' : KV.tder K 2} (h : IsVertexTangentialAut V L) (h' : IsVertexTangentialAut V L') :
    L = L' := by
  obtain ⟨b, D, hV, hF⟩ := h
  obtain ⟨b', D', hV', hF'⟩ := h'
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  obtain ⟨f', rfl⟩ := KV.tr.mk_surjective b'
  obtain ⟨rfl, -⟩ := eq_of_exp_wheelSum_mul_exp_upper_eq (hV.symm.trans hV')
  exact Subtype.ext (KV.tanExp_injOn_tder L.2 L'.2 (hF.trans hF'.symm))

end StrandWords

end WFoamB
