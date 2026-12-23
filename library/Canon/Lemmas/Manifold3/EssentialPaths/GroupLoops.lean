/-
Homotopic circles of a topological group are conjugate along every path between them.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Circles of a topological group

The fundamental group of a topological group is commutative.  So two circles of the group that are
freely homotopic are conjugate along every path from one to the other.

## Main results

* `FundamentalGroup.circleLoop_trans_homotopic`
-/

open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_refl)

namespace FundamentalGroup

/-- Two freely homotopic circles of a topological group are conjugate along every path from one to
the other. -/
theorem circleLoop_trans_homotopic {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {c d : C(Circle, G)} (h : c.Homotopic d) (β : Path (c 1) (d 1)) :
    ((circleLoop c).trans β).Homotopic (β.trans (circleLoop d)) := by
  obtain ⟨F⟩ := h
  have h₁ : ((circleLoop c).trans (F.evalAt 1)).Homotopic ((F.evalAt 1).trans (circleLoop d)) :=
    Path.Homotopic.map_trans_evalAt F (circleLoop (.id Circle))
  have h₂ := mul_comm_iff_homotopic.1 (mul_comm_of_isTopologicalGroup (c 1)) (circleLoop c)
    (β.trans (F.evalAt 1).symm)
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ ⊢
  simp only [mk_trans, mk_symm] at h₁ h₂ ⊢
  have h₃ := congrArg (fun q => q.trans (.mk (F.evalAt 1))) h₂
  simp only [trans_assoc, symm_trans, trans_refl, h₁] at h₃
  rw [h₃, ← trans_assoc _ _ (.mk (circleLoop d)), symm_trans]
  simp

end FundamentalGroup
