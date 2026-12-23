/-
The intersection number of isotopy classes of curves as a minimum.
-/
import Canon.Surface.CurveClass

/-!
# The intersection number of two classes of curves

## Main results

* `Surface.CurveClass.isLeast_intersection`: it is the least number of common points of a curve in
  the one class and a curve in the other.
-/

namespace Surface.CurveClass

variable {X : Type*} [TopologicalSpace X]

/-- **The intersection number of two classes is the least number of common points of a curve in the
one class and a curve in the other.** -/
theorem isLeast_intersection (a b : CurveClass X) :
    IsLeast {n : ℕ∞ | ∃ (C D : Set X) (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D),
      mk C hC = a ∧ mk D hD = b ∧ n = (C ∩ D).encard} (intersection a b) := by
  constructor
  · obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨D, hD, rfl⟩ := b.exists_mk
    obtain ⟨D', hD', he⟩ := exists_isotopic_encard_inter_eq C D
    obtain ⟨k, -, -, -, hk⟩ := id hD'
    exact ⟨C, D', hC, hk ▸ hD.image (k 1).isEmbedding, rfl, mk_eq_mk_iff.2 hD'.symm, he.symm⟩
  · rintro _ ⟨C, D, hC, hD, rfl, rfl, rfl⟩
    exact geometricIntersection_le_encard_inter_self C D

end Surface.CurveClass
