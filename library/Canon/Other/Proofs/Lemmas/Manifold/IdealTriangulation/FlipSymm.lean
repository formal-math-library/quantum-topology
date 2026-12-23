import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# The diagonal exchange is an involution

## Main results

* `Canon.IdealTriangulation.IsFlip.symm`
-/

namespace Canon.IdealTriangulation

variable {S : MarkedSurface}

/-- A diagonal exchange is undone by the exchange of the new diagonal. -/
theorem IsFlip.symm {T T' : IdealTriangulation S} {i : Fin T.numEdges} (hf : IsFlip T T' i)
    (h : T'.numEdges = T.numEdges) : IsFlip T' T (finCongr h.symm i) := by
  obtain ⟨h', hne, φ, hφ, he⟩ := hf
  refine ⟨h, fun hiso => hne ?_, φ.symm, hφ.symm, fun j hj => ?_⟩
  · simpa using hiso.symm
  have hc : Fin.cast h j ≠ i := fun e => hj (by simp [← e])
  have := he _ hc
  simp only [Fin.cast_cast, Fin.cast_eq_self] at this
  rw [← this]
  exact φ.symm_image_image _

end Canon.IdealTriangulation
