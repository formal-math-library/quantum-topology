import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RankTwo
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Stabiliser
import Canon.Published3.LinearAlgebra.EichlerTransformation
import Canon.Published3.LinearAlgebra.HyperbolicPlane

/-!
# Eichler transformations and hyperbolic planes of unimodular lattices

The maps `v ↦ v + ω(a, v) (k a + r) + ω(r, v) a` of a unimodular lattice are its Eichler
transformations, and for an alternating form the two vectors in which every vector `v` has the
coordinates `ω(v, b)` and `ω(a, v)` are the hyperbolic pairs that span the lattice.
-/

namespace Published3.Links.EichlerPlane

open StableMappingClass.Unimodular

variable {V : Type*} [AddCommGroup V] (ω : LinearMap.BilinForm ℤ V)

/-- The maps of the lattice are its Eichler transformations. -/
theorem heisLin_eq (a r : V) (k : ℤ) : heisLin ω a r k = eichlerTransformation ω a r k := rfl

/-- **Planes.**  The hyperbolic planes are the planes with an alternating form. -/
theorem isHyperbolicPlane_iff (a b : V) :
    IsHyperbolicPlane ω a b ↔ ω.IsAlt ∧ IsPlane ω a b := by
  refine ⟨fun h => ⟨h.isAlt, h.apply_eq_one, fun v => ?_⟩, fun h => ⟨h.1, h.2.pairing, ?_⟩⟩
  · have hv : v ∈ Submodule.span ℤ {a, b} := h.span_eq_top ▸ Submodule.mem_top
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hv
    simp [h.isAlt.self_eq_zero, h.apply_eq_one]
  · exact eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2 ⟨_, _, (h.2.expand v).symm⟩

end Published3.Links.EichlerPlane
