import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Algebras that are finite over their centre

Being finite over the centre passes to quotients.
-/

namespace Canon

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The image of an algebra finite over its centre under a surjective homomorphism is finite over
its centre. -/
theorem moduleFinite_center_of_surjective {A' : Type*} [Ring A'] [Algebra k A'] (f : A →ₐ[k] A')
    (hf : Function.Surjective f) [Module.Finite (Subalgebra.center k A) A] :
    Module.Finite (Subalgebra.center k A') A' := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Subalgebra.center k A) (M := A)
  refine ⟨⟨G.image f, Submodule.eq_top_iff'.2 fun y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := hf y
  have ha : a ∈ Submodule.span (Subalgebra.center k A) (G : Set A) := hG ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span (Finset.mem_image_of_mem _ hg)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul z b _ h =>
    have hz : f (z : A) ∈ Subalgebra.center k A' := Subalgebra.mem_center_iff.2 fun y => by
      obtain ⟨c, rfl⟩ := hf y
      rw [← map_mul, Subalgebra.mem_center_iff.1 z.2 c, map_mul]
    rw [show f (z • b) = (⟨f (z : A), hz⟩ : Subalgebra.center k A') • f b from map_mul f (z : A) b]
    exact Submodule.smul_mem _ _ h

end Canon
