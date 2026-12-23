/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.Spanning.AnnulusKnot
import Canon.Lemmas.SkeinStructure.Spanning.Levels
import Canon.Lemmas.SkeinStructure.Spanning.Resolution

/-!
# The helices generate the skein algebra of the annulus

With an invertible framing parameter, a subalgebra of the framed HOMFLYPT skein algebra of the
annulus which contains all helices is the whole algebra: the skein reduces to one lift of each
diagram, the components of which are put at separate levels and straightened to helices.

## Main results

* `SkeinStructure.Spanning.eq_top_of_helixClass_mem`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Homfly

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The helices generate the skein algebra of the annulus**, for a unit framing parameter. -/
theorem eq_top_of_helixClass_mem (ha : IsUnit a)
    (S : Subalgebra R (FramedSkeinAlgebra annulusOrientation a z δ))
    (hS : ∀ k : ℤ, helixClass a z δ k ∈ S) : S = ⊤ := by
  refine Algebra.toSubmodule_eq_top.1
    (induction_diagrams (Subalgebra.toSubmodule S) (by simp) ha fun n γ h _ => ?_)
  refine exists_mk_mem_of_components S h fun i => ?_
  have h' := h.comp (e := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  obtain ⟨k, g, hg, hmem⟩ :=
    exists_heights_mem_of_helixClass_mem (z := z) (δ := δ) ha h'
  obtain ⟨r, hr⟩ := hg.exists_isGap h'
  exact ⟨g, r, hg, hr, hmem r hr (Subalgebra.toSubmodule S) (hS k)⟩

end SkeinStructure.Spanning
