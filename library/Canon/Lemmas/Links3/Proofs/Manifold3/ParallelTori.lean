/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Published3.Manifold3.ProductRegion

/-!
# Parallel tori and product regions

The proof of the uniqueness of torus decompositions calls two tori parallel by a set when this set
is an embedded product of the standard torus with the interval, with the two tori for its ends. The
published notion is a product region between any two subsets, parametrised by the first of them. The
two agree for tori.

## Main results

* `Published3.Links.ParallelTori.isParallelBy_iff`: parallel tori are tori with a product region
  between them.
-/

open Set Topology
open scoped unitInterval

namespace Published3.Links.ParallelTori

variable {X : Type*} [TopologicalSpace X]

/-- **Parallel tori have a product region between them.**  The set `W` is an embedded product of a
torus with the interval that has `F` and `G` as its ends exactly when `F` is a torus and `W` is a
product region between `F` and `G`. -/
theorem isParallelBy_iff (F G W : Set X) :
    NormalSurfaces.TorusUniqueness.IsParallelBy F G W ↔
      Nonempty (F ≃ₜ Circle × Circle) ∧ IsProductRegion W F G := by
  constructor
  · rintro ⟨Φ, hΦ, rfl, rfl, rfl⟩
    have h0 : IsEmbedding fun p => Φ (p, 0) := hΦ.comp (isEmbedding_prodMkLeft 0)
    let e := h0.toHomeomorph
    have he : ∀ s, Φ (e.symm s, 0) = s := fun s => congrArg Subtype.val (e.apply_symm_apply s)
    refine ⟨⟨e.symm⟩, Φ ∘ Prod.map e.symm id, hΦ.comp (e.symm.prodCongr (.refl I)).isEmbedding, he,
      ?_, ?_⟩
    · exact e.symm.surjective.range_comp fun p => Φ (p, 1)
    · exact (e.symm.prodCongr (.refl I)).surjective.range_comp Φ
  · rintro ⟨⟨e⟩, h, hh, h0, rfl, rfl⟩
    refine ⟨h ∘ Prod.map e.symm id, hh.comp (e.symm.prodCongr (.refl I)).isEmbedding, ?_, ?_, ?_⟩
    · exact (e.symm.prodCongr (.refl I)).surjective.range_comp h
    · refine (e.symm.surjective.range_comp fun s => h (s, 0)).trans ?_
      rw [funext h0, Subtype.range_coe]
    · exact e.symm.surjective.range_comp fun s => h (s, 1)

end Published3.Links.ParallelTori
