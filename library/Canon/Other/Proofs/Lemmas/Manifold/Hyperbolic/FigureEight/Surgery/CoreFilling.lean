import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Fillings of the truncated core

A space that is the truncated core and a solid torus meeting in the cusp torus is a filling of
the core, along the slope of the meridian of the solid torus.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.isDehnFilling_of_solidTorus`
-/

noncomputable section

open Set Topology

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

/-- The core and a solid torus meeting it in the cusp torus make a filling of the core. -/
theorem isDehnFilling_of_solidTorus {N : Type*} [TopologicalSpace N] [T2Space N]
    {k : truncatedCore → N} (hk : IsClosedEmbedding k) {θ : Torus × ℝ → N} {V : Set N}
    (hunion : range k ∪ V = univ) (hinter : range k ∩ V = range fun z => θ (z, 0))
    (htorus : ∀ z, k (cuspTorus z) = θ (z, 0))
    {s : Slope} {f : SolidTorus → N} (hf : IsEmbedding f) (hfV : range f = V) {φ : Torus ≃ₜ Torus}
    (hfφ : ∀ t, f (SolidTorus.boundaryMap t) = θ (φ t, 0))
    (hs : s.IsRepresentedBy (φ '' SolidTorus.meridian)) :
    IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => s) N := by
  have hfb : f '' SolidTorus.boundary = range fun z => θ (z, 0) := by
    rw [SolidTorus.boundary, ← range_comp]
    exact (congrArg range (funext hfφ)).trans (φ.surjective.range_comp fun z => θ (z, 0))
  refine ⟨k, fun _ => f,
    { isEmbedding := fun _ => isEmbedding_cuspTorus
      isClosedEmbedding := hk
      isClosedEmbedding_solidTorus := fun _ => hf.continuous.isClosedEmbedding hf.injective
      disjoint := Subsingleton.pairwise
      union_eq_univ := by rw [iUnion_const, hfV, hunion]
      inter_eq := fun _ => by rw [hfV, hinter, hfb]
      image_torus := fun _ => by rw [hfb, ← range_comp]; exact congrArg range (funext htorus)
      meridian_slope := fun _ => ?_ }⟩
  convert hs using 1
  ext x
  constructor
  · rintro ⟨t, ht, htx⟩
    refine ⟨t, ht, isEmbedding_cuspTorus.injective (hk.injective ?_)⟩
    rw [htorus, ← hfφ]
    exact htx
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    show f (SolidTorus.boundaryMap t) = k (cuspTorus (φ t))
    rw [hfφ, htorus]

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
