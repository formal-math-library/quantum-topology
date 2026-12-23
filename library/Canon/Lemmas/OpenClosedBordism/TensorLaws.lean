/-
The laws of disjoint union on classes of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.DiffeomorphismClass

/-!
# Laws of disjoint union of classes

Naturality and coherence of the canonical isomorphisms of disjoint unions in the open-closed
cobordism category, on representatives.

## Main results

* `OpenClosedBordism.sum_assoc_equiv`, `OpenClosedBordism.sum_comm_equiv`,
  `OpenClosedBordism.sum_empty_equiv`, `OpenClosedBordism.empty_sum_equiv`: naturality.
* `OpenClosedBordism.ofDiffeo_sum_equiv`: disjoint unions of the cobordisms of diffeomorphisms.
-/

open scoped Manifold ContDiff
open Manifold CompactOrientedCurve

noncomputable section

namespace OpenClosedBordism

variable {X Y X' Y' X'' Y'' : CompactOrientedCurve}

/-- A disjoint union of orientation-preserving diffeomorphisms preserves orientation. -/
theorem preserves_sumCongr {f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier}
    {g : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier}
    (hf : X.orientation.Preserves Y.orientation f)
    (hg : X'.orientation.Preserves Y'.orientation g) :
    (X.sum X').orientation.Preserves (Y.sum Y').orientation (sumCongr f g) :=
  Manifold.Orientation.Preserves.sumMap hf hg

/-- The disjoint union of the cobordisms of two diffeomorphisms is the cobordism of their
disjoint union. -/
theorem ofDiffeo_sum_equiv (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) (g : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier)
    (hg : X'.orientation.Preserves Y'.orientation g) :
    ((ofDiffeo f hf).sum (ofDiffeo g hg)).Equiv
      (ofDiffeo (sumCongr f g) (preserves_sumCongr hf hg)) := by
  refine ⟨(Diffeomorph.prodSumDistrib (𝓡∂ 1) (𝓡∂ 1) X.carrier X'.carrier (Set.Icc (0 : ℝ) 1)
    ∞).symm, preserves_prodSumDistrib_symm X X', ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · rintro (y | y) <;> rfl

/-- Naturality of the associativity of disjoint unions, on representatives. -/
theorem sum_assoc_equiv (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y')
    (W'' : OpenClosedBordism X'' Y'') :
    (((W.sum W').sum W'').relabelOut (sumAssoc Y Y' Y'') (preserves_sumAssoc Y Y' Y'')).Equiv
      ((W.sum (W'.sum W'')).relabelIn (sumAssoc X X' X'') (preserves_sumAssoc X X' X'')) := by
  refine ⟨Diffeomorph.sumAssoc quarterPlane W.carrier ∞ W'.carrier W''.carrier,
    Manifold.Orientation.preserves_sumAssoc _ _ _, ?_, ?_⟩
  · rintro ((x | x) | x) <;> rfl
  · rintro (y | y | y) <;> rfl

/-- Naturality of the symmetry of disjoint unions, on representatives. -/
theorem sum_comm_equiv (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y') :
    ((W.sum W').relabelOut (sumComm Y Y') (preserves_sumComm Y Y')).Equiv
      ((W'.sum W).relabelIn (sumComm X X') (preserves_sumComm X X')) := by
  refine ⟨Diffeomorph.sumComm quarterPlane W.carrier ∞ W'.carrier,
    Manifold.Orientation.preserves_sumSwap _ _, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · rintro (y | y) <;> rfl

/-- Naturality of the right unit of disjoint unions, on representatives. -/
theorem sum_empty_equiv (W : OpenClosedBordism X Y)
    (E : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.empty)
    [IsEmpty E.carrier] :
    ((W.sum E).relabelOut (sumEmpty Y) (preserves_sumEmpty Y)).Equiv
      (W.relabelIn (sumEmpty X) (preserves_sumEmpty X)) := by
  refine ⟨Diffeomorph.sumEmpty quarterPlane W.carrier ∞,
    Manifold.Orientation.preserves_sumEmpty _ _, ?_, fun _ => rfl⟩
  rintro (x | x)
  · rfl
  · exact isEmptyElim x

/-- Naturality of the left unit of disjoint unions, on representatives. -/
theorem empty_sum_equiv (W : OpenClosedBordism X Y)
    (E : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.empty)
    [IsEmpty E.carrier] :
    ((E.sum W).relabelOut (emptySum Y) (preserves_emptySum Y)).Equiv
      (W.relabelIn (emptySum X) (preserves_emptySum X)) := by
  refine ⟨Diffeomorph.emptySum quarterPlane W.carrier E.carrier ∞,
    Manifold.Orientation.preserves_emptySum _ _, ?_, fun _ => rfl⟩
  rintro (x | x)
  · exact isEmptyElim x
  · rfl

end OpenClosedBordism
