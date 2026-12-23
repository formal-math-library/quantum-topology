import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Canon.Other.Proofs.Manifold.SurfaceOrientationRestrict

/-!
# Discs of an open subsurface

Families of discs in an open subsurface are families of discs in the surface, continuously and
compatibly with all configurations of smaller discs.

## Main definitions

* `Canon.DiscEmbeddings.includeOpen`: the map of spaces of embeddings.
-/

open Topology Filter Metric

noncomputable section

namespace Canon.DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S} (hU : IsOpen U)
  {r : ℕ}

/-- Discs in an open subsurface, as discs in the surface. -/
def includeOpen : C(DiscEmbeddings (o.restrict hU) r, DiscEmbeddings o r) where
  toFun e := ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(U, S)).comp e.1,
    hU.isOpenEmbedding_subtypeVal.comp e.2.1, fun i z hz => by
      refine (SurfaceOrientation.isPositiveAt_coe (e.2.2 i z hz)).congr ?_
      filter_upwards [isOpen_ball.eventually_mem hz] with w hw
      simp [discToPlane, hw]⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val

@[simp]
theorem includeOpen_apply (e : DiscEmbeddings (o.restrict hU) r) (p : Fin r × PlaneDisc) :
    (includeOpen hU e).1 p = (e.1 p : S) :=
  rfl

theorem injective_includeOpen :
    Function.Injective (includeOpen (o := o) hU (r := r)) := fun _ _ h =>
  Subtype.ext (ContinuousMap.ext fun p =>
    Subtype.ext (congrArg (fun f : DiscEmbeddings o r => f.1 p) h))

/-- Including commutes with configurations of smaller discs. -/
theorem includeOpen_precomp {s : ℕ} (c : DiscConfiguration s r)
    (e : DiscEmbeddings (o.restrict hU) r) :
    includeOpen hU (c.precomp e) = c.precomp (includeOpen hU e) :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

end Canon.DiscEmbeddings

end
