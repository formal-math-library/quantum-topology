/-
The parametrisations of the solid tori of a capping.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut

/-!
# The solid tori of a capping, parametrised

Each solid torus of a capping is parametrised by the standard one through the filling which adds
it, and its core is that of this parametrisation.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.Capping.torusTube`: the parametrisations.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.torusCore_eq_coreClass`: their cores.
* `SeibergWitten.TorsionSide.TorusFilling.tube_fillingTorus`: that of a linear filling.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The parametrisation of the solid torus of a linear filling is that of its piece. -/
theorem TorusFilling.tube_fillingTorus {E M : TorusManifold} (f : TorusFilling E M)
    (hf : f.IsLinear) : (f.fillingTorus hf).tube = f.solidPieceMap :=
  ContinuousMap.ext fun q => f.isOpenEmbedding_solidPieceIncl.injective
    (congrArg (fun g : C(Circle × ℂ, M.carrier) => g q) (f.fillingTorus hf).incl_comp_tube)

namespace Comparison.Capping

variable {K : Comparison} (T : ∀ {E M : K.Piece} (f : K.Fill E M), FillingTorus f.filling)

/-- The parametrisations of the solid tori of a capping. -/
def torusTube : ∀ {E : K.Piece} (c : Capping E) (j : c.Tori),
    C(Circle × ℂ, (c.torus T j).carrier)
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => (T f).tube
    | .inr j => torusTube c j

/-- Their cores are the cores of the solid tori. -/
theorem torusCore_eq_coreClass :
    ∀ {E : K.Piece} (c : Capping E) (j : c.Tori),
      c.torusCore T j = TorusManifold.coreClass (c.torusTube T j)
  | _, nil _ => fun j => j.elim
  | _, cons _ c => fun j => match j with
    | .inl _ => rfl
    | .inr j => torusCore_eq_coreClass c j

end Comparison.Capping

end SeibergWitten.TorsionSide

end
