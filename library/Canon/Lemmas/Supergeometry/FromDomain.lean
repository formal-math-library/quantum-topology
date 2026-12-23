import Canon.Lemmas.Supergeometry.OpenUnion
import Canon.Lemmas.Supergeometry.SuperDomain

/-!
# Supermanifolds are superdomains near each point

## Main definitions

* `Supermanifold.fromDomain x`: the morphism from a superdomain given by the trivialisation at `x`.

## Main results

* `Supermanifold.isOpenEmbeddingOn_fromDomain`: it is an open embedding.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

variable (S : Supermanifold.{0}) (x : S.space)

/-- The morphism from a superdomain that the trivialisation at `x` gives. -/
def fromDomain : Hom (superDomain S.evenDim S.oddDim (S.chartImage x)) S where
  toContinuousMap := ⟨fun z => ((S.chartMap x).symm z).1,
    continuous_subtype_val.comp (S.chartMap x).symm.continuous⟩
  pullback V :=
    { toAlgHom := (S.chartTriv x _ (S.chartCoords_le x V)).toAlgHom.comp
        (S.restrict (S.chartPreimage_chartCoords_le x V)).toAlgHom
      map_parity := fun a => Subtype.ext ((congrArg (fun b => (S.chartTriv x _ _ b).1)
        ((S.restrict _).map_parity a)).trans (S.chartTriv_parity x _ _ _)) }
  pullback_restrict {V V'} h a := Subtype.ext (funext fun z => by
    refine (congrArg (fun b => (S.chartTriv x _ _ b).1 z) ?_).trans
      (S.chartTriv_restrict x _ _ (S.chartCoords_mono x h) (S.chartCoords_le x V') _ z)
    exact (S.restrict_restrict _ _ a).trans (S.restrict_restrict _ _ a).symm)

theorem range_fromDomain : range (S.fromDomain x) = S.chartDomain x := by
  ext y
  exact ⟨fun ⟨z, hz⟩ => hz ▸ ((S.chartMap x).symm z).2, fun hy => ⟨S.chartMap x ⟨y, hy⟩,
    congrArg Subtype.val ((S.chartMap x).symm_apply_apply _)⟩⟩

theorem isOpenEmbeddingOn_fromDomain : (S.fromDomain x).IsOpenEmbeddingOn ⊤ := by
  refine Hom.isOpenEmbeddingOn_of_bijective ((S.chartDomain x).isOpenEmbedding'.comp
    (S.chartMap x).symm.isOpenEmbedding) fun V hV => ?_
  refine (S.chartTriv x _ (S.chartCoords_le x V)).bijective.comp
    (FurtherNotions.Superfamily.functionsEquiv S (le_antisymm (fun y hy => ?_)
      (S.chartPreimage_chartCoords_le x V))).bijective
  exact S.mem_chartPreimage_chartCoords x ((S.range_fromDomain x).subset (hV hy)) hy

end Supermanifold

end
