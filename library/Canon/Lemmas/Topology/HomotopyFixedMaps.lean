import Canon.Lemmas.MilnorJoin.Principal
import Canon.Topology.HomotopyFixedPoint
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Maps of homotopy fixed point spaces

An equivariant map of spaces induces a map of homotopy fixed point spaces, and an equivariant
homotopy a homotopy. When the group acts trivially, the homotopy fixed points are the maps that
factor through the classifying space `B G`; for a compact group this identifies the homotopy
fixed point space with the space of maps out of `B G`.

## Main results

* `MulAction.homotopyFixedPoints.map`, `MulAction.homotopyFixedPoints.mapHomotopy`: the map and
  the homotopy induced by an equivariant map and an equivariant homotopy.
* `MulAction.homotopyFixedPoints.ofBase`: for a trivial action, composition with the projection
  `E G → B G`, a continuous bijection from the maps out of `B G` to the homotopy fixed points.
* `MulAction.homotopyFixedPoints.isInducing_ofBase`: it is a homeomorphism when the group is
  compact.
-/

namespace MulAction.homotopyFixedPoints

open Function Set Topology unitInterval

universe u v w

variable {G : Type u} {X : Type v} {Y : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The map of homotopy fixed point spaces induced by an equivariant map, by composition. -/
def map (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    C(homotopyFixedPoints G X, homotopyFixedPoints G Y) :=
  ⟨fun f => ⟨φ.comp f.1, fun g e => by
      rw [ContinuousMap.comp_apply, f.2 g e, hφ, ContinuousMap.comp_apply]⟩,
    ((ContinuousMap.continuous_postcomp φ).comp continuous_subtype_val).subtype_mk _⟩

/-- The map of homotopy fixed points induced by an equivariant map `φ` sends a homotopy fixed point
`f` to the composite of `φ` with `f`. -/
theorem map_apply_val (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (f : homotopyFixedPoints G X) : (map φ hφ f).1 = φ.comp f.1 :=
  rfl

/-- The homotopy between the maps of homotopy fixed point spaces induced by two equivariant
maps that an equivariant homotopy between these induces, by composition. -/
def mapHomotopy {φ ψ : C(X, Y)} (H : ContinuousMap.Homotopy φ ψ)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = g • H (t, x))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hψ : ∀ (g : G) (x : X), ψ (g • x) = g • ψ x) :
    ContinuousMap.Homotopy (map φ hφ) (map ψ hψ) where
  toFun p := ⟨H.toContinuousMap.comp ((ContinuousMap.const _ p.1).prodMk p.2.1), fun g e => by
    change H (p.1, p.2.1 (g • e)) = g • H (p.1, p.2.1 e)
    rw [p.2.2 g e, hH]⟩
  continuous_toFun := ((ContinuousMap.continuous_postcomp H.toContinuousMap).comp
    (ContinuousMap.continuous_prodMk_const.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  map_zero_left f := Subtype.ext (ContinuousMap.ext fun e => H.apply_zero _)
  map_one_left f := Subtype.ext (ContinuousMap.ext fun e => H.apply_one _)

/-- For a trivial action, composition with the projection of the universal bundle sends the
maps out of the classifying space to the homotopy fixed points. -/
noncomputable def ofBase (h : ∀ (g : G) (x : X), g • x = x) :
    C(C(MilnorJoin.Base G, X), homotopyFixedPoints G X) :=
  ⟨fun φ => ⟨φ.comp ⟨MilnorJoin.proj G, MilnorJoin.continuous_proj⟩, fun g e => by
      rw [h]
      exact congrArg φ (MilnorJoin.proj_eq_proj_iff.2 ⟨g, rfl⟩)⟩,
    (ContinuousMap.continuous_precomp _).subtype_mk _⟩

/-- For a trivial action, the homotopy fixed point `ofBase h φ` sends a point `e` of the universal
bundle to the value of `φ` at the projection of `e`. -/
theorem ofBase_apply (h : ∀ (g : G) (x : X), g • x = x) (φ : C(MilnorJoin.Base G, X))
    (e : MilnorJoin G) : (ofBase h φ).1 e = φ (MilnorJoin.proj G e) :=
  rfl

/-- For a trivial action, every homotopy fixed point factors through the classifying space, by
exactly one map. -/
theorem bijective_ofBase (h : ∀ (g : G) (x : X), g • x = x) : Bijective (ofBase h) := by
  refine ⟨fun φ ψ hφψ => ContinuousMap.ext fun b => ?_, fun f => ?_⟩
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact congrArg (fun f : homotopyFixedPoints G X => f.1 e) hφψ
  · have hq : IsQuotientMap (MilnorJoin.proj G) :=
      MilnorJoin.isOpenMap_proj.isQuotientMap MilnorJoin.continuous_proj
        MilnorJoin.surjective_proj
    have hf : FactorsThrough f.1 (MilnorJoin.proj G) := fun a b hab => by
      obtain ⟨g, rfl⟩ := MilnorJoin.proj_eq_proj_iff.1 hab
      rw [f.2, h]
    exact ⟨hq.lift f.1 hf, Subtype.ext (hq.lift_comp f.1 hf)⟩

/-- The projection of the universal bundle of a compact group is a proper map. -/
theorem isProperMap_proj [CompactSpace G] : IsProperMap (MilnorJoin.proj G) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨MilnorJoin.continuous_proj, MulAction.isClosedMap_quotient, fun b => ?_⟩
  obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
  have : MilnorJoin.proj G ⁻¹' {MilnorJoin.proj G e} = range fun g : G => g • e := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, MilnorJoin.proj_eq_proj_iff, mem_range]
  rw [this]
  exact isCompact_range (continuous_id.smul continuous_const)

/-- For a compact group acting trivially, the topology of the space of maps out of the
classifying space is that of the homotopy fixed point space. -/
theorem isInducing_ofBase [CompactSpace G] (h : ∀ (g : G) (x : X), g • x = x) :
    IsInducing (ofBase h) := by
  have hval : IsInducing fun f : homotopyFixedPoints G X => (f.1 : C(MilnorJoin G, X)) :=
    IsInducing.subtypeVal
  refine (hval.of_comp_iff).1 ⟨le_antisymm ?_ ?_⟩
  · exact continuous_iff_le_induced.1
      (ContinuousMap.continuous_precomp ⟨MilnorJoin.proj G, MilnorJoin.continuous_proj⟩)
  · change _ ≤ TopologicalSpace.generateFrom (image2
      (fun K U => {f : C(MilnorJoin.Base G, X) | MapsTo f K U}) {K | IsCompact K} {t | IsOpen t})
    refine le_generateFrom ?_
    rintro _ ⟨K, hK, U, hU, rfl⟩
    refine ⟨{f : C(MilnorJoin G, X) | MapsTo f (MilnorJoin.proj G ⁻¹' K) U},
      ContinuousMap.isOpen_setOfPred_mapsTo (isProperMap_proj.isCompact_preimage hK) hU, ?_⟩
    ext φ
    refine ⟨fun hφ b hb => ?_, fun hφ e he => hφ he⟩
    obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact hφ hb

end MulAction.homotopyFixedPoints
