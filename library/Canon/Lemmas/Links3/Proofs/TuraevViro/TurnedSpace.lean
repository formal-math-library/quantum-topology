import Canon.Lemmas.Links3.Proofs.Manifold.OrientationAt
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorTurns

/-!
# Maps of space that preserve or reverse its orientation

The proof on fundamental shadow links says by `FundamentalShadowLink.Turns b f` that the map `f` of
space preserves the orientations of space, or reverses them if `b` is true.  In the official terms,
`f` preserves orientation at every point from an orientation to itself, or to its reverse.

## Main results

* `Published3.Links.TurnedSpace.turns_iff`
-/

open AlgebraicTopology Export.Manifold KneserMilnor Set Topology

namespace Published3.Links.TurnedSpace

/-- The local classes of an orientation of space are the standard ones, up to a common sign. -/
theorem eq_stdClass_or_eq_neg (o : TopManifold.ROrientation ℤ 3 Space3.{0}) :
    stdClass = (fun y => (o.toFun y).val) ∨ stdClass = -fun y => (o.toFun y).val := by
  set μ : ClassFamily 3 Space3.{0} := fun y => (o.toFun y).val
  have hv : IsOpenEmbedding (Subtype.val : ↥(univ : Set Space3.{0}) → Space3.{0}) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hv μ
  have hc : IsLocallyConsistent ℤ 3 μ := fun x => by
    obtain ⟨U, hU, hx, z, -, hz⟩ := o.locally_consistent x
    exact ⟨U, hU, hx, z, hz⟩
  have hμ : IsFamilyOn μ univ := by
    refine ⟨isOpen_univ, fun x _ => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩, ω,
      hc.of_map_eq _ hv hω, fun p => ?_, hω⟩
    refine (TopManifold.span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ _ hv p 3) _).1 ?_
    rw [hω]
    exact (o.toFun p).span_eq_top
  refine (carries_or_carries_neg isFamilyOn_stdClass hμ isPreconnected_univ_space3 (f := id)
    hv (mapsTo_univ _ _)).imp (fun h => funext fun x => ?_) fun h => funext fun x => ?_
  · exact (Carries.self stdClass x).unique (h x (mem_univ x))
  · exact (Carries.self stdClass x).unique (h x (mem_univ x))

/-- **Turned maps.** Let `o` be an orientation of space.  A map preserves the orientations of space,
or reverses them if `b` is true, exactly when it is injective near every point and preserves
orientation there from `o` to `o`, or to the reverse of `o` if `b` is true. -/
theorem turns_iff (o : TopManifold.ROrientation ℤ 3 Space3.{0}) (b : Bool)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    FundamentalShadowLink.Turns b f ↔ ∀ x,
      PreservesOrientationAt o (if b then reverseOrientation o else o) (liftMap f) x ∧
        ∃ U : Set Space3.{0}, IsOpen U ∧ x ∈ U ∧ InjOn (liftMap f) U := by
  refine forall_congr' fun x => ?_
  rw [← carries_iff_preservesOrientationAt]
  have h : (fun y => ((if b then reverseOrientation o else o).toFun y).val) =
      if b then -fun y => (o.toFun y).val else fun y => (o.toFun y).val := by
    cases b <;> rfl
  rw [h, FundamentalShadowLink.signClass]
  rcases eq_stdClass_or_eq_neg o with e | e <;> rw [e]
  constructor <;> intro h <;> have h' := h.neg <;> cases b <;> simpa using h'

end Published3.Links.TurnedSpace
