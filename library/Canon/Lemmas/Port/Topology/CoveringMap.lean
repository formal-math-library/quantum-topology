import Mathlib.Topology.Covering.Basic

/-!
# Products of covering maps with an identity
-/

open Topology

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  {f : E → X} {I : Type*} [TopologicalSpace I]

/-- If `x` is evenly covered by `f` then `(x, y)` is evenly covered by `Prod.map f id`. -/
theorem IsEvenlyCovered.prodMap_id' {x : X} (h : IsEvenlyCovered f x I) (y : Y) :
    IsEvenlyCovered (Prod.map f id) (x, y) I := by
  obtain ⟨inst, U, hxU, hU, hfU, H, hH⟩ := h
  refine ⟨inst, Prod.fst ⁻¹' U, hxU, hU.preimage continuous_fst,
    hfU.preimage continuous_fst, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨((H ⟨e.1.1, e.2⟩).1.1, e.1.2), (H ⟨e.1.1, e.2⟩).1.2⟩, (H ⟨e.1.1, e.2⟩).2)
      invFun := fun z => ⟨((H.symm (⟨z.1.1.1, z.1.2⟩, z.2)).1, z.1.1.2),
        (H.symm (⟨z.1.1.1, z.1.2⟩, z.2)).2⟩
      left_inv := fun e => by simp
      right_inv := fun z => by simp
      continuous_toFun := by
        show Continuous fun e : (Prod.map f id ⁻¹' (Prod.fst ⁻¹' U) : Set (E × Y)) =>
          ((⟨((H ⟨e.1.1, e.2⟩).1.1, e.1.2), (H ⟨e.1.1, e.2⟩).1.2⟩ : (Prod.fst ⁻¹' U : Set (X × Y))),
            (H ⟨e.1.1, e.2⟩).2)
        fun_prop
      continuous_invFun := by fun_prop }
  · rintro ⟨⟨e, y'⟩, he⟩
    exact Prod.ext (hH ⟨e, he⟩) rfl

/-- The product of a map that is a covering over `s` with an identity is a covering over
`s ×ˢ univ`. -/
theorem IsCoveringMapOn.prodMap_id' {s : Set X} (h : IsCoveringMapOn f s) :
    IsCoveringMapOn (Prod.map f (id : Y → Y)) (s ×ˢ Set.univ) :=
  fun z hz => ((h z.1 hz.1).prodMap_id' z.2).to_isEvenlyCovered_preimage
