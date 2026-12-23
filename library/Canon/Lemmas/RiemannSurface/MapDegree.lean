/-
The degree of a holomorphic map of compact Riemann surfaces.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.ProperDegree
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.RiemannSurface.FundamentalClass

/-!
# The degree of a holomorphic map

A holomorphic map of compact Riemann surfaces multiplies the fundamental class by its degree, the
number of preimages of a point near which it is not ramified.

## Main results

* `RiemannSurface.map_fundamentalClass`: the image of the fundamental class.
-/

open AlgebraicTopology CategoryTheory EmbeddedContact Manifold Set Topology
open scoped Manifold

noncomputable section

namespace RiemannSurface

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [CompactSpace Z] [PreconnectedSpace Z]

/-- **The degree of a holomorphic map**: if the map is injective near every preimage of a point, it
multiplies the fundamental class by the number of these preimages. -/
theorem map_fundamentalClass {f : C(Y, Z)} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {q : Z}
    (hq : ∀ x, f x = q → ∃ U ∈ 𝓝 x, InjOn f U) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 2).hom (fundamentalClass Y) =
      (f ⁻¹' {q}).ncard • fundamentalClass Z := by
  have hfin : (f ⁻¹' {q}).Finite :=
    (isClosed_singleton.preimage f.continuous).isCompact.induction_on finite_empty
      (fun _ _ h h' => h'.subset h) (fun _ _ => Finite.union) fun x hx => by
        obtain ⟨U, hU, hi⟩ := hq x hx
        exact ⟨_, inter_mem_nhdsWithin _ hU, Subsingleton.finite fun a ha b hb =>
          hi ha.2 hb.2 (ha.1.trans hb.1.symm)⟩
  have hY := isOrientation_isLocalCycleAt (complexOrientation Y) Complex.finrank_real_complex
    two_ne_zero fun _ => BoundarylessManifold.isInteriorPoint
  have hZ := isOrientation_isLocalCycleAt (complexOrientation Z) Complex.finrank_real_complex
    two_ne_zero fun _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace (complexOrientation Y)
    Complex.finrank_real_complex
  obtain ⟨w, hw⟩ := exists_isFundamentalCycle_of_compactSpace (complexOrientation Z)
    Complex.finrank_real_complex
  have hwq := hw.2.2 q BoundarylessManifold.isInteriorPoint
  -- near the preimages
  obtain ⟨z₀, hz₀, h₀⟩ := Oriented.homologousRel_push_card hY hZ hfin.coe_toFinset.symm
    (fun x hx => by
      obtain rfl : f x = q := hfin.mem_toFinset.1 hx
      obtain ⟨U, hU, hi⟩ := hq x rfl
      obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
      obtain ⟨hd, ho⟩ := preservesAt_complexOrientation hV hf.mdifferentiableOn (hi.mono hVU) hxV
      exact ⟨V, hV, hxV, fun c hc h => IsLocalCycleAt.push_of_mem Complex.finrank_real_complex f
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hd ho hV hxV
        (fun y hy h => hi (hVU hy) (hVU hxV) h) hc (h.2 x rfl)⟩) hwq
  -- on the whole surface
  obtain ⟨e, u, hu, he⟩ := Oriented.homologousRel_push_zsmul hY hZ
    (fun K hK => (hK.isClosed.preimage f.continuous).isCompact) hz₀ hwq h₀ isCompact_univ
    (z := z) ⟨by rw [hz.boundary_eq_zero]; exact zero_mem _,
      fun x _ => hz.2.2 x BoundarylessManifold.isInteriorPoint⟩
    (z' := w) ⟨by rw [hw.boundary_eq_zero]; exact zero_mem _,
      fun x _ => hw.2.2 x BoundarylessManifold.isInteriorPoint⟩
  rw [compl_univ] at hu
  rw [eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set Z))) hu hu,
    sub_zero] at he
  have hc := cycleClass_zsmul (singularChainComplexB ℤ Z) 2 (hfin.toFinset.card) _
    (isCycle_singularChainLinearEquivFinsupp_symm w hw.boundary_eq_zero)
  rw [fundamentalClass_eq hz, fundamentalClass_eq hw, homologyMap_cycleClass_symm _ _
    hz.boundary_eq_zero, ← natCast_zsmul, ncard_eq_toFinset_card _ hfin, ← hc.2, ← map_zsmul,
    eq_comm]
  refine (cycleClass_symm_eq_iff _ _ ?_ ?_).2 ⟨e, he⟩
  · rw [map_zsmul, hw.boundary_eq_zero, smul_zero]
  · rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]

end RiemannSurface
