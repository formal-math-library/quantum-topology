/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Vertical
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.VerticalBand
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Skein.MullerBasis

/-!
# Müller's basis of a surface without boundary

On a surface without boundary there are no ends, no corner arcs and no bad arcs.  So the reduced
stated skein algebra is the Kauffman bracket skein module of the thickened surface, by the bridge
map, and a diagram of Müller's basis is a multicurve with vertical bands.  Müller's basis is the
image of the basis of the smooth multicurves.

## Main statements

* `Skein.exists_linearEquiv_skeinModule_reduced`: the two modules agree.
* `Skein.ReducedStatedSkein.mullerBasis_basis_of_boundary_eq_empty`: the theorem.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Without boundary there is no chart of a boundary point or of a boundary puncture. -/
theorem false_of_boundary_eq_empty (hb : (𝓡∂ 2).boundary S = ∅)
    (ψ : EuclideanHalfSpace 2 → S) {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0)
    (h : ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0) : False := by
  have := h.2 hx
  rw [hb] at this
  exact this

/-- Without boundary the trivial arc relations and the exchange relation are void. -/
theorem statedSkeinSubmodule_eq_of_boundary_eq_empty (hb : (𝓡∂ 2).boundary S = ∅) (R : Type*)
    [CommRing R] (r : Rˣ) :
    statedSkeinSubmodule o R r =
      TangleSkein.relSubmodule o ((𝓡∂ 2).boundary S) ℤˣ R (r ^ 2) := by
  have hdisc : ∀ ψ : EuclideanHalfSpace 2 → S, ¬ IsOrientedHalfDisc o ψ := fun ψ hψ =>
    false_of_boundary_eq_empty hb ψ (x := PuncturedHalfPlane.pt 0 0 le_rfl) rfl (hψ.2.2.2 _)
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono fun _ hx => Or.inl (Or.inl (Or.inl hx)))
  rintro x (((hx | ⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩) | ⟨T, T', ⟨ψ, f, hψ, -⟩ | ⟨ψ, f, hψ, -⟩, -⟩) |
    ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩)
  · exact Submodule.subset_span hx
  all_goals exact absurd hψ (hdisc ψ)

/-- Without boundary the stated skein module has no relations but those of tangles. -/
theorem StatedSkein.bijective_ofTangleSkein_of_boundary_eq_empty (hb : (𝓡∂ 2).boundary S = ∅)
    (R : Type*) [CommRing R] (r : Rˣ) : Bijective (StatedSkein.ofTangleSkein o R r) := by
  refine ⟨(injective_iff_map_eq_zero (StatedSkein.ofTangleSkein o R r)).2 fun x hx => ?_,
    fun y => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hv : v ∈ statedSkeinSubmodule o R r := (Submodule.Quotient.mk_eq_zero _).1 hx
    rw [statedSkeinSubmodule_eq_of_boundary_eq_empty o hb R r] at hv
    exact (Submodule.Quotient.mk_eq_zero _).2 hv
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk v, rfl⟩

/-- Without boundary the reduced stated skein algebra is the stated one. -/
theorem ReducedStatedSkein.bijective_ofStatedSkein_of_boundary_eq_empty
    (hb : (𝓡∂ 2).boundary S = ∅) (R : Type*) [CommRing R] (r : Rˣ) :
    Bijective (ReducedStatedSkein.ofStatedSkein o R r) := by
  refine ⟨(injective_iff_map_eq_zero (ReducedStatedSkein.ofStatedSkein o R r)).2 fun x hx => ?_,
    ReducedStatedSkein.ofStatedSkein_surjective⟩
  rw [ReducedStatedSkein.ofStatedSkein_eq_zero_iff] at hx
  have hle : StatedSkein.badArcIdeal o R r ≤ ⊥ := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨T, ⟨T₀, ⟨ψ, f, hψ, -⟩, -⟩, -⟩
    exact (false_of_boundary_eq_empty hb ψ (x := PuncturedHalfPlane.pt 0 1 le_rfl) rfl
      (hψ.2.2.2.1 _ (PuncturedHalfPlane.ne_zero_of_val (Or.inr (by simp))))).elim
  exact (TwoSidedIdeal.mem_bot _).1 (hle hx)

/-- **The reduced stated skein algebra of a surface without boundary** is the Kauffman bracket
skein module of the thickened surface. -/
theorem exists_linearEquiv_skeinModule_reduced [T2Space S] (hb : (𝓡∂ 2).boundary S = ∅)
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Ψ : SkeinModule (thickenedOrientation o) R (r ^ 2) ≃ₗ[R] ReducedStatedSkein o R r,
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        K.1.1 = (L : Set (S × ℝ)) → Ψ (SkeinModule.mk (thickenedOrientation o) R (r ^ 2) L) =
          ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r K) := by
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  obtain ⟨B, hB, hBK⟩ :=
    exists_algHom_bijective_skeinModule_coarseStatedSkein o R (r ^ 2)
  let P : SkeinModule (thickenedOrientation o) R (r ^ 2) →ₗ[R] ReducedStatedSkein o R r :=
    (ReducedStatedSkein.ofStatedSkein o R r).toLinearMap ∘ₗ
      (StatedSkein.ofTangleSkein o R r ∘ₗ B.toLinearMap)
  have hP : Bijective P :=
    (ReducedStatedSkein.bijective_ofStatedSkein_of_boundary_eq_empty o hb R r).comp
      ((StatedSkein.bijective_ofTangleSkein_of_boundary_eq_empty o hb R r).comp hB)
  refine ⟨LinearEquiv.ofBijective P hP, fun L K h => ?_⟩
  show ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.ofTangleSkein o R r (B _)) = _
  rw [hBK L K h]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Without boundary a multicurve is a simple diagram. -/
theorem isSimpleDiagram_of_isMulticurve (hb : (𝓡∂ 2).boundary S = ∅) {C : Set S}
    (hC : IsMulticurve C) : IsSimpleDiagram (𝓡∂ 2) C := by
  obtain ⟨n, c, hc, hdis, rfl⟩ := hC
  refine ⟨⟨n, 0, c, fun j => j.elim0, fun i => ⟨(hc i).1,
      (hc i).2, by rw [hb]; exact disjoint_empty _⟩,
    fun j => j.elim0, hdis, fun j => j.elim0, fun _ j => j.elim0,
    by simp, ?_⟩, fun x => ?_⟩
  · ext y
    simp [hb]
  · rintro ⟨ψ, -, -, hψ, -⟩
    exact false_of_boundary_eq_empty hb ψ (x := PuncturedHalfPlane.pt 0 0 le_rfl) rfl (hψ _)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Without boundary a simple diagram is a multicurve. -/
theorem isMulticurve_of_isSimpleDiagram (hb : (𝓡∂ 2).boundary S = ∅) {C : Set S}
    (hC : IsSimpleDiagram (𝓡∂ 2) C) : IsMulticurve C := by
  obtain ⟨⟨n, m, c, γ, hc, hγ, hdis, -, -, hCeq, -⟩, -⟩ := hC
  have : IsEmpty (Fin m) := ⟨fun j => by
    have h0 := ((hγ j).2 0).2 (Or.inl rfl)
    rw [hb] at h0
    exact h0⟩
  refine ⟨n, c, fun i => ⟨(hc i).1, (hc i).2.1⟩, hdis, ?_⟩
  simp [hCeq]

namespace ReducedStatedSkein

/-- **Müller's basis theorem for a surface without boundary.** -/
theorem mullerBasis_basis_of_boundary_eq_empty [T2Space S] (hb : (𝓡∂ 2).boundary S = ∅)
    (R : Type*) [CommRing R] (r : Rˣ) :
    LinearIndependent R (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤ := by
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_skeinModule_reduced o hb R r
  obtain ⟨b, hbC⟩ := exists_basis_curveClass_smoothMulticurveClass o R (r ^ 2)
  have hset : mullerBasis o R r = range (b.map Ψ) := by
    ext x
    constructor
    · rintro ⟨T, ⟨hD, hfib, -⟩, rfl⟩
      obtain ⟨n, m, c, γ, ζ, η, ρ, σ, h, hρ, hsys, -, -, -, -, -, hζ, -, hunion, hT, -⟩ :=
        MullerSmoothing.exists_vertical_of_ordConnected T hD hfib
      obtain rfl := h.eq_zero_of_boundaryless
      simp only [iUnion_of_empty (s := fun k : Fin 0 => γ k '' Icc 0 1), union_empty] at hunion
      have hC : IsSmoothMulticurve (⋃ i, range (c i)) := by
        refine (isMulticurve_of_isSimpleDiagram hb (hunion ▸ hD)).isSmoothMulticurve fun p hp => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        rw [connectedComponentIn_iUnion_eq (fun j => hsys.isSmoothSimpleClosedCurve j)
          hsys.pairwise_disjoint_range hi]
        exact hsys.isSmoothSimpleClosedCurve i
      let L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := ⟨_, n, _, h.1.1, rfl⟩
      obtain ⟨L', hL', -⟩ := exists_framedLink_isFramingOf_prod_Icc
        (fun i => hsys.isSmoothSimpleClosedCurve i) hsys.pairwise_disjoint_range
      have hiso : L.BandIsotopic L' := by
        refine ⟨n, fun u i => verticalBand (c i) (fun t => (1 - u) * ζ i t) ((1 - u) * ρ + u),
          fun i => ?_, fun u hu => ?_, ?_, ?_⟩
        · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => c i q.2)
            ((hsys.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
            (h := fun q : ℝ × ℝ => (1 - q.1) * ζ i q.2)
            ((contDiff_const.sub contDiff_fst).mul ((hζ i).1.comp contDiff_snd))
            (r := fun u => (1 - u) * ρ + u) (by fun_prop)
        · refine isBandFamily_verticalBand (fun _ => ?_) hsys.contMDiff
            (fun i => contDiff_const.mul (hζ i).1) hsys.periodic
            (fun i t => congrArg ((1 - u) * ·) ((hζ i).2 t)) hsys.mfderiv_ne_zero
            (fun i j t t' e => Or.inl (hsys.eq_imp i j t t' e)) hsys.isInteriorPoint
          rcases hu.2.lt_or_eq with hlt | rfl
          · nlinarith [mul_pos (sub_pos.2 hlt) hρ, hu.1]
          · simp
        · show bandSet _ = bandSet _
          simp
        · rw [hL']
          simp only [sub_self, zero_mul, zero_add]
          rw [bandSet_verticalBand_const_const c 0 one_pos]
          simp
      refine ⟨SmoothMulticurveClass.mk _ hC, ?_⟩
      rw [Module.Basis.map_apply, hbC _ _ ⟨hC, rfl⟩, curveClass_eq_mk_of_coe_eq o R (r ^ 2) hL',
        ← SkeinModule.mk_eq_of_isotopic _ R (r ^ 2) hiso.isotopic,
        hΨ L (StatedTangle.ofParam h σ) (bandSystemSet_fin_zero_right _ _)]
      exact congrArg (ofStatedSkein o R r)
        (congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q (1 : R))) hT.symm)
    · rintro ⟨cl, rfl⟩
      obtain ⟨C, hC⟩ := cl.exists_mem
      have hCm := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
      obtain ⟨n, γ, hγ, hCγ⟩ := hCm.exists_isCurveSystem
      obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc
        (fun i => hγ.isSmoothSimpleClosedCurve i) hγ.pairwise_disjoint_range
      rw [← hCγ] at hL
      let K : StatedSurfaceTangle (𝓡∂ 2) S := RibbonCurl.ofLink _ _ L
      have hK : K.1.1 = C ×ˢ Icc (-1 : ℝ) 1 := hL
      refine ⟨K, ⟨?_, fun z => ?_, fun p hp q hq h => ?_, fun x _ l p hp => ?_, fun ψ hψ => ?_⟩, ?_⟩
      · rw [hK, fst_image_prod _ ⟨0, by norm_num⟩]
        exact isSimpleDiagram_of_isMulticurve hb (hCm.isMulticurve o)
      · rw [hK]
        by_cases hz : z ∈ C
        · convert (ordConnected_Icc : (Icc (-1 : ℝ) 1).OrdConnected) using 1
          ext h
          simp [hz]
        · convert (ordConnected_empty : (∅ : Set ℝ).OrdConnected) using 1
          ext h
          simp [hz]
      · obtain ⟨ψ, hψ, -⟩ := h
        exact (false_of_boundary_eq_empty hb ψ (x := PuncturedHalfPlane.pt 0 0 le_rfl) rfl
            (hψ.2.2.2 _)).elim
      · exact absurd hp (notMem_empty p)
      · exact (false_of_boundary_eq_empty hb ψ (x := PuncturedHalfPlane.pt 0 1 le_rfl) rfl
          (hψ.2.2 _ (PuncturedHalfPlane.ne_zero_of_val (Or.inr (by simp))))).elim
      · rw [Module.Basis.map_apply, hbC _ _ hC, curveClass_eq_mk_of_coe_eq o R (r ^ 2) hL,
          hΨ L K rfl]
  rw [hset]
  exact ⟨LinearIndependent.linearIndepOn_id (b.map Ψ).linearIndependent, (b.map Ψ).span_eq⟩

end ReducedStatedSkein

end Skein
