/-
The product of two orbifold atlases and its integral.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Acyclic
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Coordinates
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Orbifold

/-!
# The product of two orbifolds

The products of the charts are an atlas of the product.  For connected compact orbifolds the
cross product of the fundamental cycles gives a functional which, like the integral of the
product, vanishes off the top degree; so the two are proportional, and the integral of the
product takes on cross products a fixed non-zero multiple of the product of the integrals.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.prod`: the product of two charts.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.crossIntegral`: the functional of the cross product.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.prod`: the product atlas.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_integral_prod_cross`: its integral.
* `StableMappingClass.Recon.slice`: the slice over a point of the second factor.
-/

open AlgebraicTopology Set Topology DirectSum
open StableMappingClass.Recon

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- Coordinates of a sum as pairs of coordinates. -/
def splitCoord (d d' : ℕ) : (Fin (d + d') → ℂ) ≃L[ℂ] (Fin d → ℂ) × (Fin d' → ℂ) :=
  ((LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d') ℂ ℂ)).toContinuousLinearEquiv

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d d' : ℕ}

/-- The product of two charts. -/
def OrbifoldChart.prod (c : OrbifoldChart d X) (c' : OrbifoldChart d' Y) :
    OrbifoldChart (d + d') (X × Y) where
  G := c.G × c'.G
  act :=
    { toFun := fun γ =>
        ((splitCoord d d').trans ((c.act γ.1).prodCongr (c'.act γ.2))).trans (splitCoord d d').symm
      map_one' := ContinuousLinearEquiv.ext (funext fun v => by
        simp only [Prod.fst_one, Prod.snd_one, map_one]
        exact (splitCoord d d').symm_apply_apply v)
      map_mul' := fun γ γ' => ContinuousLinearEquiv.ext (funext fun v => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        exact congrArg (splitCoord d d').symm (congrArg (Prod.map (c.act γ.1) (c'.act γ.2))
          ((splitCoord d d').apply_symm_apply (c.act γ'.1 (splitCoord d d' v).1,
            c'.act γ'.2 (splitCoord d d' v).2)).symm)) }
  source := splitCoord d d' ⁻¹' (c.source ×ˢ c'.source)
  isOpen_source := (c.isOpen_source.prod c'.isOpen_source).preimage (splitCoord d d').continuous
  convex_source := (c.convex_source.prod c'.convex_source).linear_preimage
    ((splitCoord d d').toLinearEquiv.toLinearMap.restrictScalars ℝ)
  zero_mem := by simp [c.zero_mem, c'.zero_mem]
  act_mem γ v hv := by
    simpa using ⟨c.act_mem γ.1 _ hv.1, c'.act_mem γ.2 _ hv.2⟩
  toFun v := (c.toFun (splitCoord d d' v).1, c'.toFun (splitCoord d d' v).2)
  continuousOn :=
    (c.continuousOn.prodMap c'.continuousOn).comp (splitCoord d d').continuous.continuousOn
      fun _ hv => hv
  isOpen_image U hU hUo := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨A, B, hA, hB, hvA, hvB, hAB⟩ := isOpen_prod_iff.1
      (hUo.preimage (splitCoord d d').symm.continuous) _ _
      (show (splitCoord d d').symm ((splitCoord d d' v).1, (splitCoord d d' v).2) ∈ U by
        rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]; exact hv)
    refine ⟨(c.toFun '' (A ∩ c.source)) ×ˢ (c'.toFun '' (B ∩ c'.source)), ?_,
      (c.isOpen_image _ inter_subset_right (hA.inter c.isOpen_source)).prod
        (c'.isOpen_image _ inter_subset_right (hB.inter c'.isOpen_source)),
      mem_image_of_mem _ ⟨hvA, (hU hv).1⟩, mem_image_of_mem _ ⟨hvB, (hU hv).2⟩⟩
    rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨(splitCoord d d').symm (a, b), hAB ⟨ha.1, hb.1⟩, by simp⟩
  eq_iff v hv w hw := by
    rw [Prod.mk.injEq, c.eq_iff _ hv.1 _ hw.1, c'.eq_iff _ hv.2 _ hw.2]
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      exact ⟨(a, b), (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext ha hb)⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨⟨γ.1, by simp⟩, γ.2, by simp⟩

/-- The stabiliser in a product of charts. -/
theorem OrbifoldChart.stabilizerCard_prod (c : OrbifoldChart d X) (c' : OrbifoldChart d' Y)
    (v : Fin (d + d') → ℂ) : (c.prod c').stabilizerCard v =
      c.stabilizerCard (splitCoord d d' v).1 * c'.stabilizerCard (splitCoord d d' v).2 := by
  rw [OrbifoldChart.stabilizerCard, OrbifoldChart.stabilizerCard, OrbifoldChart.stabilizerCard,
    ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans Equiv.subtypeProdEquivProd)
  intro γ
  change (splitCoord d d').symm (_, _) = v ↔ _
  rw [ContinuousLinearEquiv.symm_apply_eq, Prod.ext_iff]
  exact Iff.rfl

/-- Products of compatible charts are compatible. -/
theorem OrbifoldChart.IsCompatible.prod {c₁ c₁' : OrbifoldChart d X} {c₂ c₂' : OrbifoldChart d' Y}
    (h : c₁.IsCompatible c₁') (h' : c₂.IsCompatible c₂') :
    (c₁.prod c₂).IsCompatible (c₁'.prod c₂') := by
  intro U hU hUo hne hmap
  obtain ⟨v, hv⟩ := hne
  obtain ⟨A, B, hA, hB, hvA, hvB, hAB⟩ := isOpen_prod_iff.1
    (hUo.preimage (splitCoord d d').symm.continuous) _ _
    (show (splitCoord d d').symm ((splitCoord d d' v).1, (splitCoord d d' v).2) ∈ U by
      rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]; exact hv)
  have hsub : ∀ a ∈ A, ∀ b ∈ B, a ∈ c₁.source ∧ b ∈ c₂.source ∧
      c₁.toFun a ∈ c₁'.target ∧
        c₂.toFun b ∈ c₂'.target := by
    intro a ha b hb
    have hmem : (splitCoord d d').symm (a, b) ∈ U := hAB ⟨ha, hb⟩
    obtain ⟨w, hw, hwe⟩ := hmap hmem
    have h1 := hU hmem
    simp only [OrbifoldChart.prod, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at h1 hwe
    exact ⟨h1.1, h1.2, ⟨_, hw.1, congrArg Prod.fst hwe⟩, ⟨_, hw.2, congrArg Prod.snd hwe⟩⟩
  obtain ⟨W₁, hW₁A, hW₁, ⟨a, ha⟩, φ, hφ, hφi, hφm, hφe⟩ := h A
    (fun a ha => (hsub a ha _ hvB).1) hA ⟨_, hvA⟩ fun a ha => (hsub a ha _ hvB).2.2.1
  obtain ⟨W₂, hW₂B, hW₂, ⟨b, hb⟩, ψ, hψ, hψi, hψm, hψe⟩ := h' B
    (fun b hb => (hsub _ hvA b hb).2.1) hB ⟨_, hvB⟩ fun b hb => (hsub _ hvA b hb).2.2.2
  refine ⟨splitCoord d d' ⁻¹' (W₁ ×ˢ W₂), fun w hw => ?_,
    (hW₁.prod hW₂).preimage (splitCoord d d').continuous,
    ⟨(splitCoord d d').symm (a, b), by simp [ha, hb]⟩,
    fun w => (splitCoord d d').symm (φ (splitCoord d d' w).1, ψ (splitCoord d d' w).2),
    ?_, fun w hw w' hw' he => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have := hAB (show ((splitCoord d d' w).1, (splitCoord d d' w).2) ∈ A ×ˢ B from
      ⟨hW₁A hw.1, hW₂B hw.2⟩)
    rwa [mem_preimage, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] at this
  · refine (splitCoord d d').symm.differentiable.comp_differentiableOn ?_
    exact (hφ.comp (splitCoord d d').differentiable.fst.differentiableOn fun _ hw => hw.1).prodMk
      (hψ.comp (splitCoord d d').differentiable.snd.differentiableOn fun _ hw => hw.2)
  · have he' := (splitCoord d d').symm.injective he
    exact (splitCoord d d').injective (Prod.ext (hφi hw.1 hw'.1 (congrArg Prod.fst he'))
      (hψi hw.2 hw'.2 (congrArg Prod.snd he')))
  · simpa [OrbifoldChart.prod] using ⟨hφm hw.1, hψm hw.2⟩
  · simpa [OrbifoldChart.prod] using ⟨hφe hw.1, hψe hw.2⟩

namespace IsOrbifoldAtlas

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X} {weight' : Y → ℕ}
  {chart' : Y → OrbifoldChart d' Y}

/-- **The product atlas.** -/
theorem prod (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart') :
    IsOrbifoldAtlas (fun z : X × Y => weight z.1 * weight' z.2)
      fun z => (chart z.1).prod (chart' z.2) where
  apply_zero z := Prod.ext (by simpa [OrbifoldChart.prod] using h.apply_zero z.1)
    (by simpa [OrbifoldChart.prod] using h'.apply_zero z.2)
  weight_eq z v hv := by
    change weight ((chart z.1).toFun (splitCoord d d' v).1) *
      weight' ((chart' z.2).toFun (splitCoord d d' v).2) = _
    rw [h.weight_eq _ _ hv.1, h'.weight_eq _ _ hv.2, OrbifoldChart.stabilizerCard_prod]
  compatible z z' := (h.compatible z.1 z'.1).prod (h'.compatible z.2 z'.2)

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

/-- The functional of the cross product of the fundamental cycles. -/
def crossIntegral (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart') :
    ComplexCohomology (X × Y) →ₗ[ℂ] ℂ :=
  ((h.fundamentalCycle.2 : ℂ)⁻¹ * (h'.fundamentalCycle.2 : ℂ)⁻¹) •
    evalCycle (crossChain (2 * d + 2 * d') h.fundamentalCycle.1 h'.fundamentalCycle.1)
      (singularChainBoundary_crossChain rfl h.isIntegrationCycle.boundary_eq_zero
        h'.isIntegrationCycle.boundary_eq_zero)

/-- It integrates cross products. -/
theorem crossIntegral_cross (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    h.crossIntegral h' (pullFst (Y := Y) a * pullSnd (X := X) b) =
      h.integral a * h'.integral b := by
  rw [crossIntegral, integral, integral, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, evalCycle_crossChain rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm]

omit [T2Space X] [CompactSpace X] in
/-- On a connected orbifold every class of degree zero is a multiple of the unit. -/
theorem exists_eq_smul_one [ConnectedSpace X] (h : IsOrbifoldAtlas weight chart)
    (c : singularCohomologyB ℂ X ℂ 0) :
    ∃ r : ℂ, ComplexCohomology.of 0 c = r • (1 : ComplexCohomology X) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let f : X → ℂ := fun x => φ.1 (SingularSimplex.vertexAt x)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).2 fun x => by
    obtain ⟨N, r, hN, hxN, -, hr⟩ := (isAcyclicAt_of_isOrbifoldAtlas h x).exists_const univ
      isOpen_univ (mem_univ x) φ.1 (isRelCocycleOn_univ_iff.2 fun σ _ => by
        rw [mem_singularCocycles_iff.1 φ.2]; rfl)
    have hval : ∀ y ∈ N, f y = r := fun y hy => sub_eq_zero.1 (hr (SingularSimplex.vertexAt y)
      fun t => by rw [toMap_vertexAt_apply]; exact hy)
    exact ⟨N, hN, hxN, fun y hy => (hval y hy).trans (hval x hxN).symm⟩
  refine ⟨f x₀, ?_⟩
  have h1 : (1 : ComplexCohomology X) = ComplexCohomology.of 0
      (Submodule.Quotient.mk (constantCocycle ℂ X (1 : ℂ))) := rfl
  rw [h1]
  refine Eq.trans ?_ ((ComplexCohomology.of 0).map_smul (f x₀) _)
  refine congrArg _ (congrArg _ (Subtype.ext (funext fun σ => ?_)))
  obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
  exact (hf.apply_eq_of_preconnectedSpace x x₀).trans (mul_one _).symm

/-- In positive dimension the integral is not zero. -/
theorem integral_ne_zero [Nonempty X] (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0) :
    h.integral ≠ 0 := fun h0 => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : (1 : ComplexCohomology X) = ComplexCohomology.of 0
      (Submodule.Quotient.mk (constantCocycle ℂ X (1 : ℂ))) := rfl
  have := congrArg (evalCycle (Finsupp.single (SingularSimplex.vertexAt x) 1) rfl)
    ((h.eq_zero_of_forall_integral_mul hd (β := 1) fun γ => by rw [h0]; rfl).symm.trans h1)
  rw [map_zero] at this
  erw [evalCycle_of_mk] at this
  rw [Finsupp.linearCombination_single, one_smul] at this
  exact zero_ne_one this

/-- The functional of the cross product is a multiple of the integral of the product. -/
theorem exists_crossIntegral_eq_smul [ConnectedSpace X] [ConnectedSpace Y]
    (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart') (hd : d + d' ≠ 0) :
    ∃ r : ℂ, h.crossIntegral h' = r • (h.prod h').integral := by
  classical
  set H := h.prod h'
  obtain ⟨β, hβ⟩ := H.exists_forall_integral_mul_eq hd (h.crossIntegral h')
  obtain ⟨r, hr⟩ := H.exists_eq_smul_one (β 0)
  refine ⟨r, ?_⟩
  refine DirectSum.linearMap_ext ℂ fun l => LinearMap.ext fun c => ?_
  change h.crossIntegral h' (ComplexCohomology.of l c) = r • H.integral (ComplexCohomology.of l c)
  by_cases hl : l = 2 * (d + d')
  · rw [← hβ, H.integral_mul_of_eq (k := 0) (by omega) β c, hr, smul_mul_assoc, one_mul,
      map_smul]
  · rw [H.integral_of_ne hl, smul_zero, crossIntegral, LinearMap.smul_apply,
      evalCycle_of_ne _ _ (by omega), smul_zero]

/-- **The integral of a product** takes on cross products a fixed non-zero multiple of the product
of the integrals. -/
theorem exists_integral_prod_cross [ConnectedSpace X] [ConnectedSpace Y]
    (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart') (hd : d + d' ≠ 0)
    (hX : h.integral ≠ 0) (hY : h'.integral ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (a : ComplexCohomology X) (b : ComplexCohomology Y),
      (h.prod h').integral (pullFst (Y := Y) a * pullSnd (X := X) b) =
        κ * (h.integral a * h'.integral b) := by
  obtain ⟨r, hP⟩ := h.exists_crossIntegral_eq_smul h' hd
  set H := h.prod h'
  have hr0 : r ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, h.integral a ≠ 0 := by
      by_contra! h0
      exact hX (LinearMap.ext h0)
    obtain ⟨b, hb⟩ : ∃ b, h'.integral b ≠ 0 := by
      by_contra! h0
      exact hY (LinearMap.ext h0)
    intro h0
    have := h.crossIntegral_cross h' a b
    rw [hP, h0, zero_smul] at this
    exact mul_ne_zero ha hb this.symm
  refine ⟨r⁻¹, inv_ne_zero hr0, fun a b => ?_⟩
  rw [← h.crossIntegral_cross h', hP, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hr0, one_mul]

end IsOrbifoldAtlas

end StableMappingClass.Moduli

namespace StableMappingClass.Recon

/-- The slice over a point of the second factor. -/
def slice {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P] (p : P) : C(Y, Y × P) :=
  ⟨fun y => (y, p), by fun_prop⟩

end StableMappingClass.Recon
