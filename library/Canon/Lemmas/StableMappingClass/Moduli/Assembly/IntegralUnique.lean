/-
The integrals of Deligne–Mumford data are those of the orbifold atlases.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Uniqueness

/-!
# The integrals of the atlases

Where the charts have ball families in all open sets, every open set of a space of stable curves
contains the centre of a local universal family, which the integral of an atlas and that of
Deligne–Mumford data count alike.  So they agree.

## Main results

* `exists_isLocalFamily`: local universal families centre in every open set.
* `integral_eq_of_countsPoint`: the agreement.
-/

open Set Metric Topology ModuliIntersectionData AlgebraicTopology

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d : ℕ}

/-- **Local universal families centre in every open set.** -/
theorem exists_isLocalFamily
    (hchart : ∀ C : StableNodalCurve g n, ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c)
    {O : Set (StableNodalCurve.Moduli g n)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) d φ B ∧
      φ ⟨0, mem_ball_self one_pos⟩ ∈ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨c, hc0, hc⟩ := hchart C
  obtain ⟨W, hW, hWo, hWne, hinj⟩ := c.exists_injOn (U := c.source ∩ c.toFun ⁻¹' O)
    inter_subset_left (c.continuousOn.isOpen_inter_preimage c.isOpen_source hO)
    ⟨0, c.zero_mem, by rwa [mem_preimage, hc0]⟩
  obtain ⟨v₀, r, hr, hball, B, hB, hBeq⟩ := hc W (fun w hw => (hW hw).1) hWo hWne
  set A : ball (0 : Fin d → ℂ) 1 → Fin d → ℂ := fun b => v₀ + (r : ℂ) • (b : Fin d → ℂ) with hA
  have hAW : ∀ b, A b ∈ W := fun b => hball <| by
    rw [mem_ball_iff_norm, hA, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 b.2)
  have hAc : Continuous A := by fun_prop
  have hAi : Function.Injective A := fun a b h => Subtype.ext <|
    smul_right_injective _ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h)
  have hAo : IsOpenMap A :=
    ((Homeomorph.addLeft v₀).isOpenMap.comp
      (isOpenMap_smul₀ (Complex.ofReal_ne_zero.2 hr.ne'))).comp
      isOpen_ball.isOpenMap_subtype_val
  refine ⟨fun b => StableNodalCurve.Moduli.mk (B b), B, ⟨?_, fun _ => rfl, hB⟩, ?_⟩
  · simp only [hBeq]
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (c.continuousOn.comp_continuous hAc fun b => (hW (hAW b)).1)
      (fun a b h => hAi (hinj (hAW a) (hAW b) h)) fun U hU => ?_
    rw [show (fun b => c.toFun (A b)) '' U = c.toFun '' (A '' U) by rw [image_image]]
    refine c.isOpen_image _ ?_ (hAo U hU)
    rintro _ ⟨b, -, rfl⟩
    exact (hW (hAW b)).1
  · simp only [hBeq]
    exact (hW (hAW ⟨0, mem_ball_self one_pos⟩)).2

/-- **A functional which counts the centres of local universal families is the integral of the
atlas.** -/
theorem integral_eq_of_countsPoint [T2Space (StableNodalCurve.Moduli g n)]
    [CompactSpace (StableNodalCurve.Moduli g n)] (hd : d ≠ 0)
    {weight : StableNodalCurve.Moduli g n → ℕ}
    {chart : StableNodalCurve.Moduli g n → OrbifoldChart d (StableNodalCurve.Moduli g n)}
    (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve g n, C.nodes = 0 →
      weight (StableNodalCurve.Moduli.mk C) = C.automorphismCount)
    (hlift : ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) d φ B →
      ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → Fin d → ℂ) (hU : U ⊆ ball 0 1), IsOpen U ∧
        0 ∈ U ∧ DifferentiableOn ℂ ψ U ∧
        MapsTo ψ U (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
        ∀ b (hb : b ∈ U), (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (ψ b) = φ ⟨b, hU hb⟩)
    (hchart : ∀ C : StableNodalCurve g n, ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c)
    {J : ComplexCohomology (StableNodalCurve.Moduli g n) →ₗ[ℂ] ℂ}
    (hJ : ∀ k (a : singularCohomologyB ℂ (StableNodalCurve.Moduli g n) ℂ k), k ≠ 2 * d →
      J (ComplexCohomology.of k a) = 0)
    (hJpoint : ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) d φ B →
      CountsPoint φ (B ⟨0, mem_ball_self one_pos⟩).automorphismCount J) :
    J = h.integral := by
  refine h.eq_integral hd hJ fun O hO hne => ?_
  obtain ⟨φ, B, hφ, hmem⟩ := exists_isLocalFamily hchart hO hne
  obtain ⟨U, ψ, hU, hUo, h0, hψ, hψs, heq⟩ := hlift φ B hφ
  have hw : weight (φ ⟨0, mem_ball_self one_pos⟩) =
      (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
    rw [hφ.2.1]
    exact hweight _ (hφ.2.2.1 _)
  refine ⟨φ, _, hφ.1, hmem, ?_, hJpoint φ B hφ, hw ▸ h.countsPoint_integral hφ.1 hUo h0 hU hψ hψs
    heq⟩
  obtain ⟨v, hv, hvx⟩ : φ ⟨0, mem_ball_self one_pos⟩ ∈
      (chart (φ ⟨0, mem_ball_self one_pos⟩)).target :=
    ⟨ψ 0, hψs h0, heq 0 h0⟩
  rw [← hw, ← hvx, h.weight_eq _ v hv]
  exact Nat.card_ne_zero.2 ⟨⟨⟨1, by rw [map_one]; rfl⟩⟩, inferInstance⟩

end StableMappingClass.Moduli
