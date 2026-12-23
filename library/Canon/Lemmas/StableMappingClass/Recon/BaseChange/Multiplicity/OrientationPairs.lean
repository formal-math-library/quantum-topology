/-
Atlases whose integrals are those of Deligne–Mumford data, also for pairs and triples of spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.ChartOf
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Pairs
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Presented

/-!
# Integrals of pairs and triples as integrals of product atlases

Every stable space of Deligne–Mumford data, the point `M(0, 3)` included, has an atlas which
admits all charts with families and whose integral is that of the data.  The integral of a product
atlas takes on cross products the product of the integrals, so for such atlases it is the integral
over the pair or the triple: no scalar appears.

## Main results

* `StableMappingClass.Recon.exists_isOrbifoldAtlas_space_integral`: the atlases.
* `StableMappingClass.Recon.exists_isGluingHomeomorph_atlases`: for gluing homeomorphisms.
* `integral_prod_eq_pairIntegral`, `integral_prod_eq_leftTripleIntegral`,
  `integral_prod_eq_rightTripleIntegral`: pairs and triples.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- A functional with the values of the integrals on cross products is the integral of the
product atlas. -/
theorem integral_prod_eq_of_cross {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {d d' : ℕ} {w : X → ℕ} {c : X → OrbifoldChart d X} {w' : Y → ℕ}
    {c' : Y → OrbifoldChart d' Y} (hA : IsOrbifoldAtlas w c) (hB : IsOrbifoldAtlas w' c')
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ k))
    {Q : ComplexCohomology (X × Y) →ₗ[ℂ] ℂ}
    (hQ : ∀ a b, Q (pairClass a b) = hA.integral a * hB.integral b) :
    (hA.prod hB).integral = Q :=
  LinearMap.ext fun z => by
    induction mem_span_pairClass hX z using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, -, -, -, -, rfl⟩ := hz
      rw [hQ]
      exact hA.integral_prod_cross hB a b
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul t y _ hy => rw [map_smul, map_smul, hy]

variable {M : ModuliIntersectionData.{1}}

/-- **Atlases with all family charts and the integrals of the data**, in every dimension. -/
theorem exists_isOrbifoldAtlas_space_integral (hM : M.IsDeligneMumford) {g n : ℕ}
    (hs : 2 < 2 * g + n) (e : M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hint : (∀ k (a : singularCohomologyB ℂ (M.space g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
        M.integral g n (ComplexCohomology.of k a) = 0) ∧
      ∀ φ C, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C →
        CountsPoint (fun b => e.symm (φ b)) (C ⟨0, by simp⟩).automorphismCount
          (M.integral g n)) :
    ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n))
      (_ : ConnectedSpace (M.space g n)) (weight : M.space g n → ℕ)
      (chart : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n))
      (h : IsOrbifoldAtlas weight chart), h.integral = M.integral g n ∧
        ∀ c, IsFamilyChart c → (c.mapHomeomorph e.symm).IsChartOf weight chart := by
  have := connectedSpace_space hM hs
  by_cases hd : 3 * g + n - 3 = 0
  · -- the point
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    obtain ⟨weight, chart, hatlas, hweight, hprop⟩ := exists_isOrbifoldAtlas_of (P := IsFamilyChart)
      fun C => (exists_orbifoldChart hs C).imp fun _ hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    have := t2Space 0 3
    have := compactSpace_moduli 0 3
    have := e.symm.t2Space
    have := e.symm.compactSpace
    have := subsingleton_space_zero_three hM
    have h := hatlas.mapHomeomorph e.symm
    refine ⟨inferInstance, inferInstance, inferInstance, _, _, h, ?_,
      fun c hc => hc.isChartOf e h (fun y => ⟨_, (hprop _).2, rfl⟩)⟩
    refine DirectSum.linearMap_ext ℂ fun l => LinearMap.ext fun a => ?_
    change h.integral (ComplexCohomology.of l a) = M.integral 0 3 (ComplexCohomology.of l a)
    by_cases hl : l = 0
    · subst hl
      obtain ⟨t, ht⟩ := h.exists_eq_smul_one a
      obtain ⟨y⟩ := (inferInstance : Nonempty (M.space 0 3))
      obtain ⟨C, hC⟩ := exists_mk_eq (e y)
      have h1 := h.integral_one_mul_weight y
      rw [show (weight ∘ e.symm.symm) y = 1 by
        rw [Function.comp_apply, show e.symm.symm y = StableNodalCurve.Moduli.mk C from hC.symm,
          hweight C (smooth_of_zero_three C).1, automorphismCount_zero_three],
        Nat.cast_one, mul_one] at h1
      rw [ht, map_smul, map_smul, h1, (integralFacts_of_isDeligneMumford hM).integral_one]
    · rw [h.integral_of_ne hl, hint.1 l a hl]
  · obtain ⟨hT, hC, weight, chart, h, hi, hP⟩ :=
      exists_isOrbifoldAtlas_space_familyCharts hs e hd hint
    exact ⟨hT, hC, inferInstance, weight, chart, h, hi.symm, hP⟩

/-- **Homeomorphisms compatible with the gluings, with atlases in all stable types** and in any
dimension equal to theirs. -/
theorem exists_isGluingHomeomorph_atlases (hM : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n, IsGluingHomeomorph M e ∧
      ∀ g n d, 2 < 2 * g + n → 3 * g + n - 3 = d →
        ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n))
          (_ : ConnectedSpace (M.space g n)) (weight : M.space g n → ℕ)
          (chart : M.space g n → OrbifoldChart d (M.space g n))
          (h : IsOrbifoldAtlas weight chart), h.integral = M.integral g n ∧
            ∀ c, IsFamilyChart c → (c.mapHomeomorph (e g n).symm).IsChartOf weight chart := by
  obtain ⟨e, hr, hs, hn, hg, -, hint, -⟩ := id hM
  refine ⟨e, ⟨hr, hs, hn, fun g n Γ Cs C hC => hg g n Γ Cs C _ (slot_graphLeg Γ) hC⟩,
    fun g n d hst hd => ?_⟩
  subst hd
  exact exists_isOrbifoldAtlas_space_integral hM hst (e g n) (hint g n hst)

variable (hM : M.IsDeligneMumford) {g₁ n₁ g₂ n₂ g₃ n₃ d₁ d₂ d₃ : ℕ}
  [T2Space (M.space g₁ n₁)] [CompactSpace (M.space g₁ n₁)] [ConnectedSpace (M.space g₁ n₁)]
  [T2Space (M.space g₂ n₂)] [CompactSpace (M.space g₂ n₂)] [ConnectedSpace (M.space g₂ n₂)]
  {w₁ : M.space g₁ n₁ → ℕ} {c₁ : M.space g₁ n₁ → OrbifoldChart d₁ (M.space g₁ n₁)}
  {w₂ : M.space g₂ n₂ → ℕ} {c₂ : M.space g₂ n₂ → OrbifoldChart d₂ (M.space g₂ n₂)}
  {hA : IsOrbifoldAtlas w₁ c₁} {hB : IsOrbifoldAtlas w₂ c₂}

include hM in
/-- **The integral of a product atlas of two stable spaces** is the integral over the pair. -/
theorem integral_prod_eq_pairIntegral (h₁ : 2 < 2 * g₁ + n₁)
    (hiA : hA.integral = M.integral g₁ n₁) (hiB : hB.integral = M.integral g₂ n₂) :
    (hA.prod hB).integral = pairIntegral M g₁ n₁ g₂ n₂ :=
  integral_prod_eq_of_cross hA hB (finiteDimensional_cohomology_space hM h₁) fun a b => by
    rw [hiA, hiB]
    exact pairIntegral_cross hM g₁ n₁ g₂ n₂ a b

variable [T2Space (M.space g₃ n₃)] [CompactSpace (M.space g₃ n₃)] [ConnectedSpace (M.space g₃ n₃)]
  {w₃ : M.space g₃ n₃ → ℕ} {c₃ : M.space g₃ n₃ → OrbifoldChart d₃ (M.space g₃ n₃)}
  {hC : IsOrbifoldAtlas w₃ c₃}

include hM in
/-- **The integral of a product atlas of three stable spaces**, the pair first. -/
theorem integral_prod_eq_leftTripleIntegral (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂)
    (hiA : hA.integral = M.integral g₁ n₁) (hiB : hB.integral = M.integral g₂ n₂)
    (hiC : hC.integral = M.integral g₃ n₃) :
    ((hA.prod hB).prod hC).integral = leftTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃ :=
  integral_prod_eq_of_cross (hA.prod hB) hC (finiteDimensional_cohomology_pair hM h₁ h₂)
    (Q := leftTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃) fun u c => by
    rw [integral_prod_eq_pairIntegral hM h₁ hiA hiB, hiC]
    exact leftTripleIntegral_pairClass hM h₁ u c

include hM in
/-- **The integral of a product atlas of three stable spaces**, the pair last. -/
theorem integral_prod_eq_rightTripleIntegral (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂)
    (hiA : hA.integral = M.integral g₁ n₁) (hiB : hB.integral = M.integral g₂ n₂)
    (hiC : hC.integral = M.integral g₃ n₃) :
    (hA.prod (hB.prod hC)).integral = rightTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃ :=
  integral_prod_eq_of_cross hA (hB.prod hC) (finiteDimensional_cohomology_space hM h₁)
    (Q := rightTripleIntegral M g₁ n₁ g₂ n₂ g₃ n₃) fun a u => by
    rw [integral_prod_eq_pairIntegral hM h₂ hiB hiC, hiA]
    exact rightTripleIntegral_pairClass hM h₂ a u

end StableMappingClass.Recon
