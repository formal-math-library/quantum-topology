import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CocyclePullback
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Dual

/-!
# Push-forward and integration along the fibres

Let `p` map a compact orbifold of dimension `d + 1` to one of dimension `d`, let a class `e` of
degree two push forward to `κ`, and let the fibres over an open set `U` of the base be path
connected and form a surface fibration detected by `e`.  Then for a class `a` with push-forward
`b`, along every transfer of value `r` over a map to `U`, `κ` times the integral of `a` is `r`
times the pull-back of `b`, up to a coboundary.

## Main results

* `smul_integral_sub_smul_mem_coboundaries`: **the comparison**.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology Set StableMappingClass.Moduli ModuliIntersectionData

noncomputable section

namespace StableMappingClass.FibreTransfer

/-- A complex cochain of a space which is a cocycle with the value zero on all cycles is a
coboundary of the singular set. -/
theorem mem_coboundaries_of_forall {X : Type} [TopologicalSpace X] {k : ℕ}
    {τ : singularCochain X ℂ k}
    (h : ∀ w : singularChain X k, singularChainBoundary X k w = 0 →
      Finsupp.linearCombination ℤ τ w = 0) :
    τ ∈ Classifying.coboundaries ℂ (TopCat.toSSet.obj (TopCat.of X)) k := by
  have h' := mem_singularCoboundariesB_of_forall h
  cases k with
  | zero => exact (Submodule.mem_bot ℂ).2 (mem_singularCoboundaries_zero_iff.1 h')
  | succ m =>
    obtain ⟨β, hβ⟩ := h'
    exact ⟨β, hβ⟩

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {weight : X → ℕ}
  {chart : X → OrbifoldChart (d + 1) X} {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d Y}
  {p : C(X, Y)} {U : Set Y} {e : singularCocyclesB ℂ X ℂ 2} {κ r : ℂ}

/-- The push-forward relation on products with a cocycle of the complementary degree, on the
fundamental cycles. -/
theorem mul_linearCombination_cup_eq_of_isPushforward (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') {k q : ℕ} (hqk : q + k = 2 * d)
    {a : singularCocyclesB ℂ X ℂ (k + 2)} {b : singularCocyclesB ℂ Y ℂ k}
    (hab : IsPushforward p h.integral h'.integral
      (ComplexCohomology.of (k + 2) (Submodule.Quotient.mk a))
      (ComplexCohomology.of k (Submodule.Quotient.mk b)))
    {φ : singularCochain Y ℂ q} (hφ : singularCoboundary ℂ Y ℂ q φ = 0) :
    (h'.fundamentalCycle.2 : ℂ) * ((-1 : ℤ) ^ (q * k) • Finsupp.linearCombination ℤ
        (cup q (k + 2) (2 * (d + 1)) (singularCochainMap ℂ ℂ q p φ) a.1) h.fundamentalCycle.1) =
      (h.fundamentalCycle.2 : ℂ) * Finsupp.linearCombination ℤ
        (cup k q (2 * d) b.1 φ) h'.fundamentalCycle.1 := by
  let φc : singularCocyclesB ℂ Y ℂ q := ⟨φ, mem_singularCocycles_iff.2 hφ⟩
  have h1 := hab (ComplexCohomology.of q (Submodule.Quotient.mk φc))
  erw [h'.integral_mul_of (by omega), singularCohomologyRingMap_of] at h1
  erw [of_mul_of_comm, map_zsmul, h.integral_mul_of (by omega)] at h1
  have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
  have hL' : (h'.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h'.isIntegrationCycle.ne_zero
  rw [show (-1 : ℤ) ^ ((k + 2) * q) = (-1) ^ (q * k) by
    rw [show (k + 2) * q = q * k + 2 * q by ring, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq,
      one_pow, mul_one]] at h1
  change (h'.fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ (cup k q (2 * d) b.1 φ) _ =
    (-1 : ℤ) ^ (q * k) • ((h.fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ
      (cup q (k + 2) (2 * (d + 1)) (singularCochainMap ℂ ℂ q p φ) a.1) _) at h1
  rw [zsmul_eq_mul] at h1 ⊢
  field_simp at h1
  linear_combination -h1

/-- The degree of `e` on the fibres, on the fundamental cycles. -/
theorem mul_linearCombination_cup_eq_of_isPushforward_one (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart')
    (he : IsPushforward p h.integral h'.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1))
    {φ : singularCochain Y ℂ (2 * d)} (hφ : singularCoboundary ℂ Y ℂ (2 * d) φ = 0) :
    (h'.fundamentalCycle.2 : ℂ) * Finsupp.linearCombination ℤ
        (cup (2 * d) 2 (2 * (d + 1)) (singularCochainMap ℂ ℂ (2 * d) p φ) e.1)
        h.fundamentalCycle.1 =
      (h.fundamentalCycle.2 : ℂ) * κ * Finsupp.linearCombination ℤ φ h'.fundamentalCycle.1 := by
  let φc : singularCocyclesB ℂ Y ℂ (2 * d) := ⟨φ, mem_singularCocycles_iff.2 hφ⟩
  have h1 := he (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk φc))
  erw [smul_mul_assoc, one_mul, map_smul, singularCohomologyRingMap_of, smul_eq_mul] at h1
  erw [of_mul_of_comm, map_zsmul, h.integral_mul_of (by omega)] at h1
  rw [IsOrbifoldAtlas.integral, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul,
    show (-1 : ℤ) ^ (2 * (2 * d)) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_smul] at h1
  have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
  have hL' : (h'.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h'.isIntegrationCycle.ne_zero
  change κ * ((h'.fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ φ _) =
    (h.fundamentalCycle.2 : ℂ)⁻¹ * Finsupp.linearCombination ℤ
      (cup (2 * d) 2 (2 * (d + 1)) (singularCochainMap ℂ ℂ (2 * d) p φ) e.1) _ at h1
  field_simp at h1
  linear_combination -h1

/-- **The comparison of the push-forward with integration along the fibres.** -/
theorem smul_integral_sub_smul_mem_coboundaries (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') (hd : d ≠ 0)
    (he : IsPushforward p h.integral h'.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1))
    (hU : IsOpen U) (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1))
    {B' : SSet.{0}} {f : B' ⟶ TopCat.toSSet.obj (TopCat.of U)}
    {T : ∀ n, B' _⦋n⦌ →
      Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[n] : SSet.{0}) (n + 2)}
    (hT : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1) r f T)
    {k : ℕ} {a : singularCocyclesB ℂ X ℂ (k + 2)} {b : singularCocyclesB ℂ Y ℂ k}
    (hab : IsPushforward p h.integral h'.integral
      (ComplexCohomology.of (k + 2) (Submodule.Quotient.mk a))
      (ComplexCohomology.of k (Submodule.Quotient.mk b))) :
    κ • integral (T k)
          (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a.1)
        - r • SSet.pullCochain f (singularCochainMap ℂ ℂ k ((ContinuousMap.id Y).restrict U) b.1) ∈
      Classifying.coboundaries ℂ B' k := by
  let a' := singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a.1
  let b' := singularCochainMap ℂ ℂ k ((ContinuousMap.id Y).restrict U) b.1
  have ha' : SSet.coboundary a' = 0 := by
    rw [show SSet.coboundary a' = singularCoboundary ℂ (p ⁻¹' U) ℂ (k + 2) a' from rfl,
      ← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 a.2, map_zero]
  obtain ⟨T₀, hT₀⟩ := exists_isTransfer hp (𝟙 (TopCat.toSSet.obj (TopCat.of U))) r
  have hT₁ : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1) r f
      fun n σ => T₀ n (f.app _ σ) := by
    have h1 := hT₀.comp f
    rwa [Category.comp_id] at h1
  have key : κ • integral (T₀ k) a' - r • b' ∈
      Classifying.coboundaries ℂ (TopCat.toSSet.obj (TopCat.of U)) k := by
    refine mem_coboundaries_of_forall fun w hw => ?_
    rw [linearCombination_sub_cochain, linearCombination_smul_cochain,
      linearCombination_smul_cochain, smul_eq_mul, smul_eq_mul]
    have hzY := h'.isIntegrationCycle.boundary_eq_zero
    have hY := h'.isIntegrationCycle.isCycleDualityOn hd
    rcases lt_or_ge (2 * d) k with hk | hk
    · have hb' : singularCoboundary ℂ U ℂ k b' = 0 := by
        rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 b.2, map_zero]
      have hτ : singularCoboundary ℂ U ℂ k (integral (T₀ k) a') = 0 := by
        rw [show singularCoboundary ℂ U ℂ k (integral (T₀ k) a') =
          SSet.coboundary (integral (T₀ k) a') from rfl, hT₀.coboundary_integral, ha', map_zero]
      rw [IsCycleDualityOn.linearCombination_eq_zero_of_lt (hY U hU) hw hk hτ,
        IsCycleDualityOn.linearCombination_eq_zero_of_lt (hY U hU) hw hk hb', mul_zero, mul_zero,
        sub_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, q + k = 2 * (m + 1) := ⟨2 * (m + 1) - k, by omega⟩
      have h1 := hT₀.mul_linearCombination_integral_eq (M := 2 * m + 1)
        (zX := h.fundamentalCycle.1) (zY := h'.fundamentalCycle.1)
        (L := (h.fundamentalCycle.2 : ℂ)) (L' := (h'.fundamentalCycle.2 : ℂ)) (κ := κ) h
        h.isIntegrationCycle.boundary_eq_zero hzY
        (h.isIntegrationCycle.isCycleDualityOn (Nat.succ_ne_zero _)) hY
        (mem_singularCocycles_iff.1 e.2)
        (fun φ hφ => mul_linearCombination_cup_eq_of_isPushforward_one h h' he hφ) hU hfibre hp
        hq (mem_singularCocycles_iff.1 a.2) (mem_singularCocycles_iff.1 b.2)
        (fun φ hφ => mul_linearCombination_cup_eq_of_isPushforward h h' hq hab hφ) hw
      have hL : (h.fundamentalCycle.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 h.isIntegrationCycle.ne_zero
      refine mul_left_cancel₀ hL ?_
      rw [mul_zero]
      linear_combination h1
  have h2 := Submodule.add_mem _
    (Submodule.smul_mem _ κ (hT.integral_sub_mem_coboundaries hT₁ hp ha'))
    (Classifying.cochainMap_mem_coboundaries f key)
  convert h2 using 1
  funext σ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, integral_apply]
  change _ = κ * _ + (κ * _ - r * _)
  simp only [integral_apply, SSet.pullCochain_apply]
  ring

end StableMappingClass.FibreTransfer
