import Canon.Lemmas.StableMappingClass.Recon.Comparison.TopDegree

/-!
# Integration along the fibres against cycles of the base

Let `p` map a compact orbifold to a compact space, let both carry cycles with duality on every
open subset, let `e` have fibre degree `κ` and let `b` be dual to the push-forward of `a`.  Over
an open set `U` of the base with path connected fibres, `κ` times the integral of `a` along a
transfer of value `r` and `r` times `b` take the same value on every cycle of `U`.

## Main results

* `IsTransfer.mul_linearCombination_integral_eq`: the equality on cycles.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology Set StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.FibreTransfer

variable {d M : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {weight : X → ℕ}
  {chart : X → OrbifoldChart d X} {zX : singularChain X (M + 3)} {zY : singularChain Y (M + 1)}
  {p : C(X, Y)} {U : Set Y} {e : singularCochain X ℂ 2} {r κ L L' : ℂ}
  {T : ∀ n, (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ →
    Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[n] : SSet.{0}) (n + 2)}

/-- **The integral and the push-forward agree on the cycles of `U`.** -/
theorem IsTransfer.mul_linearCombination_integral_eq (h : IsOrbifoldAtlas weight chart)
    (hzX : singularChainBoundary X (M + 3) zX = 0) (hzY : singularChainBoundary Y (M + 1) zY = 0)
    (hX : ∀ W : Set X, IsOpen W → IsCycleDualityOn zX W)
    (hY : ∀ W : Set Y, IsOpen W → IsCycleDualityOn zY W)
    (he : singularCoboundary ℂ X ℂ 2 e = 0)
    (hκ : ∀ φ : singularCochain Y ℂ (M + 1), singularCoboundary ℂ Y ℂ (M + 1) φ = 0 →
      L' * Finsupp.linearCombination ℤ
          (cup (M + 1) 2 (M + 3) (singularCochainMap ℂ ℂ (M + 1) p φ) e) zX =
        L * κ * Finsupp.linearCombination ℤ φ zY)
    (hU : IsOpen U) (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e))
    (hT : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e) r (𝟙 _) T)
    {q k : ℕ} (hqk : q + k = M + 1) {a : singularCochain X ℂ (k + 2)}
    (ha : singularCoboundary ℂ X ℂ (k + 2) a = 0) {b : singularCochain Y ℂ k}
    (hb : singularCoboundary ℂ Y ℂ k b = 0)
    (hab : ∀ φ : singularCochain Y ℂ q, singularCoboundary ℂ Y ℂ q φ = 0 →
      L' * ((-1 : ℤ) ^ (q * k) • Finsupp.linearCombination ℤ
          (cup q (k + 2) (M + 3) (singularCochainMap ℂ ℂ q p φ) a) zX) =
        L * Finsupp.linearCombination ℤ (cup k q (M + 1) b φ) zY)
    {w : singularChain U k} (hw : singularChainBoundary U k w = 0) :
    L * κ * Finsupp.linearCombination ℤ (integral (T k)
        (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a)) w =
      L * r * Finsupp.linearCombination ℤ
        (singularCochainMap ℂ ℂ k ((ContinuousMap.id Y).restrict U) b) w := by
  let ι : C(U, Y) := (ContinuousMap.id Y).restrict U
  obtain ⟨φ₀, hφ₀, hdual⟩ := IsCycleDualityOn.exists_dual_subspace hzY hU (hY U hU) hw
    (show k + q = M + 1 by omega)
  obtain ⟨K₀, hK₀, hK₀U, hφK₀⟩ := hφ₀.1
  obtain ⟨K, hK, hK₀K, hKU⟩ := exists_compact_between hK₀ hU hK₀U
  obtain ⟨b₀, hb₀, hb₀K⟩ := exists_mem_homologousRel (z := zY) hK.isClosed hU hKU
    (by rw [hzY]; exact Submodule.zero_mem _)
  rw [singularChainsIn_eq_range_singularChainPush] at hb₀
  obtain ⟨c, rfl⟩ := hb₀
  have hsub : (Kᶜ : Set Y) ⊆ K₀ᶜ := compl_subset_compl.2 (hK₀K.trans interior_subset)
  have hbd : singularChainBoundary Y (M + 1) (singularChainPush (M + 1) ι c) ∈
      singularChainsIn Y Kᶜ M := by
    have h1 := boundary_mem hzY hb₀K
    exact h1
  let φ : singularCochain Y ℂ q := fun σ => (φ₀ σ : ℂ)
  have hφK : IsVanishingOn φ K₀ᶜ := fun σ hσ => by simp [φ, hφK₀ σ hσ]
  have hφ : singularCoboundary ℂ Y ℂ q φ = 0 := by
    rw [singularCoboundary_cast, (mem_compactSupportCocycles.1 hφ₀).2]
    simp
    rfl
  let τ := integral (T k)
    (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a)
  have hτ : singularCoboundary ℂ U ℂ k τ = 0 := by
    rw [show singularCoboundary ℂ U ℂ k τ = SSet.coboundary τ from rfl, hT.coboundary_integral,
      show SSet.coboundary (singularCochainMap ℂ ℂ (k + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U))
        a) = 0 from (by
          rw [← map_zero (singularCochainMap ℂ ℂ (k + 2 + 1)
            ((ContinuousMap.id X).restrict (p ⁻¹' U))), ← ha, singularCochainMap_singularCoboundary]
          rfl), map_zero]
  have hbι : singularCoboundary ℂ U ℂ k (singularCochainMap ℂ ℂ k ι b) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hb, map_zero]
  -- the value of the integral
  have h₁ := hdual K₀ hK₀ hK₀U hφK₀ c (hb₀K.mono hsub) τ hτ
  have h₂ := hT.linearCombination_integral_cup hp hqk (c := c)
    (singularChainsIn_mono hsub _ hbd) hφ hφK ha
  -- the top degree
  let u := cup q (k + 2) (M + 3) (singularCochainMap ℂ ℂ q p φ) a
  have hu : singularCoboundary ℂ X ℂ (M + 3) u = 0 := by
    have hpφ : singularCoboundary ℂ X ℂ q (singularCochainMap ℂ ℂ q p φ) = 0 := by
      rw [← singularCochainMap_singularCoboundary, hφ, map_zero]
    have h1 := coboundary_cup_of_cocycle (X := TopCat.toSSet.obj (TopCat.of X))
      (φ := singularCochainMap ℂ ℂ q p φ) hpφ (k + 2) a
    rw [show SSet.coboundary a = 0 from ha, cup, cup, map_zero, smul_zero,
      show q + (k + 2) = M + 3 by omega] at h1
    exact h1
  have h₃ := hT.mul_linearCombination_integral h hzX hzY hX hY he hκ hfibre hp
    (isOpen_interior (s := K)) interior_subset hKU hb₀K hu
    ((hK₀.isClosed.preimage p.continuous).isCompact) (preimage_mono hK₀K)
    ((hφK.singularCochainMap ℂ p).cochainCupAux_left _ _ _ _)
  -- the value of the push-forward
  have h₄ := hdual K₀ hK₀ hK₀U hφK₀ c (hb₀K.mono hsub) _ hbι
  have hbφ : singularCoboundary ℂ Y ℂ (M + 1) (cup k q (M + 1) b φ) = 0 := by
    have h1 := coboundary_cup_of_cocycle (X := TopCat.toSSet.obj (TopCat.of Y)) (φ := b) hb q φ
    rw [show SSet.coboundary φ = 0 from hφ, cup, cup, map_zero, smul_zero,
      show k + q = M + 1 by omega] at h1
    exact h1
  have h₅ : Finsupp.linearCombination ℤ (cup k q (M + 1) b φ) zY = Finsupp.linearCombination ℤ
      (cup k q (M + 1) (singularCochainMap ℂ ℂ k ι b) (singularCochainMap ℂ ℂ q ι φ)) c := by
    rw [(hb₀K.mono hsub).linearCombination_eq (R := ℂ) (hφK.cochainCupAux_right _ _ _ _) hbφ,
      linearCombination_singularChainPush]
    exact congrArg (Finsupp.linearCombination ℤ · c)
      (pullCochain_cup (TopCat.toSSet.map (TopCat.ofHom ι)) _ _ _ _ _)
  have h₆ := hab φ hφ
  change L * κ * Finsupp.linearCombination ℤ τ w = _
  rw [h₁.trans h₂, h₄, ← h₅]
  rw [zsmul_eq_mul] at h₆ ⊢
  linear_combination ((((-1 : ℤ) ^ (q * k) : ℤ) : ℂ)) * h₃ + r * h₆

end StableMappingClass.FibreTransfer
