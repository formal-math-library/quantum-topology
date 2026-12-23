import Canon.Lemmas.StableMappingClass.Recon.Comparison.Evaluation
import Canon.Lemmas.StableMappingClass.Recon.Comparison.LocallyConstant

/-!
# Integration along the fibres in the top degree

Let `p` map a compact orbifold to a compact space, let both carry cycles with duality on every
open subset, and let a class `e` of degree two have fibre degree `κ`.  On classes of top degree
with support over an open set of the base, where the fibres are path connected, integration along
a transfer of value `r` followed by the cycle of the base is `r / κ` times the cycle of the source.

## Main results

* `IsTransfer.mul_linearCombination_integral`: the comparison of the two functionals.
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

omit [T2Space X] [CompactSpace X] in
/-- The coboundary commutes with the extension of the coefficients. -/
theorem singularCoboundary_cast {k : ℕ} (φ : singularCochain X ℚ k) :
    singularCoboundary ℂ X ℂ k (fun σ => (φ σ : ℂ)) =
      fun σ => ((singularCoboundary ℚ X ℚ k φ σ : ℚ) : ℂ) := by
  funext σ
  simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast]

omit [CompactSpace Y] in
/-- An open set carries a cocycle with compact support near a point that is `1` on the cycle. -/
theorem exists_pointCocycle_of_duality (hzY : singularChainBoundary Y (M + 1) zY = 0) {V : Set Y}
    (hV : IsOpen V) (hdual : IsCycleDualityOn zY V) {y : Y} (hy : y ∈ V) :
    ∃ (K : Set Y) (φ : singularCochain Y ℂ (M + 1)), IsCompact K ∧ K ⊆ V ∧
      IsVanishingOn φ Kᶜ ∧ singularCoboundary ℂ Y ℂ (M + 1) φ = 0 ∧
      Finsupp.linearCombination ℤ φ zY = 1 := by
  obtain ⟨φ, hφ, hdualφ⟩ := IsCycleDualityOn.exists_dual_subspace hzY hV hdual
    (w := Finsupp.single (SingularSimplex.vertexAt (⟨y, hy⟩ : V)) 1)
    (by simp [singularChainBoundary]) (zero_add (M + 1))
  obtain ⟨K, c, hK, hKV, hφK, hc, hcK⟩ :=
    exists_chain_of_mem_compactSupportCochains hzY hV hφ.1
  rw [singularChainsIn_eq_range_singularChainPush] at hc
  obtain ⟨c', rfl⟩ := hc
  have hδ : singularCoboundary ℂ Y ℂ (M + 1) (fun σ => (φ σ : ℂ)) = 0 := by
    rw [singularCoboundary_cast, (mem_compactSupportCocycles.1 hφ).2]
    simp
    rfl
  have hvan : IsVanishingOn (fun σ => (φ σ : ℂ)) Kᶜ := fun σ hσ => by simp [hφK σ hσ]
  refine ⟨K, fun σ => (φ σ : ℂ), hK, hKV, hvan, hδ, ?_⟩
  have h1 := hdualφ K hK hKV hφK c' hcK (fun _ => 1) (funext fun σ => by
    simp [singularCoboundary_zero_apply])
  rw [Finsupp.linearCombination_single, one_smul,
    linearCombination_cup_of_forall_eq (W := univ) (c₀ := 1) (fun _ _ => rfl) _
      ((mem_singularChainsIn_iff c').2 fun _ _ _ => mem_univ _), one_mul] at h1
  rw [hcK.linearCombination_eq (R := ℂ) hvan hδ, linearCombination_singularChainPush]
  exact h1.symm

omit [CompactSpace X] [T2Space Y] [CompactSpace Y] in
/-- Integration followed by the evaluation on a chain of `U` is, in the top degree and over an
open set inside which the boundary of the chain is absent, the product with a function. -/
theorem IsTransfer.exists_zeroCochain_integral
    {e' : (TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) _⦋2⦌ → ℂ}
    (hzX : singularChainBoundary X (M + 3) zX = 0) {U₁ K : Set Y}
    (hX : IsCycleDualityOn zX (p ⁻¹' U₁)) (hT : IsTransfer (restrictOver p U) e' r (𝟙 _) T)
    (hU₁ : IsOpen U₁) (hU₁K : U₁ ⊆ K)
    {c : singularChain U (M + 1)}
    (hc : singularChainBoundary Y (M + 1) (singularChainPush (M + 1)
      ((ContinuousMap.id Y).restrict U) c) ∈ singularChainsIn Y Kᶜ M) :
    ∃ Ψ : singularCochain X ℂ 0, IsVanishingOn (singularCoboundary ℂ X ℂ 0 Ψ) (p ⁻¹' U₁) ∧
      ∀ {u : singularCochain X ℂ (M + 3)} {C : Set X} {b : singularChain X (M + 3)},
        singularCoboundary ℂ X ℂ (M + 3) u = 0 → IsCompact C → C ⊆ p ⁻¹' U₁ →
        IsVanishingOn u Cᶜ → b ∈ singularChainsIn X (p ⁻¹' U₁) (M + 3) → HomologousRel Cᶜ zX b →
          Finsupp.linearCombination ℤ (integral (T (M + 1))
            (singularCochainMap ℂ ℂ (M + 3) ((ContinuousMap.id X).restrict (p ⁻¹' U)) u)) c =
            Finsupp.linearCombination ℤ (cup 0 (M + 3) (M + 3) Ψ u) b := by
  obtain ⟨y, hy⟩ := exists_chain_integral (p := p) (U := U) (T := T) (n := M + 1) c
  obtain ⟨Ψ, hΨ, heval⟩ := hX.exists_cyclePairing_eq.exists_cocycle_eq hzX
    (hU₁.preimage p.continuous) (y := y)
    (by
      intro η hη
      obtain ⟨θ, ⟨K₀, -, hK₀W, hθK⟩, hθη⟩ := mem_compactSupportCoboundaries_succ.1 hη
      subst hθη
      rw [← singularCoboundary_cast, hy]
      refine hT.linearCombination_integral_coboundary hc fun σ hσ => ?_
      rw [hθK σ fun t ht => hσ t (hU₁K (hK₀W ht)), Rat.cast_zero])
  exact ⟨Ψ, hΨ, fun hu hC hCW huC hb hbz => (hy _).symm.trans (heval _ _ _ hu hC hCW huC hb hbz)⟩

omit [CompactSpace Y] in
/-- **The comparison in the top degree.** -/
theorem IsTransfer.mul_linearCombination_integral (h : IsOrbifoldAtlas weight chart)
    (hzX : singularChainBoundary X (M + 3) zX = 0) (hzY : singularChainBoundary Y (M + 1) zY = 0)
    (hX : ∀ W : Set X, IsOpen W → IsCycleDualityOn zX W)
    (hY : ∀ W : Set Y, IsOpen W → IsCycleDualityOn zY W)
    (he : singularCoboundary ℂ X ℂ 2 e = 0)
    (hκ : ∀ φ : singularCochain Y ℂ (M + 1), singularCoboundary ℂ Y ℂ (M + 1) φ = 0 →
      L' * Finsupp.linearCombination ℤ
          (cup (M + 1) 2 (M + 3) (singularCochainMap ℂ ℂ (M + 1) p φ) e) zX =
        L * κ * Finsupp.linearCombination ℤ φ zY)
    (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y}))
    (hp : IsSurfaceFibration (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e))
    (hT : IsTransfer (restrictOver p U)
      (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e) r (𝟙 _) T)
    {U₁ K : Set Y} (hU₁ : IsOpen U₁) (hU₁K : U₁ ⊆ K) (hKU : K ⊆ U)
    {c : singularChain U (M + 1)}
    (hc : HomologousRel Kᶜ zY (singularChainPush (M + 1) ((ContinuousMap.id Y).restrict U) c))
    {u : singularCochain X ℂ (M + 3)} (hu : singularCoboundary ℂ X ℂ (M + 3) u = 0) {K' : Set X}
    (hK' : IsCompact K') (hK'U : K' ⊆ p ⁻¹' U₁) (huK : IsVanishingOn u K'ᶜ) :
    L * κ * Finsupp.linearCombination ℤ (integral (T (M + 1))
        (singularCochainMap ℂ ℂ (M + 3) ((ContinuousMap.id X).restrict (p ⁻¹' U)) u)) c =
      L' * r * Finsupp.linearCombination ℤ u zX := by
  have hbd : singularChainBoundary Y (M + 1)
      (singularChainPush (M + 1) ((ContinuousMap.id Y).restrict U) c) ∈
      singularChainsIn Y Kᶜ M := by
    have h1 := boundary_mem hzY hc
    exact h1
  have hW : IsOpen (p ⁻¹' U₁) := hU₁.preimage p.continuous
  obtain ⟨Ψ, hΨ, heval⟩ := hT.exists_zeroCochain_integral hzX (hX _ hW) hU₁ hU₁K hbd
  -- the value of the function is found at every point of the base
  have hval : ∀ x ∈ p ⁻¹' U₁, L * κ * Ψ (SingularSimplex.vertexAt x) = L' * r := by
    intro x hx
    have hΨ' : IsVanishingOn (singularCoboundary ℤ X ℂ 0 Ψ) (p ⁻¹' U₁) := fun σ hσ => hΨ σ hσ
    obtain ⟨V, hVo, hxV, hVU, c₀, hc₀⟩ := h.exists_nhds_forall_eq p hU₁
      (fun z hz => hfibre z (hKU (hU₁K hz))) hΨ' hx
    obtain ⟨C, φ, hC, hCV, hφC, hφ, hφz⟩ := exists_pointCocycle_of_duality hzY hVo (hY V hVo) hxV
    let v := cup (M + 1) 2 (M + 3) (singularCochainMap ℂ ℂ (M + 1) p φ) e
    have hpφ : singularCoboundary ℂ X ℂ (M + 1) (singularCochainMap ℂ ℂ (M + 1) p φ) = 0 := by
      rw [← singularCochainMap_singularCoboundary, hφ, map_zero]
    have hv : singularCoboundary ℂ X ℂ (M + 3) v = 0 := by
      have h1 := coboundary_cup_of_cocycle (X := TopCat.toSSet.obj (TopCat.of X))
        (φ := singularCochainMap ℂ ℂ (M + 1) p φ) hpφ 2 e
      rw [show SSet.coboundary e = 0 from he, cup, cup, map_zero, smul_zero] at h1
      exact h1
    have hvC : IsVanishingOn v (p ⁻¹' C)ᶜ :=
      (hφC.singularCochainMap ℂ p).cochainCupAux_left _ _ _ _
    have hCK : (Kᶜ : Set Y) ⊆ Cᶜ := compl_subset_compl.2 (hCV.trans (hVU.trans hU₁K))
    have h1 := hT.linearCombination_integral_cup hp (q := M + 1) (j := 0) rfl (S := Cᶜ) (c := c)
      (singularChainsIn_mono hCK _ hbd) hφ hφC he
    rw [mul_zero, pow_zero, one_smul, linearCombination_cup_of_forall_eq (W := univ) (c₀ := r)
      (fun z _ => hT.value _) _ ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _)] at h1
    have hφc : Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (M + 1)
        ((ContinuousMap.id Y).restrict U) φ) c = 1 := by
      refine Eq.trans ?_ hφz
      rw [(hc.mono hCK).linearCombination_eq (R := ℂ) hφC hφ, linearCombination_singularChainPush]
      rfl
    rw [hφc, mul_one] at h1
    have hCc : IsCompact (p ⁻¹' C) := (hC.isClosed.preimage p.continuous).isCompact
    obtain ⟨b, hb, hbz⟩ := exists_mem_homologousRel (z := zX) hCc.isClosed
      (hVo.preimage p.continuous) (preimage_mono hCV) (by rw [hzX]; exact Submodule.zero_mem _)
    have h2 := heval hv hCc (preimage_mono (hCV.trans hVU)) hvC
      (singularChainsIn_mono (preimage_mono hVU) _ hb) hbz
    rw [linearCombination_cup_of_forall_eq hc₀ v hb, ← hbz.linearCombination_eq (R := ℂ) hvC hv]
      at h2
    have h3 := hκ φ hφ
    rw [hφz, mul_one] at h3
    rw [hc₀ x hxV]
    linear_combination -L' * (h1.trans h2) - c₀ * h3
  -- the value on the given class
  obtain ⟨b, hb, hbz⟩ := exists_mem_homologousRel (z := zX) hK'.isClosed hW hK'U
    (by rw [hzX]; exact Submodule.zero_mem _)
  rw [heval hu hK' hK'U huK hb hbz, hbz.linearCombination_eq (R := ℂ) huK hu,
    ← linearCombination_cup_of_forall_eq (Ψ := (L * κ) • Ψ) (fun x hx => hval x hx) u hb,
    ← smul_eq_mul, ← linearCombination_smul_cochain]
  congr 2
  exact (LinearMap.map_smul₂ _ _ _ _).symm

end StableMappingClass.FibreTransfer
