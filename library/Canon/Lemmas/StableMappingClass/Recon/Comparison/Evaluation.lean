import Canon.Lemmas.StableMappingClass.Recon.Comparison.Chains
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Cup

/-!
# The projection formula on a chain of an open set

Evaluated on a chain of `U` with boundary outside the support of a cocycle `φ`, the integral of a
class along the fibres times `φ` is, up to the sign of the exchange, the integral of `p^* φ` times
the class.

## Main results

* `linearCombination_cup_of_forall_eq`: a product with a constant.
* `IsTransfer.linearCombination_integral_cup`: the projection formula on a chain.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology Set

noncomputable section

namespace StableMappingClass.FibreTransfer

/-- The product with a cochain of degree zero that is constant on `W`, on a chain of `W`. -/
theorem linearCombination_cup_of_forall_eq {X : Type} [TopologicalSpace X] {W : Set X}
    {Ψ : singularCochain X ℂ 0} {c₀ : ℂ}
    (hΨ : ∀ x ∈ W, Ψ (SingularSimplex.vertexAt x) = c₀) {n : ℕ} (u : singularCochain X ℂ n)
    {c : singularChain X n} (hc : c ∈ singularChainsIn X W n) :
    Finsupp.linearCombination ℤ (cup 0 n n Ψ u) c = c₀ * Finsupp.linearCombination ℤ u c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [cup, cochainCupAux_apply, map_backFace_self _ n n rfl, LinearMap.mul_apply']
  obtain ⟨x, hx⟩ := SingularSimplex.exists_vertexAt
    ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 n).op σ)
  rw [← hx, hΨ x ?_, mul_smul_comm]
  · rfl
  have h1 : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 n).op σ)
      default ∈ W := by
    rw [SingularSimplex.toMap_map_op_apply]
    exact (mem_singularChainsIn_iff _).1 hc σ hσ _
  rwa [← hx, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h1

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)} {U : Set Y}

/-- A relative coboundary has the value zero on a chain of `U` with boundary in the set. -/
theorem linearCombination_eq_zero_of_mem_relCoboundaries {N : ℕ} {S : Set Y}
    {c : singularChain U N}
    (hc : singularChainBoundary Y N (singularChainPush N
      ((ContinuousMap.id Y).restrict U) c) ∈ singularChainsIn Y S (N - 1))
    {v : singularCochain U ℂ N}
    (hv : v ∈ relCoboundaries ℂ (simplicesIn (Subtype.val ⁻¹' S : Set U)) N) :
    Finsupp.linearCombination ℤ v c = 0 := by
  cases N with
  | zero =>
    rw [(Submodule.mem_bot ℂ).1 hv]
    exact linearCombination_zero_cochain c
  | succ m =>
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    exact linearCombination_coboundary_eq_zero hc fun σ hσ => hw σ hσ

variable {e : (TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) _⦋2⦌ → ℂ} {r : ℂ}
  {T : ∀ n, (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ →
    Chains ℂ ((TopCat.toSSet.obj (TopCat.of (p ⁻¹' U))) ⊗ Δ[n] : SSet.{0}) (n + 2)}

/-- **The projection formula on a chain of `U`.** -/
theorem IsTransfer.linearCombination_integral_cup
    (hT : IsTransfer (restrictOver p U) e r (𝟙 _) T) (hp : IsSurfaceFibration (restrictOver p U) e)
    {q j N : ℕ} (hN : q + j = N) {S : Set Y} {c : singularChain U N}
    (hc : singularChainBoundary Y N (singularChainPush N
      ((ContinuousMap.id Y).restrict U) c) ∈ singularChainsIn Y S (N - 1))
    {φ : singularCochain Y ℂ q} (hφ : singularCoboundary ℂ Y ℂ q φ = 0)
    (hφS : IsVanishingOn φ S) {a : singularCochain X ℂ (j + 2)}
    (ha : singularCoboundary ℂ X ℂ (j + 2) a = 0) :
    Finsupp.linearCombination ℤ (cup j q N
        (integral (T j)
          (singularCochainMap ℂ ℂ (j + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a))
        (singularCochainMap ℂ ℂ q ((ContinuousMap.id Y).restrict U) φ)) c =
      (-1 : ℤ) ^ (q * j) • Finsupp.linearCombination ℤ (integral (T N)
        (singularCochainMap ℂ ℂ (N + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U))
          (cup q (j + 2) (N + 2) (singularCochainMap ℂ ℂ q p φ) a))) c := by
  subst hN
  let γ := singularCochainMap ℂ ℂ q ((ContinuousMap.id Y).restrict U) φ
  let a' := singularCochainMap ℂ ℂ (j + 2) ((ContinuousMap.id X).restrict (p ⁻¹' U)) a
  let τ := integral (T j) a'
  let A := simplicesIn (Subtype.val ⁻¹' S : Set U)
  have hγ : singularCoboundary ℂ U ℂ q γ = 0 := by
    rw [← singularCochainMap_singularCoboundary, hφ, map_zero]
  have ha' : SSet.coboundary a' = 0 := by
    rw [show SSet.coboundary a' = singularCoboundary ℂ (p ⁻¹' U) ℂ (j + 2) a' from rfl,
      ← singularCochainMap_singularCoboundary, ha, map_zero]
  have hτ : singularCoboundary ℂ U ℂ j τ = 0 := by
    rw [show singularCoboundary ℂ U ℂ j τ = SSet.coboundary τ from rfl,
      hT.coboundary_integral, ha', map_zero]
  have hγA : IsVanishingOn γ (Subtype.val ⁻¹' S) :=
    hφS.singularCochainMap ℂ ((ContinuousMap.id Y).restrict U)
  -- the exchange of the factors
  have h₁ : Finsupp.linearCombination ℤ
      (cup q j (q + j) γ τ - (-1 : ℤ) ^ (q * j) • cup j q (q + j) τ γ) c = 0 := by
    have h := cochainCupAux_sub_mem_relativeCoboundaries_of_left (LinearMap.mul ℂ ℂ)
      (φ := γ) ⟨mem_relativeCochains_iff_isVanishingOn.2 hγA, hγ⟩ (mem_singularCocycles_iff.2 hτ)
    rw [show (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ from
      LinearMap.ext₂ fun x y => mul_comm y x] at h
    refine linearCombination_eq_zero_of_mem_relCoboundaries hc ?_
    revert h
    generalize cup q j (q + j) γ τ - (-1 : ℤ) ^ (q * j) • cup j q (q + j) τ γ = v
    intro h
    generalize q + j = N at v h ⊢
    cases N with
    | zero =>
      obtain rfl : v = 0 := by simpa [relativeCoboundaries] using h
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨w, hw, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 h
      exact ⟨w, fun s hs => mem_relativeCochains_iff_isVanishingOn.1 hw s hs, rfl⟩
  -- the projection formula
  have h₂ := linearCombination_eq_zero_of_mem_relCoboundaries hc
    (hT.integral_cup_rel hp (γ := γ) hγ (A := A) (fun s hs => hγA s hs) ha')
  rw [linearCombination_sub_cochain, linearCombination_smul_cochain, sub_eq_zero] at h₁
  rw [linearCombination_sub_cochain, sub_eq_zero] at h₂
  have h₃ : singularCochainMap ℂ ℂ (q + (j + 2)) ((ContinuousMap.id X).restrict (p ⁻¹' U))
      (cup q (j + 2) (q + (j + 2)) (singularCochainMap ℂ ℂ q p φ) a) =
      cup q (j + 2) (q + (j + 2)) (SSet.pullCochain (restrictOver p U) γ) a' :=
    pullCochain_cup (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict (p ⁻¹' U))))
      _ _ _ _ _
  erw [h₃]
  have h₄ : SSet.pullCochain (𝟙 _) γ = γ := rfl
  rw [h₄, h₁] at h₂
  refine Eq.trans ?_ (congrArg (((-1 : ℤ) ^ (q * j)) • ·) h₂).symm
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end StableMappingClass.FibreTransfer
