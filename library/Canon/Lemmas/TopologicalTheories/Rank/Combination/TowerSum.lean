/-
Towers of one chain and towers put side by side.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Depth
import Canon.Lemmas.TopologicalTheories.Rank.GeneratesOfHomology
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass
import Canon.Lemmas.Knot.Solvable.Basic
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianPieces

/-!
# Putting towers side by side

A chain is a tower of one piece.  If two pieces of a solution have disjoint interiors, carry its
first homology and split its second, two towers in them make one tower of the solution, with the
signs multiplied by those of the pieces.

## Main results

* `FarTopology.Rank.isTower_single`, `FarTopology.Rank.isTower_sum`.
-/

open Supplements CategoryTheory AlgebraicTopology Function Set Topology TopManifold
open TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

/-- A loop that generates still does after a map that is surjective on first homology. -/
theorem Generates.comp_surjective {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    [PathConnectedSpace W] {μ : C(Circle, P)} (hμ : Generates μ) (e : C(P, W))
    (he : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e))) : Generates (e.comp μ) := by
  obtain ⟨hP, hμ⟩ := hμ
  refine ⟨inferInstance, fun A _ χ hχ => MonoidHom.ext fun g => ?_⟩
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨v, hv⟩ := he (Hurewicz.loopClass ψ (e (μ 1)) (Additive.ofMul g))
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ (μ 1) v
  have hv' : Hurewicz.loopClass ψ (e (μ 1))
      (Additive.ofMul (FundamentalGroup.map e (μ 1) p.toMul)) =
      Hurewicz.loopClass ψ (e (μ 1)) (Additive.ofMul g) :=
    (Hurewicz.loopClass_map ψ e (μ 1) p).symm.trans hv
  have h1 := congrArg (Abelianization.lift χ) ((Hurewicz.loopClass_eq_iff ψ _ _ _).1 hv')
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h1
  refine h1.symm.trans ?_
  exact DFunLike.congr_fun (hμ A (χ.comp (FundamentalGroup.map e (μ 1)))
    ((congrArg χ (InfectionModule.map_loopClass e μ)).trans hχ)) p.toMul

/-- A chain has the relative fundamental cycle and the second Betti number of its top. -/
theorem IsChain.top {m n : ℕ} {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} {z : singularChain W 4} (h : IsChain m n i z) :
    TopManifold.IsSolution (2 * n) i ∧ IsRelativeFundamentalCycle z ∧
      Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 := by
  cases n with
  | zero => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | succ n => exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A tower on a homeomorphic boundary. -/
theorem IsTower.comp_homeomorph {n N : ℕ} {w : Fin N → ℕ} {s : Fin N → ℤ} {M M₀ W : Type}
    [TopologicalSpace M] [TopologicalSpace M₀] [TopologicalSpace W] {i : C(M, W)}
    {z : singularChain W 4} (h : IsTower n w s i z) (H : M₀ ≃ₜ M) :
    IsTower n w s (i.comp (H : C(M₀, M))) z :=
  ⟨h.1.comp_homeomorph H, h.2⟩

/-- **A chain is a tower of one piece**, with the cycle multiplied by the sign. -/
theorem isTower_single {n m : ℕ} {M M₀ W : Type} [TopologicalSpace M] [TopologicalSpace M₀]
    [TopologicalSpace W] [PathConnectedSpace M] {i : C(M, W)} {z : singularChain W 4}
    (h : IsChain m n i z) (μ : C(Circle, M))
    (hμ : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom μ)))
    (H : M₀ ≃ₜ M) {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 1 → ℕ} {t : Fin 1 → ℤ}
    (hw : w 0 = m) (ht : t 0 = s) : IsTower n w t (i.comp (H : C(M₀, M))) (s • z) := by
  obtain ⟨hi, hz, hrank⟩ := h.top
  obtain ⟨hspin, hconn, -, -, hiH⟩ := hi.isH1Bordism
  have := hspin.1.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hconn
  have hgen := generates_of_surjective μ hμ
  have hid : IsPiece (ContinuousMap.id W) := ⟨IsClosedEmbedding.id, fun x hx => hx,
    (isClosed_boundary_of_forall_exists_chart
      hspin.1.exists_halfSpace_chart).isOpen_compl.isOpenEmbedding_subtypeVal⟩
  refine ⟨hi.comp_homeomorph H, isRelativeFundamentalCycle_zsmul hz (Int.isUnit_iff.2 hs),
    by rw [hrank],
    fun _ => M, fun _ => W, fun _ => inferInstance, fun _ => inferInstance, fun _ => i,
    fun _ => z, fun _ => ContinuousMap.id W, fun _ => μ, fun x => ?_, fun x y hxy =>
      absurd (Subsingleton.elim x y) hxy⟩
  obtain rfl : x = 0 := Subsingleton.elim _ _
  refine ⟨hw ▸ h, hid, hgen, ⟨0, 0, Submodule.zero_mem _, ?_⟩, ?_⟩
  · rw [ht, map_zero, add_zero, add_zero]
    refine congrArg (s • ·) ?_
    conv_lhs => rw [← Finsupp.mapDomain_id (v := z)]
    rfl
  · rw [ContinuousMap.id_comp]
    exact hgen.comp_surjective i hiH.2

/-- **Two towers side by side.** -/
theorem isTower_sum {n N₁ N₂ : ℕ} {M M₁ M₂ W W₁ W₂ : Type} [TopologicalSpace M]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace W] [TopologicalSpace W₁]
    [TopologicalSpace W₂] {i : C(M, W)} {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)}
    {z : singularChain W 4} {z₁ : singularChain W₁ 4} {z₂ : singularChain W₂ 4}
    {w₁ : Fin N₁ → ℕ} {s₁ : Fin N₁ → ℤ} {w₂ : Fin N₂ → ℕ} {s₂ : Fin N₂ → ℤ}
    (h₁ : IsTower n w₁ s₁ i₁ z₁) (h₂ : IsTower n w₂ s₂ i₂ z₂)
    (hi : TopManifold.IsSolution (2 * n) i) (hz : IsRelativeFundamentalCycle z)
    {e₁ : C(W₁, W)} {e₂ : C(W₂, W)} (he₁ : IsPiece e₁) (he₂ : IsPiece e₂) {t₁ t₂ : ℤ}
    (hag₁ : Agrees e₁ t₁ z₁ z) (hag₂ : Agrees e₂ t₂ z₂ z)
    (hsurj₁ : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)))
    (hsurj₂ : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)))
    (hbij : Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))).hom p.1 +
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2)
    (hd₁ : Disjoint (range e₁) (e₂ '' (boundary 4 W₂)ᶜ))
    (hd₂ : Disjoint (range e₂) (e₁ '' (boundary 4 W₁)ᶜ))
    {N : ℕ} (ρ : Fin N ≃ Fin N₁ ⊕ Fin N₂) {w : Fin N → ℕ} {s : Fin N → ℤ}
    (hw : ∀ x, w x = Sum.elim w₁ w₂ (ρ x))
    (hs : ∀ x, s x = Sum.elim (fun a => t₁ * s₁ a) (fun b => t₂ * s₂ b) (ρ x)) :
    IsTower n w s i z := by
  obtain ⟨hsol₁, -, hrank₁, M₁', P₁, tM₁, tP₁, i₁', z₁', f₁, μ₁, hf₁, hdis₁⟩ := h₁
  obtain ⟨hsol₂, -, hrank₂, M₂', P₂, tM₂, tP₂, i₂', z₂', f₂, μ₂, hf₂, hdis₂⟩ := h₂
  obtain ⟨hspin, hconn, -⟩ := hi.isH1Bordism
  have := hspin.1.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hconn
  have hN : N = N₁ + N₂ := by simpa using Fintype.card_congr ρ
  have hrank : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N := by
    rw [Module.finrank, Module.rank_eq_add_of_bijective _ _ hbij, Cardinal.toNat_add
      (hasDualClasses_of_isSolution hsol₁).rank_lt_aleph0
      (hasDualClasses_of_isSolution hsol₂).rank_lt_aleph0, hN]
    exact (congrArg₂ (· + ·) hrank₁ hrank₂).trans (mul_add ..).symm
  let R : Fin N₁ ⊕ Fin N₂ → Set W :=
    Sum.elim (fun a => e₁ '' range (f₁ a)) fun b => e₂ '' range (f₂ b)
  let G : Fin N₁ ⊕ Fin N₂ → Set W := Sum.elim (fun a => e₁ '' (f₁ a '' (boundary 4 (P₁ a))ᶜ))
    fun b => e₂ '' (f₂ b '' (boundary 4 (P₂ b))ᶜ)
  have hdata : ∀ x : Fin N, ∃ (M' P : Type) (_ : TopologicalSpace M') (_ : TopologicalSpace P)
      (i' : C(M', P)) (z' : singularChain P 4) (e : C(P, W)) (μ : C(Circle, M')),
      (IsChain (w x) n i' z' ∧ IsPiece e ∧ Generates μ ∧ Agrees e (s x) z' z ∧
        Generates ((e.comp i').comp μ)) ∧
      range e = R (ρ x) ∧ e '' (boundary 4 P)ᶜ = G (ρ x) := by
    intro x
    rw [hw, hs]
    rcases ρ x with a | b
    · obtain ⟨hc, hp, hμ, hag, hgen⟩ := hf₁ a
      exact ⟨M₁' a, P₁ a, tM₁ a, tP₁ a, i₁' a, z₁' a, e₁.comp (f₁ a), μ₁ a,
        ⟨hc, he₁.comp hp, hμ, hag₁.comp he₁ hp hag, hgen.comp_surjective e₁ hsurj₁⟩,
        range_comp e₁ (f₁ a), image_comp e₁ (f₁ a) _⟩
    · obtain ⟨hc, hp, hμ, hag, hgen⟩ := hf₂ b
      exact ⟨M₂' b, P₂ b, tM₂ b, tP₂ b, i₂' b, z₂' b, e₂.comp (f₂ b), μ₂ b,
        ⟨hc, he₂.comp hp, hμ, hag₂.comp he₂ hp hag, hgen.comp_surjective e₂ hsurj₂⟩,
        range_comp e₂ (f₂ b), image_comp e₂ (f₂ b) _⟩
  choose M' P tM tP i' z' e μ hd hR hG using hdata
  refine ⟨hi, hz, hrank, M', P, tM, tP, i', z', e, μ, hd, fun x y hxy => ?_⟩
  rw [hR, hG]
  rcases hx : ρ x with a | a <;> rcases hy : ρ y with b | b
  · exact disjoint_image_of_injective he₁.1.injective
      (hdis₁ a b fun h => hxy (ρ.injective (by rw [hx, hy, h])))
  · exact hd₁.mono (image_subset_range _ _) (image_mono (hf₂ b).2.1.2.1.image_subset)
  · exact hd₂.mono (image_subset_range _ _) (image_mono (hf₁ b).2.1.2.1.image_subset)
  · exact disjoint_image_of_injective he₂.1.injective
      (hdis₂ a b fun h => hxy (ρ.injective (by rw [hx, hy, h])))

end FarTopology.Rank

end
