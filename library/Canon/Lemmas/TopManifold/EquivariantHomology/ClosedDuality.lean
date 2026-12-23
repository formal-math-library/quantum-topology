/-
Twisted Poincaré duality on closed four-manifolds, as surjectivity of the cap product.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.CupExtend
import Canon.Lemmas.TopologicalTheories.Rank.Duality.SmallCycle
import Canon.Lemmas.TopologicalTheories.Rho.CubeLocality
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Controlled
import Canon.Lemmas.TopManifold.EquivariantHomology.ModuleCochains
import Canon.Lemmas.TopManifold.EquivariantHomology.NerveSurjectivity

/-!
# Twisted Poincaré duality on closed four-manifolds

On a closed four-manifold with a locally generating cycle `Z` every cycle of degree two of a
covering is homologous to the cap product of `Z` with a twisted cocycle.  On a fine nerve the
cocycle is given by the twist of the controlled duality matrix.

## Main results

* `TopManifold.EquivariantHomology.exists_cocycle_capProduct_sub_eq`: the surjectivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Matrix
open TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rank FarTopology.Rho.Duality
open FarTopology.Rho (localCocycle_swap)

noncomputable section

namespace TopManifold.EquivariantHomology

section Cap

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {p q n : ℕ}

/-- The cap product of a cochain with a chain, in any degrees. -/
def capChain (a : singularCochain X Γ 1) (p q n : ℕ) (z : singularChain X n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) : CoverChain ℂ X Γ q :=
  Finsupp.linearCombination ℤ (fun σ =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op σ)
      (adjointElement (φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ)) *
        edgeFromZero a ((backFace q n).toOrderHom 0) σ)) z

/-- The values of a cap product are those of the twisted product. -/
theorem linearCombination_capChain (z : singularChain X n)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ (capChain a p q n z φ) =
      cupValue a p q n z φ ψ := by
  rw [capChain, cupValue_apply, Finsupp.linearCombination_apply ℤ, map_finsuppSum,
    Finsupp.linearCombination_apply ℤ]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_zsmul, Finsupp.linearCombination_single, smul_eq_mul, mul_assoc]
  rfl

/-- Chains on which all cochains have the same values are equal. -/
theorem coverChain_ext {x y : CoverChain ℂ X Γ n}
    (h : ∀ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n,
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ x =
        Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ y) : x = y := by
  classical
  have key : ∀ (x : CoverChain ℂ X Γ n) σ,
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (Pi.single σ 1) x = x σ := fun x σ => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    by_cases hσ : σ ∈ x.support
    · rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [Pi.single_eq_of_ne hτ])
        fun h => absurd hσ h]
      simp
    · rw [Finsupp.notMem_support_iff.1 hσ]
      exact Finset.sum_eq_zero fun τ hτ => by
        rw [Pi.single_eq_of_ne fun e : τ = σ => hσ (e ▸ hτ), smul_zero]
  ext1 σ
  rw [← key x σ, ← key y σ, h]

/-- The boundary of the cap product with a cocycle. -/
theorem coverBoundary_capChain (ha : IsGroupCocycle a) (w : singularChain X (p + q + 1))
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) p} (hφ : equivariantCoboundary a φ = 0) :
    capChain a p q (p + q) (singularChainBoundary X (p + q + 1) w) φ =
      (-1 : ℤ) ^ p • coverBoundary ℂ a q (capChain a p (q + 1) (p + q + 1) w φ) := by
  refine coverChain_ext fun ψ => ?_
  have h0 : cupValue a (p + 1) q (p + q + 1) w
      (0 : singularCochain X (MonoidAlgebra ℂ Γ) (p + 1)) ψ = 0 := by
    rw [← sub_self (0 : singularCochain X (MonoidAlgebra ℂ Γ) (p + 1)), cupValue_sub_left, sub_self]
  rw [linearCombination_capChain, cupValue_singularChainBoundary ha, hφ, h0, zero_add, map_zsmul,
    linearCombination_coverBoundary, linearCombination_capChain]

end Cap

variable {X : Type} [MetricSpace X] [CompactSpace X] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1}

/-- **Twisted Poincaré duality**, as surjectivity of the cap product in the middle degree of a
closed four-manifold. -/
theorem exists_cocycle_capProduct_sub_eq
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {Z : singularChain X 4} (hZ : IsLocallyGenerating Z) (ha : IsGroupCocycle a)
    {x : CoverChain ℂ X Γ 2} (hx : coverBoundary ℂ a 1 x = 0) :
    ∃ φ, equivariantCoboundary a φ = 0 ∧
      ∃ w, capProduct a Z φ - x = coverBoundary ℂ a 2 w := by
  classical
  rcases isEmpty_or_nonempty X with hX' | hX'
  · have : IsEmpty ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :=
      ⟨fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
    exact ⟨0, funext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)), 0,
      Finsupp.ext fun σ => isEmptyElim σ⟩
  have hM : IsTopologicalManifold 4 X := ⟨inferInstance, inferInstance, fun x => Or.inl (hX x)⟩
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hM ha'
  obtain ⟨δ, hδ, hdual⟩ := exists_dualityMatrix (d := 3) hX hZ (show 0 < ρ / 4 by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min δ (ρ / 32) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min hδ (by positivity)
  have hερ : ε ≤ ρ / 32 := hεdef ▸ min_le_right _ _
  obtain ⟨N⟩ := exists_nerve hM hε
  obtain ⟨χ, hχ, hχdeg, hχd, -, -, h₂⟩ := hdual ε N hε (hεdef ▸ min_le_left _ _)
  obtain ⟨H, E, hH, hE, hinv⟩ := h₂ cupSign_two_four.2
  have hρ8 : 8 * ε ≤ ρ := by linarith
  -- the values of the cycle on the extensions of the basis cochains
  set e : N.Tuple 2 → singularCochain X (MonoidAlgebra ℂ Γ) 2 := fun w =>
    N.extendCochain (groupAlgebraAct Γ) c a (Pi.single w 1)
  set x' : N.Tuple 2 → MonoidAlgebra ℂ Γ := fun w =>
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (e w) x
  have hswap : ∀ {v w : X} (b : ℂ), (b ≠ 0 → dist v w ≤ ρ) →
      adjointElement (MonoidAlgebra.single (c v w) b) =
        MonoidAlgebra.single (c w v) (starRingEnd ℂ b) := fun {v w} b h => by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [adjointElement_single, localCocycle_swap hc hρ.le (h hb)]
  have hY : ∀ v : N.Tuple 1, ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((opBlock (N.tupleBdry 1) w v : ℚ) : ℂ) * adjointElement (x' w) = 0 := fun v => by
    have h1 : Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
        (N.extendCochain (groupAlgebraAct Γ) c a
          (N.tupleCobdry (groupAlgebraAct Γ) c (Pi.single v 1))) x = 0 := by
      rw [← N.cobdry_extendCochain hε hρ8 hc hac ha', ← equivariantCoboundary_eq_cobdry ha,
        ← linearCombination_coverBoundary, hx, map_zero]
    rw [← moduleAct_self, linearCombination_extendCochain N a c] at h1
    have h2 := congrArg adjointAddHom h1
    rw [map_sum, map_zero] at h2
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h2
    rw [adjointAddHom_apply, smul_eq_mul, adjointElement_mul, moduleAct_self, tupleCobdry_apply,
      Finset.sum_eq_single v (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same, mul_one, hswap _ fun h => ?_, map_ratCast]
    exact (N.dist_le_of_mem_tupleBdry (mem_support_of_opBlock fun h0 => h (by simp [h0]))).trans
      (by linarith)
  obtain ⟨u, G, hu, huG⟩ := exists_tupleCocycle (N := N) (m := 4) (p := 1) (q := 2) hε.le hc rfl
    (show 0 ≤ ρ / 4 by positivity) (by linarith) (isLocal_transpose (isLocal_cupMatrix N Z)) hχ hH
    hχdeg hχd hinv (fun i j hj => not_not.1 fun h => hj (hE i j h).2) hY
  set φ := N.extendCochain (groupAlgebraAct Γ) c a u with hφdef
  have hφ : equivariantCoboundary a φ = 0 := by
    rw [equivariantCoboundary_eq_cobdry ha, hφdef, N.cobdry_extendCochain hε hρ8 hc hac ha', hu]
    exact map_zero (FarTopology.Rho.extendLinearMap N 3 c a)
  set K := capChain a 2 2 4 (smallCycle N Z) φ with hKdef
  have hK : coverBoundary ℂ a 1 K = 0 := by
    have h := coverBoundary_capChain (p := 2) (q := 1) ha (smallCycle N Z) hφ
    rw [show singularChainBoundary X (2 + 1 + 1) (smallCycle N Z) = 0 from
      singularChainBoundary_smallCycle N hZ.1, capChain, map_zero] at h
    rw [hKdef]
    simpa using h.symm
  obtain ⟨w₁, hw₁⟩ := exists_sub_eq_coverBoundary (N := N) hε hρ8 hc hac ha hK hx
    (fun y => adjointElement (G y)) fun w => by
      have h := congrArg adjointAddHom (huG w)
      rw [map_add, map_sum, map_sum, map_sum] at h
      rw [hKdef, linearCombination_capChain, hφdef, cupValue_extendCochain N hρ8 hc hac]
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_)
          (Finset.sum_congr rfl fun y _ => ?_)))
      · rw [Finset.sum_eq_single w (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
          Pi.single_eq_same, mul_one, adjointAddHom_apply, adjointElement_mul, hswap _ fun h => ?_,
          map_ratCast]
        · refine congrArg (fun b : ℚ => _ * MonoidAlgebra.single _ (b : ℂ)) ?_
          show _ = cupFam N Z 2 2 v w
          rw [cupFam, if_pos rfl, cupSign_two_four.1, one_smul]
        · rw [dist_comm]
          refine (isLocal_cupMatrix N Z ⟨⟨2, by omega⟩, v⟩ ⟨⟨2, by omega⟩, w⟩ fun h0 =>
            h ?_).trans (by linarith)
          rw [Matrix.transpose_apply, h0, Rat.cast_zero]
      · rw [adjointAddHom_apply, adjointElement_mul, adjointElement_adjointElement,
          hswap _ fun h => ?_, map_ratCast]
        exact (dist_comm _ _).trans_le ((FarTopology.Rho.dist_le_of_mem_roundTrip N 2
          (mem_support_of_opBlock fun h0 =>
            h ((congrArg (fun b : ℚ => (b : ℂ)) h0).trans Rat.cast_zero))).trans (by linarith))
      · rw [adjointAddHom_apply, adjointElement_mul, hswap _ fun h => ?_, map_ratCast]
        exact (dist_comm _ _).trans_le ((N.dist_le_of_mem_tupleBdry
          (mem_support_of_opBlock fun h0 => h (by rw [h0, Rat.cast_zero]))).trans (by linarith))
  obtain ⟨w, hw⟩ := exists_smallCycle_sub_eq_boundary N (n := 3) hZ.1
  have h := coverBoundary_capChain (p := 2) (q := 2) ha w hφ
  refine ⟨φ, hφ, w₁ - capChain a 2 3 5 w φ, ?_⟩
  rw [map_sub, ← hw₁, eq_sub_iff_add_eq]
  have h' : K - capProduct a Z φ = coverBoundary ℂ a 2 (capChain a 2 3 5 w φ) := by
    rw [show singularChainBoundary X (2 + 2 + 1) w = smallCycle N Z - Z from hw, capChain, map_sub,
      even_two.neg_one_pow, one_smul] at h
    exact h
  rw [← h']
  abel

end TopManifold.EquivariantHomology

end
