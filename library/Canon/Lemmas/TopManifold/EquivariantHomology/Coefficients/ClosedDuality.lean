/-
Twisted Poincaré duality on closed four-manifolds, with coefficients in a ring.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.Cap
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.NerveSurjectivity

/-!
# Twisted Poincaré duality on closed four-manifolds, with coefficients

Let `S` be a ring with involution over the group algebra.  On a closed four-manifold with a locally
generating cycle `Z` every cycle of degree two with coefficients in `S` is homologous to the cap
product of `Z` with a twisted cocycle with values in `S`.  On a fine nerve the cocycle is given by
the twist of the controlled duality matrix.

## Main results

* `TopManifold.EquivariantHomology.exists_cocycle_extendCap_sub_eq`: the surjectivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Matrix
open TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rank FarTopology.Rho.Duality
open FarTopology.Rho (localCocycle_swap)

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X : Type} [MetricSpace X] [CompactSpace X] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {S : Type} [Ring S] [StarRing S] {ι : MonoidAlgebra ℂ Γ →+* S}

/-- **Twisted Poincaré duality** with coefficients, as surjectivity of the cap product in the middle
degree of a closed four-manifold. -/
theorem exists_cocycle_extendCap_sub_eq (hι : ∀ r, ι (adjointElement r) = star (ι r))
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {Z : singularChain X 4} (hZ : IsLocallyGenerating Z) (ha : IsGroupCocycle a)
    {x : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ S} (hx : extendBoundary ι a 1 x = 0) :
    ∃ φ : singularCochain X S 2,
      (∀ c, Finsupp.linearCombination S φ (extendBoundary ι a 2 c) = 0) ∧
        ∃ w, extendCap ι a 2 2 4 Z φ - x = extendBoundary ι a 2 w := by
  classical
  rcases isEmpty_or_nonempty X with hX' | hX'
  · have : ∀ n, IsEmpty ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) := fun n =>
      ⟨fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
    exact ⟨0, fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero], 0,
      Subsingleton.elim _ _⟩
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
  -- the values of the cycle on the cochains of the tuples
  set x' : N.Tuple 2 → S := fun w =>
    Finsupp.linearCombination S (fun σ => ι (basisCochain N a c w σ)) x
  have hswap : ∀ {v w : X} (b : ℚ), (b ≠ 0 → dist v w ≤ ρ) →
      star (ι (MonoidAlgebra.single (c v w) (b : ℂ))) = ι (MonoidAlgebra.single (c w v) (b : ℂ)) :=
    fun {v w} b h => by
      rw [← hι]
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [adjointElement_single, localCocycle_swap hc hρ.le (h hb), map_ratCast]
  have hY : ∀ v : N.Tuple 1, ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((opBlock (N.tupleBdry 1) w v : ℚ) : ℂ)) * star (x' w) = 0 := fun v => by
    have h1 : Finsupp.linearCombination S (N.extendCochain (extendAct ι S) c a
          (N.tupleCobdry (extendAct ι S) c (Pi.single v 1))) x = 0 := by
      rw [← N.cobdry_extendCochain hε hρ8 hc hac ha', linearCombination_cobdry_extendAct ι ha, hx,
        map_zero]
    rw [linearCombination_extendCochain_extendAct] at h1
    have h2 := congrArg star h1
    rw [star_sum, star_zero] at h2
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h2
    rw [smul_eq_mul, star_mul, Nerve.tupleCobdry, pullback_extendAct, Finset.sum_eq_single v
      (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Pi.single_eq_same, smul_eq_mul,
      mul_one, hswap _ fun h => ?_]
    exact (N.dist_le_of_mem_tupleBdry (mem_support_of_opBlock h)).trans (by linarith)
  obtain ⟨u, G, hu, huG⟩ := exists_tupleCocycle_extend ι (N := N) (m := 4) (p := 1) (q := 2) hε.le
    hc rfl (show 0 ≤ ρ / 4 by positivity) (by linarith) (isLocal_transpose (isLocal_cupMatrix N Z))
    hχ hH hχdeg hχd hinv (fun i j hj => not_not.1 fun h => hj (hE i j h).2) hY
  set φ : singularCochain X S 2 := fun σ => ∑ t, ι (basisCochain N a c t σ) * u t with hφdef
  have hφ : ∀ c, Finsupp.linearCombination S φ (extendBoundary ι a 2 c) = 0 := fun w => by
    have h1 : φ = N.extendCochain (extendAct ι S) c a u := funext fun σ => by
      rw [extendCochain_extendAct_apply]
      rfl
    have h2 : N.tupleCobdry (extendAct ι S) c u = 0 := funext fun v => by
      rw [Nerve.tupleCobdry, pullback_extendAct]
      exact hu v
    rw [← linearCombination_cobdry_extendAct ι ha, h1, N.cobdry_extendCochain hε hρ8 hc hac ha', h2]
    have h3 : N.extendCochain (extendAct ι S) c a (0 : N.Tuple 3 → S) = 0 := funext fun σ => by
      simp [extendCochain_extendAct_apply]
    rw [h3]
    simp
  set K := extendCap ι a 2 2 4 (smallCycle N Z) φ with hKdef
  have hK : extendBoundary ι a 1 K = 0 := by
    have h := extendCap_singularChainBoundary (p := 2) (q := 1) hι ha hφ (smallCycle N Z)
    rw [show singularChainBoundary X (2 + 1 + 1) (smallCycle N Z) = 0 from
      singularChainBoundary_smallCycle N hZ.1, extendCap, map_zero] at h
    rw [hKdef]
    simpa using h.symm
  obtain ⟨w₁, hw₁⟩ := exists_sub_eq_extendBoundary ι (N := N) hε hρ8 hc hac ha hK hx
    (fun y => star (G y)) fun w => by
      have h := congrArg star (huG w)
      rw [star_add, star_sum, star_sum, star_sum] at h
      rw [hKdef, extendCap_sum hι, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_)
          (Finset.sum_congr rfl fun y _ => ?_)))
      · rw [map_smul, linearCombination_extendChain, linearCombination_capChain, basisCochain,
          basisCochain, cupValue_extendCochain N hρ8 hc hac,
          Finset.sum_eq_single v (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
          Finset.sum_eq_single w (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
          Pi.single_eq_same, Pi.single_eq_same, adjointElement_one, one_mul, mul_one, smul_eq_mul,
          star_mul, hswap _ fun h => ?_]
        · refine congrArg (fun b : ℚ => _ * ι (MonoidAlgebra.single _ (b : ℂ))) ?_
          show _ = cupFam N Z 2 2 v w
          rw [cupFam, if_pos rfl, cupSign_two_four.1, one_smul]
        · rw [dist_comm]
          refine (isLocal_cupMatrix N Z ⟨⟨2, by omega⟩, v⟩ ⟨⟨2, by omega⟩, w⟩ fun h0 =>
            h ?_).trans (by linarith)
          rw [Matrix.transpose_apply, h0]
      · rw [star_mul, star_star, hswap _ fun h => ?_]
        exact (dist_comm _ _).trans_le ((FarTopology.Rho.dist_le_of_mem_roundTrip N 2
          (mem_support_of_opBlock h)).trans (by linarith))
      · rw [star_mul, hswap _ fun h => ?_]
        exact (dist_comm _ _).trans_le ((N.dist_le_of_mem_tupleBdry
          (mem_support_of_opBlock h)).trans (by linarith))
  obtain ⟨w, hw⟩ := exists_smallCycle_sub_eq_boundary N (n := 3) hZ.1
  have h := extendCap_singularChainBoundary (p := 2) (q := 2) hι ha hφ w
  refine ⟨φ, hφ, w₁ - extendCap ι a 2 3 5 w φ, ?_⟩
  rw [map_sub, ← hw₁, eq_sub_iff_add_eq]
  have h' : K - extendCap ι a 2 2 4 Z φ = extendBoundary ι a 2 (extendCap ι a 2 3 5 w φ) := by
    rw [show singularChainBoundary X (2 + 2 + 1) w = smallCycle N Z - Z from hw, extendCap, map_sub,
      even_two.neg_one_pow, one_smul] at h
    exact h
  rw [← h']
  abel

end TopManifold.EquivariantHomology

end
