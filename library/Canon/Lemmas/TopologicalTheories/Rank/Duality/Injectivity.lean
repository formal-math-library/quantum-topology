/-
Twisted Poincaré duality on a closed manifold, as injectivity.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.CupExtend
import Canon.Lemmas.TopologicalTheories.Rank.Duality.NerveInjectivity
import Canon.Lemmas.TopologicalTheories.Rank.Duality.SmallCycle
import Canon.Lemmas.TopologicalTheories.Rho.CubeLocality

/-!
# Cocycles with boundary cap product are coboundaries

On a closed manifold let the cup product matrices of a cycle on fine nerves have local left inverses
up to homotopy.  Then a twisted cocycle whose twisted products on the cycle with the cochains of
complementary degree are the values of a twisted boundary is a coboundary: it is moved to a nerve,
where the twisted inverse applies, and back.

## Main results

* `FarTopology.Rank.exists_coboundary_eq_of_cup_mem_of_inverse`: the injectivity.
-/

open Finsupp AlgebraicTopology GroupRing TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [MetricSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- **Injectivity**, given local left inverses of the cup product matrices. -/
theorem exists_coboundary_eq_of_cup_mem_of_inverse [CompactSpace X] {p q : ℕ}
    (hX : ∀ x : X,
      ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (p + q + 1))), x ∈ Φ.source)
    {z : singularChain X (p + q + 1)} (hz : singularChainBoundary X (p + q + 1) z = 0)
    (hinv : ∀ r > 0, ∃ ε₀ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ ε₀ →
      ∃ χ H E : Matrix (Idx N (p + q + 1)) (Idx N (p + q + 1)) ℚ,
        IsLocal (idxPos N _) (idxPos N _) r χ ∧ IsLocal (idxPos N _) (idxPos N _) r H ∧
        coboundary N _ * χ = χ * (coboundary N _).transpose ∧
        χ * cupMatrix N z - roundTrip N _ = coboundary N _ * H + H * coboundary N _ + E ∧
        ∀ i j, (j.1 : ℕ) ≠ p + q + 1 + 1 → E i j = 0)
    (ha : IsGroupCocycle a) {θ : singularCochain X (MonoidAlgebra ℂ Γ) (q + 1)}
    (hθ : equivariantCoboundary a θ = 0)
    (h : (fun ψ => cupValue a p (q + 1) (p + q + 1) z ψ θ) ∈ boundaryFunctionals a p) :
    ∃ F, equivariantCoboundary a F = θ := by
  classical
  rcases isEmpty_or_nonempty X with hX' | hX'
  · exact ⟨0, funext fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
  have hM : IsTopologicalManifold (p + q + 1) X :=
    ⟨inferInstance, inferInstance, fun x => Or.inl (hX x)⟩
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hM ha'
  obtain ⟨ε₀, hε₀, hε⟩ := hinv (ρ / 4) (by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ε₀ (ρ / 16) := ⟨_, rfl⟩
  have hεpos : 0 < ε := hεdef ▸ lt_min hε₀ (by positivity)
  have hερ : ε ≤ ρ / 16 := hεdef ▸ min_le_right _ _
  obtain ⟨N⟩ := exists_nerve hM hεpos
  obtain ⟨χ, H, E, hχ, hH, hdχ, hinvN, hE⟩ := hε ε N hεpos (hεdef ▸ min_le_left _ _)
  have hρ8 : 8 * ε ≤ ρ := by linarith
  have hθ' : Twisted.cobdry (groupAlgebraAct Γ) a θ = 0 := by
    rw [← equivariantCoboundary_eq_cobdry ha, hθ]
  obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain hεpos hρ8 hc hac ha' hθ'
  set u := N.restrictCochain (groupAlgebraAct Γ) c θ with hudef
  have hu : N.tupleCobdry (groupAlgebraAct Γ) c u = 0 := by
    rw [hudef, ← N.restrictCochain_cobdry hεpos hρ8 hc hac ha', hθ']
    exact pullback_zero_cochain _ _ _
  set θ' := N.extendCochain (groupAlgebraAct Γ) c a u
  have hT : (fun ψ => cupValue a p (q + 1) (p + q + 1) (smallCycle N z) ψ θ') ∈
      boundaryFunctionals a p := by
    have h1 := cupValue_smallCycle_sub_mem ha N hz hθ
    have h2 := cupValue_coboundary_right_mem ha (singularChainBoundary_smallCycle N hz) η
    convert add_mem (add_mem h1 h) h2 using 1
    funext ψ
    simp only [Pi.add_apply, hη, map_add, equivariantCoboundary_eq_cobdry ha]
    abel
  obtain ⟨C, hC⟩ := mem_boundaryFunctionals.1 hT
  obtain ⟨C', hC'⟩ := chainValue_extendCochain N (a := a) (c := c) C
  have hcap : ∀ v : N.Tuple p,
      ∑ w, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((cupBlock N (smallCycle N z) (N.toTuples p) (N.toTuples (q + 1)) v w : ℚ) : ℂ) * u w =
        ∑ x, MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos x))
          ((opBlock (N.tupleBdry p) x v : ℚ) : ℂ) * C' x := fun v => by
    have e := hC (N.extendCochain (groupAlgebraAct Γ) c a (Pi.single v 1))
    rw [cupValue_extendCochain N hρ8 hc hac, equivariantCoboundary_eq_cobdry ha,
      N.cobdry_extendCochain hεpos hρ8 hc hac ha', hC'] at e
    refine Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun x _ => ?_))
    · rw [Finset.sum_eq_single v (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      simp [MonoidAlgebra.one_def, adjointElement_single, ← mul_assoc]
    · rw [tupleCobdry_apply, Finset.sum_eq_single v
        (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Pi.single_eq_same, mul_one,
        adjointElement_single, map_ratCast]
      rcases eq_or_ne (opBlock (N.tupleBdry p) x v) 0 with h0 | h0
      · simp [h0]
      · rw [Rho.localCocycle_swap hc hρ.le
          ((N.dist_le_of_mem_tupleBdry (mem_support_of_opBlock h0)).trans (by linarith))]
  obtain ⟨F, hF⟩ := exists_tupleCobdry_eq_roundTrip hεpos.le hc rfl z (by positivity)
    (by linarith) hχ hH hdχ hinvN hE hu C' hcap
  have hθ'c : Twisted.cobdry (groupAlgebraAct Γ) a θ' = 0 := by
    rw [hη, Twisted.cobdry_add, Twisted.cobdry_cobdry _ ha', hθ', add_zero]
  obtain ⟨ψ, hψ⟩ := N.exists_extendCochain_restrictCochain hεpos hρ8 hc hac ha' hθ'c
  rw [N.restrictCochain_extendCochain hεpos hρ8 hc hac ha', ← hF,
    ← N.cobdry_extendCochain hεpos hρ8 hc hac ha', hη] at hψ
  refine ⟨N.extendCochain (groupAlgebraAct Γ) c a F - η - ψ, ?_⟩
  rw [← twistedCoboundary_apply, map_sub, map_sub]
  simp only [twistedCoboundary_apply, equivariantCoboundary_eq_cobdry ha, hψ]
  abel

end FarTopology.Rank

end
