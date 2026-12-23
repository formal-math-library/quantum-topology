/-
Twisted cochains with values in a module over the group algebra.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.NerveMatrices
import Canon.Lemmas.TopManifold.EquivariantHomology.Rank

/-!
# Twisted cochains with values in a module

A left module `M` over `ℂ[Γ]` is a coefficient module for twisted cochains, and the chains of the
covering with complex coefficients have values on them in `M`.  A cochain extended from a nerve is
the combination of the extensions of the basis cochains with its values.  So cycles whose values on
these differ by a boundary of the nerve are homologous.

## Main results

* `TopManifold.EquivariantHomology.pullback_moduleAct`,
  `TopManifold.EquivariantHomology.linearCombination_extendCochain`: cochains of a nerve.
* `TopManifold.EquivariantHomology.exists_sub_eq_coverBoundary`: homologous cycles, seen on a nerve.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] [Module (MonoidAlgebra ℂ Γ) M]

/-- On the group algebra the action is multiplication. -/
theorem moduleAct_self : moduleAct ℂ Γ (MonoidAlgebra ℂ Γ) = groupAlgebraAct Γ := rfl

section Nerve

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) (a : singularCochain X Γ 1)
  (c : X → X → Γ) {n : ℕ}

/-- The values of a pulled back cochain as a sum over all tuples. -/
theorem pullback_moduleAct {I : Type} (p : I → X) (D : (I →₀ ℤ) →ₗ[ℤ] (N.Tuple n →₀ ℤ))
    (V : N.Tuple n → M) (i : I) :
    pullback (moduleAct ℂ Γ M) c p N.tuplePos D V i =
      ∑ v, (MonoidAlgebra.single (c (p i) (N.tuplePos v))
        ((FarTopology.Rho.Duality.opBlock D i v : ℚ) : ℂ) : MonoidAlgebra ℂ Γ) • V v := by
  refine (Finsupp.sum_fintype _ (fun v (m : ℤ) => m • moduleAct ℂ Γ M (c (p i) (N.tuplePos v))
    (V v)) fun _ => zero_smul _ _).trans (Finset.sum_congr rfl fun v _ => ?_)
  rw [moduleAct_apply, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℂ, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]
  simp [FarTopology.Rho.Duality.opBlock]

open scoped Classical in
/-- A cochain extended from a nerve is the combination with its values of the extensions of the
basis cochains. -/
theorem linearCombination_extendCochain (V : N.Tuple n → M) (x : CoverChain ℂ X Γ n) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (N.extendCochain (moduleAct ℂ Γ M) c a V) x =
      ∑ w, Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
        (N.extendCochain (groupAlgebraAct Γ) c a (Pi.single w 1)) x • V w := by
  have hadd : ∀ V V' : N.Tuple n → M, N.extendCochain (moduleAct ℂ Γ M) c a (V + V') =
      N.extendCochain (moduleAct ℂ Γ M) c a V + N.extendCochain (moduleAct ℂ Γ M) c a V' :=
    fun V V' => by
      rw [Nerve.extendCochain, Nerve.extendCochain, Nerve.extendCochain,
        ← Twisted.smallCochain_add]
      simp only [pullback_add_cochain, Pi.add_apply]
      rfl
  let T : (N.Tuple n → M) →+ (Twisted.Simplex X n → M) :=
    AddMonoidHom.mk' (N.extendCochain (moduleAct ℂ Γ M) c a) hadd
  have hV : V = ∑ w, fun v => (Pi.single w 1 : N.Tuple n → MonoidAlgebra ℂ Γ) v • V w := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply, ite_smul]
  have hT : N.extendCochain (moduleAct ℂ Γ M) c a V = ∑ w, fun σ =>
      N.extendCochain (groupAlgebraAct Γ) c a (Pi.single w 1) σ • V w := by
    show T V = _
    conv_lhs => rw [hV, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (FarTopology.Rho.map_extendCochain N n (c := c) (act := groupAlgebraAct Γ)
      (act' := moduleAct ℂ Γ M)
      ((LinearMap.toSpanSingleton (MonoidAlgebra ℂ Γ) M (V w)).toAddMonoidHom)
      (fun g r => mul_smul _ _ _) a (Pi.single w 1)).symm
  rw [hT]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum,
    Finset.sum_smul, smul_assoc]
  exact Finset.sum_comm

variable {N a c}

open scoped Classical in
/-- **Homologous cycles from a nerve.**  If the values of two cycles on the extensions of the basis
cochains of a fine nerve differ by the round trip of the nerve and a boundary, the cycles are
homologous. -/
theorem exists_sub_eq_coverBoundary {ρ : ℝ} (hε : 0 < ε) (hρ : 8 * ε ≤ ρ)
    (hc : IsLocalCocycle ρ c) (hac : Twisted.IsEdgeValue ρ c a) (ha : IsGroupCocycle a)
    {y x : CoverChain ℂ X Γ (n + 1)} (hy : coverBoundary ℂ a n y = 0)
    (hx : coverBoundary ℂ a n x = 0) (G : N.Tuple (n + 2) → MonoidAlgebra ℂ Γ)
    (h : ∀ w, Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
        (N.extendCochain (groupAlgebraAct Γ) c a (Pi.single w 1)) y =
      ∑ v, Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
          (N.extendCochain (groupAlgebraAct Γ) c a (Pi.single v 1)) x *
            MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w)) ((FarTopology.Rho.Duality.opBlock
              (N.toTuples (n + 1) ∘ₗ N.ofTuples (n + 1)) v w : ℚ) : ℂ) +
        ∑ v, G v * MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((FarTopology.Rho.Duality.opBlock (N.tupleBdry (n + 1)) v w : ℚ) : ℂ)) :
    ∃ w, y - x = coverBoundary ℂ a (n + 1) w := by
  have ha' := isCocycle_of_isGroupCocycle ha
  -- the universal cocycle, with values in the chains modulo boundaries
  set B := LinearMap.range (coverBoundary ℂ a (n + 1)) with hB
  set φ : Twisted.Simplex X (n + 1) → CoverChain ℂ X Γ (n + 1) ⧸ B :=
    fun σ => B.mkQ (Finsupp.single σ 1) with hφdef
  have hmk : ∀ z, Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ z = B.mkQ z := fun z => by
    conv_rhs => rw [← z.sum_single]
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun σ _ => by
      rw [hφdef, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hφ : Twisted.cobdry (moduleAct ℂ Γ _) a φ = 0 := funext fun σ => by
    have h := linearCombination_cobdry ha φ (Finsupp.single σ (1 : MonoidAlgebra ℂ Γ))
    rw [Finsupp.linearCombination_single, one_smul, hmk] at h
    exact h.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  -- on cycles a cocycle and its extension from the nerve have the same values
  have hval : ∀ ψ : Twisted.Simplex X (n + 1) → CoverChain ℂ X Γ (n + 1) ⧸ B,
      Twisted.cobdry (moduleAct ℂ Γ _) a ψ = 0 → ∀ z, coverBoundary ℂ a n z = 0 →
        Finsupp.linearCombination (MonoidAlgebra ℂ Γ) (N.extendCochain (moduleAct ℂ Γ _) c a
          (N.restrictCochain (moduleAct ℂ Γ _) c ψ)) z =
            Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ z := fun ψ hψ z hz => by
    obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain (act := moduleAct ℂ Γ _) hε hρ hc hac
      ha' hψ
    have h := linearCombination_cobdry ha η z
    rw [hz, map_zero] at h
    rw [hη]
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add] at h ⊢
    rw [h, add_zero]
  set V := N.restrictCochain (moduleAct ℂ Γ _) c φ with hVdef
  have hV : N.tupleCobdry (moduleAct ℂ Γ _) c V = 0 := by
    rw [hVdef, ← N.restrictCochain_cobdry hε hρ hc hac ha', hφ]
    exact pullback_zero_cochain _ _ _
  have hV' : Twisted.cobdry (moduleAct ℂ Γ _) a (N.extendCochain (moduleAct ℂ Γ _) c a V) = 0 := by
    obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain (act := moduleAct ℂ Γ _) hε hρ hc hac
      ha' hφ
    rw [hVdef, hη, Twisted.cobdry_add, Twisted.cobdry_cobdry _ ha', hφ, add_zero]
  have h₀ : ∀ v, ∑ w, (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((FarTopology.Rho.Duality.opBlock (N.tupleBdry (n + 1)) v w : ℚ) : ℂ) : MonoidAlgebra ℂ Γ) •
        V w = 0 := fun v => by
    rw [← pullback_moduleAct]
    exact congrFun hV v
  have key : Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
      (N.extendCochain (moduleAct ℂ Γ _) c a V) y =
        Finsupp.linearCombination (MonoidAlgebra ℂ Γ)
          (N.extendCochain (moduleAct ℂ Γ _) c a V) x := by
    rw [← hval _ hV' x hx, linearCombination_extendCochain N a c,
      linearCombination_extendCochain N a c, N.restrictCochain_extendCochain hε hρ hc hac ha']
    simp only [pullback_moduleAct, Finset.smul_sum, smul_smul, h, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    rw [Finset.sum_comm, add_eq_left, Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp only [mul_smul, ← Finset.smul_sum, h₀ v, smul_zero]
  rw [hval φ hφ y hy, hval φ hφ x hx, hmk, hmk, ← sub_eq_zero, ← map_sub] at key
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 key
  exact ⟨w, hw.symm⟩

end Nerve

end TopManifold.EquivariantHomology

end
