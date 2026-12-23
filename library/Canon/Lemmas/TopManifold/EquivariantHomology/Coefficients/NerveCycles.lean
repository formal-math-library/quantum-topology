/-
Cycles with coefficients in a ring over the group algebra, seen on a nerve.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.Chains

/-!
# Cycles with coefficients, seen on a nerve

Chains of a covering with coefficients in a ring `S` over the group algebra have values on twisted
cochains with values in a left `S`-module.  A cochain extended from a nerve is the combination of
the extensions of the basis cochains with its values.  So cycles whose values on these differ by a
boundary of the nerve are homologous.

## Main definitions

* `TopManifold.EquivariantHomology.extendAct ι M`: the group acts on a module over `S`.

## Main results

* `TopManifold.EquivariantHomology.exists_sub_eq_extendBoundary`: homologous cycles.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
open TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {Γ : Type} [Group Γ] {S : Type} [Ring S] (ι : MonoidAlgebra ℂ Γ →+* S)

/-- A group element acts on a module over the ring `S`. -/
def extendAct (M : Type) [AddCommGroup M] [Module S M] : Γ →* AddMonoid.End M :=
  (Module.toAddMonoidEnd S M).toMonoidHom.comp (ι.toMonoidHom.comp (MonoidAlgebra.of ℂ Γ))

variable {M : Type} [AddCommGroup M] [Module S M]

/-- The action is that of the image in `S`. -/
@[simp] theorem extendAct_apply (g : Γ) (m : M) :
    extendAct ι M g m = ι (MonoidAlgebra.single g 1) • m := rfl

/-- The coboundary of a twisted cochain is its value on boundaries. -/
theorem linearCombination_cobdry_extendAct {V : Type} [TopologicalSpace V] {n : ℕ}
    {a : singularCochain V Γ 1} (ha : IsGroupCocycle a) (φ : Twisted.Simplex V n → M)
    (c : (TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌ →₀ S) :
    Finsupp.linearCombination S (Twisted.cobdry (extendAct ι M) a φ) c =
      Finsupp.linearCombination S φ (extendBoundary ι a n c) := by
  let _ : Module (MonoidAlgebra ℂ Γ) M := Module.compHom M ι
  have h : ∀ x : CoverChain ℂ V Γ n, Finsupp.linearCombination S φ (extendChain ι x) =
      Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single σ r =>
      rw [extendChain_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      rfl
  rw [extendBoundary, Finsupp.linearCombination_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination S f c) (funext fun σ => ?_)
  have h1 := linearCombination_cobdry ha φ (Finsupp.single σ (1 : MonoidAlgebra ℂ Γ))
  rw [Finsupp.linearCombination_single, one_smul, coverBoundary, Finsupp.linearCombination_single,
    one_smul] at h1
  exact h1.trans (h _).symm

section Nerve

variable {X : Type} [MetricSpace X] {ε : ℝ} {N : Nerve X ε} {a : singularCochain X Γ 1}
  {c : X → X → Γ} {n : ℕ}

variable (N a c) in
open scoped Classical in
/-- The twisted cochain that a tuple of the nerve gives, with values in the group algebra. -/
def basisCochain (w : N.Tuple n) : singularCochain X (MonoidAlgebra ℂ Γ) n :=
  N.extendCochain (groupAlgebraAct Γ) c a (Pi.single w 1)

/-- The values of a pulled back cochain as a sum over all tuples. -/
theorem pullback_extendAct {I : Type} (p : I → X) (D : (I →₀ ℤ) →ₗ[ℤ] (N.Tuple n →₀ ℤ))
    (W : N.Tuple n → M) (i : I) :
    pullback (extendAct ι M) c p N.tuplePos D W i =
      ∑ v, ι (MonoidAlgebra.single (c (p i) (N.tuplePos v))
        ((FarTopology.Rho.Duality.opBlock D i v : ℚ) : ℂ)) • W v := by
  let _ : Module (MonoidAlgebra ℂ Γ) M := Module.compHom M ι
  exact pullback_moduleAct N c p D W i

/-- The values of a cochain extended from a nerve. -/
theorem extendCochain_extendAct_apply (W : N.Tuple n → M) (σ : Twisted.Simplex X n) :
    N.extendCochain (extendAct ι M) c a W σ = ∑ w, ι (basisCochain N a c w σ) • W w := by
  let _ : Module (MonoidAlgebra ℂ Γ) M := Module.compHom M ι
  have h := linearCombination_extendCochain N a c W (Finsupp.single σ (1 : MonoidAlgebra ℂ Γ))
  simp only [Finsupp.linearCombination_single, one_smul] at h
  exact h

/-- A cochain extended from a nerve is the combination with its values of the cochains of the
tuples. -/
theorem linearCombination_extendCochain_extendAct (W : N.Tuple n → M)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ S) :
    Finsupp.linearCombination S (N.extendCochain (extendAct ι M) c a W) x =
      ∑ w, Finsupp.linearCombination S (fun σ => ι (basisCochain N a c w σ)) x • W w := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul, Finset.sum_add_distrib]
  | single σ s =>
    simp only [Finsupp.linearCombination_single, extendCochain_extendAct_apply, Finset.smul_sum,
      smul_assoc]

/-- **Homologous cycles from a nerve.**  If the values of two cycles on the cochains of the tuples
of a fine nerve differ by the round trip of the nerve and a boundary, the cycles are homologous. -/
theorem exists_sub_eq_extendBoundary {ρ : ℝ} (hε : 0 < ε) (hρ : 8 * ε ≤ ρ)
    (hc : IsLocalCocycle ρ c) (hac : Twisted.IsEdgeValue ρ c a) (ha : IsGroupCocycle a)
    {y x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ S} (hy : extendBoundary ι a n y = 0)
    (hx : extendBoundary ι a n x = 0) (G : N.Tuple (n + 2) → S)
    (h : ∀ w, Finsupp.linearCombination S (fun σ => ι (basisCochain N a c w σ)) y =
      ∑ v, Finsupp.linearCombination S (fun σ => ι (basisCochain N a c v σ)) x *
            ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
              ((FarTopology.Rho.Duality.opBlock
                (N.toTuples (n + 1) ∘ₗ N.ofTuples (n + 1)) v w : ℚ) : ℂ)) +
        ∑ v, G v * ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((FarTopology.Rho.Duality.opBlock (N.tupleBdry (n + 1)) v w : ℚ) : ℂ))) :
    ∃ w, y - x = extendBoundary ι a (n + 1) w := by
  have ha' := isCocycle_of_isGroupCocycle ha
  -- the universal cocycle, with values in the chains modulo boundaries
  set B := LinearMap.range (extendBoundary ι a (n + 1)) with hB
  set φ : Twisted.Simplex X (n + 1) → ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ S) ⧸ B :=
    fun σ => B.mkQ (Finsupp.single σ 1) with hφdef
  have hmk : ∀ z, Finsupp.linearCombination S φ z = B.mkQ z := fun z => by
    conv_rhs => rw [← z.sum_single]
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun σ _ => by
      rw [hφdef, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hφ : Twisted.cobdry (extendAct ι _) a φ = 0 := funext fun σ => by
    have h := linearCombination_cobdry_extendAct ι ha φ (Finsupp.single σ (1 : S))
    rw [Finsupp.linearCombination_single, one_smul, hmk] at h
    exact h.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  -- on cycles a cocycle and its extension from the nerve have the same values
  have hval : ∀ ψ : Twisted.Simplex X (n + 1) →
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ S) ⧸ B,
      Twisted.cobdry (extendAct ι _) a ψ = 0 → ∀ z, extendBoundary ι a n z = 0 →
        Finsupp.linearCombination S (N.extendCochain (extendAct ι _) c a
          (N.restrictCochain (extendAct ι _) c ψ)) z =
            Finsupp.linearCombination S ψ z := fun ψ hψ z hz => by
    obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain (act := extendAct ι _) hε hρ hc hac
      ha' hψ
    have h := linearCombination_cobdry_extendAct ι ha η z
    rw [hz, map_zero] at h
    rw [hη]
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add] at h ⊢
    rw [h, add_zero]
  set V := N.restrictCochain (extendAct ι _) c φ with hVdef
  have hV : N.tupleCobdry (extendAct ι _) c V = 0 := by
    rw [hVdef, ← N.restrictCochain_cobdry hε hρ hc hac ha', hφ]
    exact pullback_zero_cochain _ _ _
  have hV' : Twisted.cobdry (extendAct ι _) a (N.extendCochain (extendAct ι _) c a V) = 0 := by
    obtain ⟨η, hη⟩ := N.exists_extendCochain_restrictCochain (act := extendAct ι _) hε hρ hc hac
      ha' hφ
    rw [hVdef, hη, Twisted.cobdry_add, Twisted.cobdry_cobdry _ ha', hφ, add_zero]
  have h₀ : ∀ v, ∑ w, ι (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
      ((FarTopology.Rho.Duality.opBlock (N.tupleBdry (n + 1)) v w : ℚ) : ℂ)) • V w = 0 :=
    fun v => by
      rw [← pullback_extendAct]
      exact congrFun hV v
  have key : Finsupp.linearCombination S (N.extendCochain (extendAct ι _) c a V) y =
      Finsupp.linearCombination S (N.extendCochain (extendAct ι _) c a V) x := by
    rw [← hval _ hV' x hx, linearCombination_extendCochain_extendAct,
      linearCombination_extendCochain_extendAct, N.restrictCochain_extendCochain hε hρ hc hac ha']
    simp only [pullback_extendAct, Finset.smul_sum, smul_smul, h, add_smul, Finset.sum_add_distrib,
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
