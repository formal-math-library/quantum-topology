/-
Elements of the Lie algebra that commute with enough points are central.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalReducible
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRep
import Canon.Lemmas.StatementNotions.CommutingPairs.FixedTorus
import Canon.Lemmas.StatementNotions.QuantumReduction.Conjugation
import Canon.Lemmas.StatementNotions.SmallHopf.SemisimpleAverage

/-!
# Central elements of the Lie algebra

Let points of a connected reductive group be fixed by no more of the Lie algebra than by its centre.
An element of the Lie algebra that commutes with the points on all irreducible representations
commutes with them on all representations, so it is central.

## Main results

* `StatementNotions.AzumayaFibre.exists_apply_coeff_eq`: a linear form on functions acts on a
  representation.
* `StatementNotions.AzumayaFibre.lie_eq_zero_of_forall_commute`: the centrality.
-/

open WithConv QuantumGroup ChainFactorization AffineGroup
open ReductiveDatum envelopingAlgebra ShortProofs.GoodLocus ShortProofs.CharacterVariety.Model
open HopfAlgebra (PointDerivation)

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- A linear form on functions acts on a representation as an element of `U(𝔤)`. -/
theorem exists_apply_coeff_eq (F : ClassicalFunctions G →ₗ[ℂ] ℂ) (L : ClassicalRep G ℂ)
    [Module.Finite ℂ L.V] : ∃ u, ∀ v φ, F (ClassicalFunctions.coeff L v φ) = φ (L.ρ u v) := by
  let S := LinearMap.range (entriesOf (coeffMatrix L))
  obtain ⟨u, hu⟩ := exists_valueAt_eq S (F ∘ₗ S.subtype)
  exact ⟨u, fun v φ => (hu ⟨_, _, entriesOf_coeffMatrix_applyₗ L v φ⟩).symm⟩

/-- Products of linear forms act on representations by composition. -/
theorem convMul_apply_coeff {F F' : ClassicalFunctions G →ₗ[ℂ] ℂ} {L : ClassicalRep G ℂ}
    [Module.Finite ℂ L.V] {a a' : Module.End ℂ L.V}
    (h : ∀ v φ, F (ClassicalFunctions.coeff L v φ) = φ (a v))
    (h' : ∀ v φ, F' (ClassicalFunctions.coeff L v φ) = φ (a' v)) (v : L.V)
    (φ : Module.Dual ℂ L.V) :
    (toConv F * toConv F') (ClassicalFunctions.coeff L v φ) = φ (a (a' v)) := by
  let b := Module.finBasis ℂ L.V
  rw [LinearMap.convMul_apply, comul_classicalCoeff]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, h, h']
  conv_rhs => rw [← b.sum_repr (a' v)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A linear form on functions commutes with an element of `U(𝔤)` on all representations if it does
so on the irreducible ones. -/
theorem commute_of_forall_irreducible {F : ClassicalFunctions G →ₗ[ℂ] ℂ}
    {c : G.envelopingAlgebra ℂ}
    (h : ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V], Hopf.IsIrreducibleRep L.ρ →
      ∀ a : Module.End ℂ L.V, (∀ v φ, φ (a v) = F (ClassicalFunctions.coeff L v φ)) →
        Commute a (L.ρ c))
    (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] {u : G.envelopingAlgebra ℂ}
    (hu : ∀ v φ, F (ClassicalFunctions.coeff L v φ) = φ (L.ρ u v)) :
    Commute (L.ρ u) (L.ρ c) := by
  let _ : Module (G.envelopingAlgebra ℂ) L.V := Module.compHom L.V L.ρ.toRingHom
  have hsm (a : G.envelopingAlgebra ℂ) (v : L.V) : a • v = L.ρ a v := rfl
  have : IsScalarTower ℂ (G.envelopingAlgebra ℂ) L.V :=
    ⟨fun r a v => by rw [hsm, hsm, map_smul, LinearMap.smul_apply]⟩
  have : IsSemisimpleModule (G.envelopingAlgebra ℂ) L.V :=
    { exists_isCompl := fun S => by
        obtain ⟨S', hS', hc⟩ := exists_isCompl_stable L.ρ L.iSup_weightSpace
          (W := S.restrictScalars ℂ) fun a w hw => S.smul_mem a hw
        refine ⟨{ S' with smul_mem' := fun a w hw => hS' a w hw },
          Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 hc.disjoint x hx hx',
          codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
        obtain ⟨y, hy, z, hz, rfl⟩ :=
          Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
        exact Submodule.add_mem_sup hy hz }
  -- the elements commute on the simple submodules
  have key (S : Submodule (G.envelopingAlgebra ℂ) L.V) [IsSimpleModule (G.envelopingAlgebra ℂ) S]
      (v : L.V) (hv : v ∈ S) : L.ρ u (L.ρ c v) = L.ρ c (L.ρ u v) := by
    have hfin : Module.Finite ℂ S :=
      Module.Finite.of_injective (S.subtype.restrictScalars ℂ) Subtype.val_injective
    have hw : ⨆ x : Λ, weightSpace G ℂ (Algebra.lsmul ℂ ℂ S) x = ⊤ := by
      refine eq_top_iff.2 fun w _ => ?_
      have h : S.restrictScalars ℂ ≤ (⨆ x : Λ, weightSpace G ℂ (Algebra.lsmul ℂ ℂ S) x).map
          (S.subtype.restrictScalars ℂ) :=
        (le_iSup_inf_weightSpace L.ρ L.iSup_weightSpace _ fun μ w hw => S.smul_mem _ hw).trans
          (iSup_le fun x z hz => ⟨⟨z, hz.1⟩, Submodule.mem_iSup_of_mem x
            (mem_weightSpace.2 fun μ => Subtype.ext (mem_weightSpace.1 hz.2 μ)), rfl⟩)
      obtain ⟨z, hz, hzw⟩ := h w.2
      rwa [← Subtype.ext (a1 := z) (a2 := w) hzw]
    let N := toClassicalRep G { V := S, ρ := Algebra.lsmul ℂ ℂ S } hw
    have : Module.Finite ℂ N.V := hfin
    have h1 := h N (SmallHopf.isIrreducibleRep_lsmul (M := S)) (N.ρ u) fun v φ => by
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := S.restrictScalars ℂ) φ
      have e (a : G.envelopingAlgebra ℂ) : φ (N.ρ a v) = ψ (L.ρ a v.1) :=
        (LinearMap.congr_fun hψ _).symm
      rw [e, ← hu]
      exact congrArg F (functional_injective G (LinearMap.ext fun a => (e a).symm))
    exact congrArg Subtype.val (LinearMap.congr_fun h1.eq ⟨v, hv⟩)
  have hv (v : L.V) : L.ρ u (L.ρ c v) = L.ρ c (L.ρ u v) := by
    have hv := (IsSemisimpleModule.sSup_simples_eq_top (G.envelopingAlgebra ℂ) L.V).ge
      (Submodule.mem_top (x := v))
    rw [sSup_eq_iSup'] at hv
    refine Submodule.iSup_induction _ (motive := fun v => L.ρ u (L.ρ c v) = L.ρ c (L.ρ u v)) hv
      (fun S v hv => ?_) (by simp) fun v w hv hw => by simp only [map_add, hv, hw]
    have : IsSimpleModule (G.envelopingAlgebra ℂ) S.1 := S.2
    exact key S v hv
  exact LinearMap.ext hv

/-- **Points with central stabiliser**: an element of the Lie algebra that commutes with the points
on all irreducible representations is central. -/
theorem lie_eq_zero_of_forall_commute {J : Type*} {x : J → ClassicalFunctions G →ₐ[ℂ] ℂ}
    (hx : HasCentralStabilizer x) {z : G.lieAlgebra ℂ}
    (h : ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V], Hopf.IsIrreducibleRep L.ρ →
      ∀ i (a : Module.End ℂ L.V), (∀ v φ, φ (a v) = x i (ClassicalFunctions.coeff L v φ)) →
        Commute a (L.ρ (ι G ℂ z)))
    (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (y : G.lieAlgebra ℂ) :
    L.ρ (ι G ℂ ⁅z, y⁆) = 0 := by
  let D (y : G.lieAlgebra ℂ) : PointDerivation ℂ (ClassicalFunctions G) :=
    PointDerivation.mk (evalAt G (ι G ℂ y)) (QuantumReduction.isPointDerivation_evalAt y)
  have hD (y : G.lieAlgebra ℂ) (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (v : L.V)
      (φ : Module.Dual ℂ L.V) : PointDerivation.toForm ℂ _ (D y) (ClassicalFunctions.coeff L v φ) =
        φ (L.ρ (ι G ℂ y) v) := rfl
  have hfix (i : J) : PointDerivation.adjoint (x i) (D z) = D z := by
    refine (CommutingPairs.adjoint_eq_iff (s := Points.of (x i))).2
      (ofConv_injective (LinearMap.ext fun f => ?_))
    refine span_coeffAt (LinearMap.eqLocus _ _) (fun M hM φ v => ?_) f
    have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
    obtain ⟨u, hu⟩ := exists_apply_coeff_eq (x i).toLinearMap (toClassicalRep G M hM)
    have h1 := commute_of_forall_irreducible (fun L _ hL a ha => h L hL i a ha) _ hu
    refine (convMul_apply_coeff hu (hD z _) v φ).trans (Eq.trans ?_
      (convMul_apply_coeff (hD z _) hu v φ).symm)
    exact congrArg φ (LinearMap.congr_fun h1.eq v)
  have h0 : ⁅D z, D y⁆ = 0 := hx _ hfix _
  refine LinearMap.ext fun v => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have h1 := PointDerivation.toForm_lie (D z) (D y) (ClassicalFunctions.coeff L v φ)
  rw [h0, convMul_apply_coeff (hD z L) (hD y L), convMul_apply_coeff (hD y L) (hD z L)] at h1
  rw [ι_lie, map_sub, map_mul, map_mul, LinearMap.sub_apply, map_sub]
  exact h1.symm.trans (LinearMap.congr_fun (map_zero _) _)

end StatementNotions.AzumayaFibre
