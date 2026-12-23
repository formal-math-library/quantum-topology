/-
The standard ribbon structure of `U_t(sl_N)`.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNCompletion
import Canon.Lemmas.QuantumGroup.TypeOneRibbon
import Canon.Lemmas.QuantumGroup.TypeAExtremeWeights

/-!
# The standard ribbon structure of `U_t(sl_N)`

With `2ρ = (2, …, 2)` in the coordinates of the fundamental weights, the operator `K_{2ρ}⁻¹ u` is
a ribbon element for the L-operators of the modules of type 1. Its compatibility with duals uses
that a cyclic highest weight module of weight `z` has the lowest weight `-z ∘ rev` and that the
form is invariant under `rev`.

## Main results

* `SlN.form_comp_rev`: invariance of the form.
* `SlN.exists_isStandard`: the standard ribbon structure exists and has L-operators.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

/-- The Cartan matrix of type A is symmetric under the reversal of the diagram. -/
theorem cartan_typeA_rev (i j : Fin m) :
    (CartanDatum.typeA m).cartan i.rev j.rev = (CartanDatum.typeA m).cartan i j := by
  simp only [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
    Fin.val_rev, Fin.rev_inj]
  split_ifs <;> first | rfl | omega

/-- The form is invariant under the reversal of the diagram. -/
theorem form_comp_rev (x y : Fin m → ℤ) :
    form m (x ∘ Fin.rev) (y ∘ Fin.rev) = form m x y := by
  have hC : (CartanDatum.typeA m).cartan.submatrix Fin.rev Fin.rev =
      (CartanDatum.typeA m).cartan :=
    Matrix.ext fun i j => cartan_typeA_rev i j
  have hA : (CartanDatum.typeA m).cartan.adjugate.submatrix Fin.rev Fin.rev =
      (CartanDatum.typeA m).cartan.adjugate := by
    conv_rhs => rw [← hC]
    exact (Matrix.adjugate_submatrix_equiv_self Fin.revPerm _).symm
  have hM : (Matrix.diagonal (fun i => ((CartanDatum.typeA m).d i : ℤ)) *
      (CartanDatum.typeA m).cartan.adjugate) = (CartanDatum.typeA m).cartan.adjugate := by
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  simp only [form, CartanDatum.scaledWeightForm, hM, dotProduct, Matrix.mulVec]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hA]
  simp

/-- The standard ribbon structure of `U_t(sl_N)` exists and has L-operators. -/
theorem exists_isStandard (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃ 𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1))),
      Nonempty 𝓡.LOperators ∧ IsStandard m q 𝓡 := by
  classical
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  set μ : Fin m → ℤ := fun _ => 2 with hμdef
  have hμ : ∀ i, (CartanDatum.typeA m).weightDatum.pairing i μ =
      2 * ((CartanDatum.typeA m).d i : ℤ) := fun i => by
    simp [hμdef, CartanDatum.weightDatum, LatticeDatum.weightLattice, mul_comm]
  have hval : ∀ x, (Uq.ribbonVal (torusForm m q) μ x : kˣ) =
      q ^ (-form m x (fun i => x i + 2)) := fun x => by
    rw [Uq.ribbonVal, ← hχ.add_right, zpow_neg]
    rfl
  refine exists_isStandard_of_ribbon hgen
    (fun W hW => (Uq.isUnit_ribbonOp hC hq hχ hμ ((isTypeOne_iff W).mp hW)).unit)
    (fun V hV => Uq.isRepHom_ribbonOp hC hq hχ μ hμ _)
    (fun V W hV hW f hf => Uq.ribbonOp_natural hC hq hχ μ _ _ hf)
    (fun V W hV hW => Uq.ribbonOp_tensor hC hq hχ μ hμ ((isTypeOne_iff V).mp hV)
      ((isTypeOne_iff W).mp hW) _)
    (fun V hV => ?_) (fun W hW x v hv => ?_)
  · refine Uq.ribbonOp_dual hC hq hχ hμ ((isTypeOne_iff V).mp hV)
      fun N hN z v y w hv hvN hv0 hE hw hwN hw0 hF hgv hgw => ?_
    -- the two extreme weights of `N`
    let π' : Algebra m (q ^ (m + 1)) →ₐ[k] Module.End k N :=
      AlgHom.ofLinearMap
        { toFun := fun a => (V.ρ a).restrict (hN a)
          map_add' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp)
          map_smul' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp) }
        (LinearMap.ext fun v => Subtype.ext (by simp))
        (fun a b => LinearMap.ext fun v => Subtype.ext (by simp))
    have hι : Hopf.IsRepHom π' V.ρ N.subtype := fun a => LinearMap.ext fun v => rfl
    have hπ' : Uq.IsTypeOne (torusForm m q) π' :=
      Uq.IsTypeOne.of_injective hχ hι N.injective_subtype ((isTypeOne_iff V).mp hV)
    have htop : ∀ (u : V.V) (hu : u ∈ N),
        (∀ p : Submodule k V.V, (∀ a, ∀ b ∈ p, V.ρ a b ∈ p) → u ∈ p → N ≤ p) →
        ∀ p : Submodule k N, (∀ a, ∀ b ∈ p, π' a b ∈ p) → ⟨u, hu⟩ ∈ p → p = ⊤ := by
      intro u hu hgu p hp hup
      have h := hgu (p.map N.subtype)
        (fun a b hb => by
          obtain ⟨c, hc, rfl⟩ := hb
          exact ⟨π' a c, hp a c hc, rfl⟩) ⟨_, hup, rfl⟩
      refine eq_top_iff.mpr fun b _ => ?_
      obtain ⟨c, hc, hcb⟩ := h b.2
      exact Subtype.ext hcb ▸ hc
    have hy : ∀ i, y i = -z (Fin.rev i) := by
      have mem : ∀ (x : Fin m → ℤ) (u : V.V) (hu : u ∈ N),
          u ∈ Uq.torusWeightSpace (torusForm m q) V.ρ x →
            (⟨u, hu⟩ : N) ∈ Uq.torusWeightSpace (torusForm m q) π' x := fun x u hu hux =>
        Uq.mem_torusWeightSpace.mpr fun μ' => Subtype.ext (Uq.K_apply_of_mem hux μ')
      exact Uq.TypeA.lowest_eq_neg_rev hq hχ (mem z v hvN hv)
        (fun h => hv0 (congrArg Subtype.val h)) (fun i => Subtype.ext (hE i))
        (mem y w hwN hw) (fun h => hw0 (congrArg Subtype.val h)) (fun i => Subtype.ext (hF i))
        (htop v hvN hgv) (htop w hwN hgw)
    have hzy : -y = z ∘ Fin.rev := funext fun i => by simp [hy]
    rw [hval, hval, hzy]
    congr 2
    rw [show (fun i => (z ∘ Fin.rev) i + 2) = (fun i => z i + 2) ∘ Fin.rev from rfl,
      form_comp_rev]
  · rw [← hval]
    exact Uq.ribbonOp_apply_of_highest hC hq hχ μ _ ((isWeightVector_iff W x v).mp hv.1) hv.2

end SlN

end QuantumGroup
