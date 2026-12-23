import Canon.Lemmas.Links3.Proofs.QuantumGroup.Bar
import Canon.Other.Proofs.QuantumGroup.ShapovalovForm
import Canon.Published3.QuantumGroup.TauAntiautomorphism

/-!
# The antiautomorphism `τ` of a quantum group

For every root datum the antilinear antiautomorphism `Canon.QuantumGroup.tau` corresponds to the
official one, `Published3.QuantumGroup.tau`, under the isomorphism of the quantum groups that keeps
the generators.

## Main result

* `Published3.Links.RootDatum.quantumGroupEquiv_tau`
-/

open QuantumGroup

namespace Published3.Links.RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The isomorphism of the quantum groups over `ℚ(q)` carries the antiautomorphism `τ` to the
official one. -/
theorem quantumGroupEquiv_tau (x : Canon.QuantumGroup R Canon.qVar) :
    quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.tau R x).unop =
      Published3.QuantumGroup.tau (latticeDatum R) (quantumGroupEquiv R Canon.qVar x) := by
  obtain ⟨h₁, hmul, -, hE, hF, hK⟩ :=
    (Uq.existsUnique_rho (k := RatFunc ℚ) (q := Udot.indeterminate) (latticeDatum R)).choose_spec.1
  obtain ⟨-, hs, hE', hF', hK'⟩ := (Uq.existsUnique_bar (latticeDatum R)).choose_spec.1
  have hq (n : ℕ) : ratFuncBar ((Udot.indeterminate ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((Udot.indeterminate ^ n)⁻¹ : (RatFunc ℚ)ˣ) :=
    congrArg Units.val (show Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ)
      (Udot.indeterminate ^ n) = _ by
        rw [map_pow, Uq.units_map_ratFuncBar_indeterminate, inv_pow])
  let τ := Published3.QuantumGroup.tau (latticeDatum R)
  have h₁' : τ 1 = 1 := (congrArg (Uq.barInvolution _) h₁).trans (map_one _)
  have hmul' (x y) : τ (x * y) = τ y * τ x :=
    (congrArg (Uq.barInvolution _) (hmul x y)).trans (map_mul _ _ _)
  have hEτ (i : I) : τ (Uq.E _ _ _ i) = (((Udot.indeterminate ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) • (Uq.K _ _ _ (-R.root i) * Uq.F _ _ _ i) :=
    (congrArg (Uq.barInvolution _) (hE i)).trans <| (hs _ _).trans <|
      congrArg₂ (· • ·) (hq _) <| (map_mul _ _ _).trans <| congrArg₂ (· * ·) (hK' _) (hF' i)
  have hFτ (i : I) : τ (Uq.F _ _ _ i) = (((Udot.indeterminate ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) • (Uq.K _ _ _ (R.root i) * Uq.E _ _ _ i) :=
    (congrArg (Uq.barInvolution _) (hF i)).trans <| (hs _ _).trans <|
      congrArg₂ (· • ·) (hq _) <| (map_mul _ _ _).trans <| congrArg₂ (· * ·)
        ((hK' _).trans <| congrArg _ (neg_neg _)) (hE' i)
  have hKτ (γ : X) : τ (Uq.K _ _ _ γ) = Uq.K _ _ _ (-γ) :=
    (congrArg (Uq.barInvolution _) (hK γ)).trans (hK' γ)
  let e : Canon.QuantumGroup R Canon.qVar ≃ₐ[RatFunc ℚ]
    Uq (RatFunc ℚ) Udot.indeterminate (latticeDatum R) := quantumGroupEquiv R Canon.qVar
  have hEe (i : I) : e (Canon.QuantumGroup.E i) = Uq.E _ _ _ i := quantumGroupEquiv_E R _ i
  have hFe (i : I) : e (Canon.QuantumGroup.F i) = Uq.F _ _ _ i := quantumGroupEquiv_F R _ i
  have hKe (γ : X) : e (Canon.QuantumGroup.K γ) = Uq.K _ _ _ γ := quantumGroupEquiv_K R _ γ
  show e (Canon.QuantumGroup.tau R x).unop = τ (e x)
  induction x using Canon.QuantumGroup.induction_generators with
  | algebraMap r =>
    rw [Canon.QuantumGroup.tau_algebraMap, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smulₛₗ, h₁', MulOpposite.unop_smul, map_smul,
      MulOpposite.unop_one, map_one]
    rfl
  | E i =>
    rw [Canon.QuantumGroup.tau_E, MulOpposite.unop_op, map_smul, map_mul, hKe, hFe, hEe, hEτ]
    rfl
  | F i =>
    rw [Canon.QuantumGroup.tau_F, MulOpposite.unop_op, map_smul, map_mul,
      Canon.QuantumGroup.Ki_eq, hKe, hFe, hEe, hFτ]
    rfl
  | K γ => rw [Canon.QuantumGroup.tau_K, MulOpposite.unop_op, hKe, hKe, hKτ]
  | mul a b ha hb => rw [map_mul, MulOpposite.unop_mul, map_mul, ha, hb, map_mul, hmul']
  | add a b ha hb => rw [map_add, MulOpposite.unop_add, map_add, ha, hb, map_add, map_add]

end Published3.Links.RootDatum
