/-
The coevaluation of an object of `Rep_q(G)` with its dual on the left.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.StatementNotions.SmallHopf.AntipodeSquare
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.RankOne
import Canon.Lemmas.StatementNotions.SmallHopf.WeightIdempotent

/-!
# The coevaluation on the other side

If the square of the antipode of the small quantum group is the conjugation by `K_μ`, then the
element of `V* ⊗ V` of the action of `K_(-μ)` is the value of a morphism of `Rep_q(G)`.

## Main results

* `StatementNotions.SmallHopf.exists_coevaluation`: the morphism.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model (coevaluation_one dualObj dualPairing)

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- The element `E_i` acts on some object. -/
theorem exists_rep_E_ne_zero (i : I) : ∃ L : FreeLusztigRep G ℂ q, rep L (E G q i) ≠ 0 := by
  have hx (i : I) := G.coroot_sum_twoRho_smul_root i
  obtain ⟨L, v, hv0, hv, -, -⟩ := exists_irreducible (G := G) q fun i => (hx i).symm ▸ zero_le_two
  refine ⟨L, fun h => ?_⟩
  have h1 := congrArg (fun a => rep L a v) (smul_E_mul_F_sub (G := G) (q := q) i)
  simp only [map_smul, map_sub, map_mul, h, zero_mul, mul_zero, sub_zero, smul_zero,
    LinearMap.zero_apply, LinearMap.sub_apply, rep_K_apply L _ hv] at h1
  rw [← sub_smul, eq_comm, smul_eq_zero_iff_left hv0] at h1
  have h2 : G.latticeDatum.root i (∑ j, G.cartan.twoRho j • G.root j) = G.cartan.d i * 2 := by
    rw [← hx i]
    rfl
  refine pow_d_sub_ne_zero (G := G) (i := i) (n := 2) (q := q) (fun h => ?_) ?_
  · have h3 := (Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h)
    have h4 := hq.1.odd
    have h5 := hq.1.one_lt
    rcases h3 with h3 | h3
    · omega
    · rw [h3] at h4
      exact absurd h4 (by decide)
  · rwa [AddMonoidHom.neg_apply, h2, ← mul_neg, zpow_mul, zpow_mul, zpow_natCast] at h1

/-- Two elements `K_μ` whose conjugation is the square of the antipode act alike on the roots. -/
theorem zpow_root_eq {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ)) (i : I) :
    q ^ μ (G.root i) = q ^ G.twoRhoCoweight (G.root i) := by
  obtain ⟨L, hL⟩ := exists_rep_E_ne_zero (G := G) (q := q) i
  have h (ν : Λ →+ ℤ) : rep L (K G q ν * E G q i * K G q (-ν)) =
      ((q ^ ν (G.root i) : ℂˣ) : ℂ) • rep L (E G q i) := by
    rw [K_mul_E, map_mul, map_smul, map_mul, smul_mul_assoc, mul_assoc, ← map_mul, K_mul_K_neg,
      map_one, mul_one]
  have h1 := congrArg (rep L) (hμ (E G q i))
  rw [antipode_antipode, h, h] at h1
  exact Units.ext (smul_left_injective ℂ hL h1.symm)

omit hq in
/-- The element of `M* ⊗ N` of a map from the double dual of `M` to `N`. -/
theorem dualTensorHom_lTensor_coevaluation {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [AddCommGroup N] [Module k N]
    (f : Module.Dual k (Module.Dual k M) →ₗ[k] N) :
    dualTensorHom k M N (f.lTensor _ (coevaluation k (Module.Dual k M) 1)) =
      f ∘ₗ Module.Dual.eval k M := by
  refine LinearMap.ext fun v => ?_
  rw [coevaluation_apply_one, map_sum, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
    ← (Module.Basis.ofVectorSpace k (Module.Dual k M)).sum_dual_apply_smul_coord
      (Module.Dual.eval k M v), map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **The coevaluation on the other side.** -/
theorem exists_coevaluation {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    (V : FreeLusztigRep G ℂ q) : ∃ ω : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ dualObj V ⊗ V,
      dualTensorHom ℂ V.obj.V V.obj.V (ω.hom.1 (1 : ℂ)) = rep V (K G q (-μ)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let c (x : Λ) : ℂ := (q ^ (G.twoRhoCoweight - μ) x : ℂˣ)
  have hc (x : Λ) (i : I) : c (x + G.root i) = c x := by
    simp only [c, map_add, zpow_add, AddMonoidHom.sub_apply (x := G.root i), zpow_sub,
      zpow_root_eq hμ i, mul_inv_cancel, mul_one]
  let s : V ⟶ V := ObjectProperty.homMk
    ⟨V.obj.scale c, V.obj.scale_comp_rho hc, fun x v hv => V.obj.scale_mem c hv⟩
  let p := FreeLusztigRep.pivotalIso (k := ℂ) (q := q) (0 : Λ →+ ZMod 2) (fun _ => rfl) V
  let f : dualObj (dualObj V) ⟶ V := p.inv ≫ s
  have hf (x : Λ) (v : V.obj.V) (hv : v ∈ V.obj.weight x) :
      f.hom.1 (Module.Dual.eval ℂ V.obj.V v) = ((q ^ (-μ) x : ℂˣ) : ℂ) • v := by
    let r : Module.Dual ℂ (Module.Dual ℂ V.obj.V) →ₗ[ℂ] V.obj.V := p.inv.hom.1
    have h1 : V.obj.pivot 0 v = ((q ^ G.twoRhoCoweight x : ℂˣ) : ℂ) • v := by
      rw [V.obj.pivot_apply_of_mem 0 hv, ReductiveDatum.pivotUnit, weightSign,
        AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, one_mul]
    have h2 : r (Module.Dual.eval ℂ V.obj.V (V.obj.pivot 0 v)) = v :=
      congrArg (fun f : V ⟶ V => f.hom.1 v) p.hom_inv_id
    rw [h1, map_smul, map_smul, ← eq_inv_smul_iff₀ (Units.ne_zero _)] at h2
    refine (congrArg (V.obj.scale c) h2).trans ?_
    rw [map_smul, V.obj.scale_apply_of_mem c hv, smul_smul, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul, ← zpow_neg, ← zpow_add, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply,
      sub_eq_add_neg, neg_add_cancel_left]
  let _ : ExactPairing (dualObj V) (dualObj (dualObj V)) := dualPairing (dualObj V)
  refine ⟨η_ (dualObj V) (dualObj (dualObj V)) ≫ dualObj V ◁ f, ?_⟩
  refine (congrArg (fun t => dualTensorHom ℂ V.obj.V V.obj.V (f.hom.1.lTensor _ t))
    (coevaluation_one (dualObj V))).trans ?_
  refine (dualTensorHom_lTensor_coevaluation f.hom.1).trans (V.obj.linearMap_ext fun x v hv => ?_)
  exact (hf x v hv).trans (rep_K_apply V (-μ) hv).symm

end StatementNotions.SmallHopf

end
