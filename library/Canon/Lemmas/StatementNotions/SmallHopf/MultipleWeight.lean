/-
The braiding with weights that are multiples of the order of the root of unity.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergClassical
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.Monodromy
import Canon.Lemmas.TensorCat.HomTensor

/-!
# The braiding with multiples of the order of `q`

Let `q` be a root of unity of order `ℓ`.  If the R-matrices on the objects of `Rep_q(G)` are the
actions of one element `R` of the small quantum group, then the form `q^B` of the braiding is one
between the weights `ℓ x` and all weights.  For dominant `x` there is a highest weight vector of
weight `ℓ x` that the small quantum group fixes, so `R` fixes its tensor product with a highest
weight vector of weight `y`, on which the R-matrix is the inverse of `q^B (ℓ x, y)`.

## Main results

* `Supplements.SmallHopf.exists_mem_smallInvariants`: vectors that the small quantum group fixes.
* `Supplements.SmallHopf.bicharacter_nsmul_left_of_forall_map_eq`: the values of `q^B`.
-/

open TensorProduct QuantumGroup ChainFactorization Checks.TwistValue
open StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- For every dominant weight `x` the small quantum group fixes a nonzero vector of weight `ℓ x` of
some object of finite rank. -/
theorem exists_mem_smallInvariants (hq : G.IsFrobeniusOrder q) {x : Λ}
    (hx : ∀ i, 0 ≤ G.coroot i x) : ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V), v ≠ 0 ∧
      v ∈ V.obj.weight (orderOf q • x) ∧ v ∈ V.obj.smallInvariants := by
  have hμ (μ : Λ →+ ℤ) : μ (orderOf q • x) = orderOf q * μ x := by rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨V, v, hv0, hv, hE, hirr⟩ := exists_irreducible (G := G) q (x := orderOf q • x)
    fun i => by
      rw [hμ]
      exact mul_nonneg (Nat.cast_nonneg _) (hx i)
  have := V.property.1
  have hV := RestrictedUq.killsSmall_of_irreducible (x := fun i => G.coroot i x) G.isFiniteType
    hq.one_lt hq.odd hq.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q) (fun i j h => hq.serreExp_le h)
    hirr ((funext fun i => (hμ (G.coroot i)).symm :
      ((orderOf q : ℤ) • fun i => G.coroot i x) = fun i => G.coroot i (orderOf q • x)) ▸
        weight_le_weightSpace V.obj _ hv) hv0 fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, hE i r hr]
  refine ⟨V, v, hv0, hv, V.obj.mem_smallInvariants.2 ⟨fun i => hE i 1 one_ne_zero, fun i => ?_,
    fun μ => ?_⟩⟩
  · rw [← RestrictedUq.ofRootLattice_F]
    exact LinearMap.congr_fun (hV.map_F_one i) v
  · rw [V.obj.K_apply μ _ v hv, hμ, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
      Units.val_one, one_smul]

/-- Every weight is a difference of dominant ones. -/
private theorem exists_dominant_add (G : ReductiveDatum I Λ) (x : Λ) :
    ∃ z : Λ, (∀ i, 0 ≤ G.coroot i z) ∧ ∀ i, 0 ≤ G.coroot i (x + z) := by
  let m := ∑ i, (G.coroot i x).natAbs
  have hm (i : I) : (G.coroot i x).natAbs ≤ m :=
    Finset.single_le_sum (f := fun i => (G.coroot i x).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hz (i : I) : G.coroot i (m • ∑ i, G.cartan.twoRho i • G.root i) = 2 * m := by
    rw [map_nsmul, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul, mul_comm]
  refine ⟨m • ∑ i, G.cartan.twoRho i • G.root i, fun i => ?_, fun i => ?_⟩
  · rw [hz]
    positivity
  · have := hm i
    rw [map_add, hz]
    omega

/-- An element of the tensor square acts on the tensor product of an invariant vector with another
vector through its second leg. -/
theorem pairRep_tmul_of_mem_smallInvariants (X : SmallHopf G q ⊗[ℂ] SmallHopf G q)
    {V W : FreeLusztigRep G ℂ q} {v : V.obj.V} (hv : v ∈ V.obj.smallInvariants) (w : W.obj.V) :
    pairRep (rep V) (rep W) X (v ⊗ₜ[ℂ] w) =
      v ⊗ₜ[ℂ] rep W (Hopf.counitLeft ℂ (SmallHopf G q) X) w := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, tmul_add]
  | tmul a b =>
    rw [Hopf.counitLeft_tmul, map_smul, LinearMap.smul_apply, tmul_smul, smul_tmul',
      ← rep_apply_of_mem_smallInvariants hv]
    rfl

/-- **The braiding with weights that are multiples of `ℓ`** is trivial when the R-matrices come from
the small quantum group. -/
theorem bicharacter_nsmul_left_of_forall_map_eq [hq : Fact (G.IsFrobeniusOrder q)]
    {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) (x y : Λ) :
    D.bicharacter (orderOf q • x) y = 1 := by
  have hb := isBraidingForm_bicharacter D
  -- dominant weights
  have key {x y : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) (hy : ∀ i, 0 ≤ G.coroot i y) :
      D.bicharacter (orderOf q • x) y = 1 := by
    obtain ⟨V, v, hv0, hv, hvS⟩ := exists_mem_smallInvariants hq.1 hx
    obtain ⟨W, w, hw0, hw, hE, -⟩ := exists_irreducible q hy
    have h1 := (pairRep_tmul_of_mem_smallInvariants R hvS w).symm.trans
      ((LinearMap.congr_fun (hR V W) _).trans (rMatrix_tmul_of_forall_E_eq_zero D V W hv hw hE))
    rw [(isUniversalRMatrix hR).counitLeft_eq_one, map_one, Module.End.one_apply] at h1
    exact inv_eq_one.1 (Units.ext (smul_left_injective ℂ
      (TensorCat.tmul_ne_zero_of_ne_zero hv0 hw0) (h1.symm.trans (one_smul ℂ _).symm)))
  obtain ⟨x', hx', hxx'⟩ := exists_dominant_add G x
  obtain ⟨y', hy', hyy'⟩ := exists_dominant_add G y
  have h (z : Λ) (hz : ∀ i, 0 ≤ G.coroot i z) : D.bicharacter (orderOf q • z) y = 1 := by
    have h1 := key hz hyy'
    rwa [hb.add_right, key hz hy', mul_one] at h1
  have h1 := h _ hxx'
  rwa [smul_add, hb.add_left, h _ hx', mul_one] at h1

end Supplements.SmallHopf
