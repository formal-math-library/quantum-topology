import Canon.Lemmas.RootSystem.LongestReflection
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The Weyl group is transitive on the bases of a root pairing

Let `b` and `b'` be two bases of a finite reduced crystallographic root pairing.  Among the
elements `w` of the Weyl group take one for which the heights, with respect to `b`, of the images
of the positive roots of `b'` have the greatest sum.  Then `w` carries the positive roots of `b'`
onto those of `b`, hence the simple roots of `b'` onto those of `b`.  So the Cartan matrix does not
depend on the base, up to the numbering of its rows and columns.

## Main results

* `RootPairing.Base.exists_isPos_smul_iff`: positive roots go to positive roots.
* `RootPairing.Base.exists_smul_mem_support_iff`: simple roots go to simple roots.
* `RootPairing.Base.exists_equiv_cartanMatrix`: the Cartan matrices of two bases.
-/

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- An isomorphism of root pairings preserves the pairings of roots with coroots. -/
theorem Hom.pairing_indexEquiv {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (f : Hom P Q) (i j : ι) :
    Q.pairing (f.indexEquiv i) (f.indexEquiv j) = P.pairing i j := by
  have h := LinearMap.congr_fun
    (Hom.weight_coweight_transpose_apply P Q (Q.coroot (f.indexEquiv j)) f) (P.root i)
  rw [Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply, LinearMap.dualMap_apply,
    Hom.root_weightMap_apply] at h
  exact h

namespace Base

variable [CharZero R] [IsDomain R] [P.IsCrystallographic] [Finite ι]

/-- The simple roots are the positive roots that are not the sum of two positive roots. -/
theorem mem_support_iff_forall_root_ne_add (b : P.Base) (i : ι) :
    i ∈ b.support ↔ b.IsPos i ∧
      ∀ j k, b.IsPos j → b.IsPos k → P.root i ≠ P.root j + P.root k := by
  refine ⟨fun hi => ⟨b.isPos_of_mem_support hi, fun j k hj hk h => ?_⟩, fun ⟨hi, h⟩ => ?_⟩
  · have h' := b.height_add h
    rw [height_one_of_mem_support hi] at h'
    rw [isPos_iff] at hj hk
    omega
  · obtain ⟨j, hj, hij⟩ := hi.exists_mem_support_pos_pairingIn
    rw [P.zero_lt_pairingIn_iff'] at hij
    rcases eq_or_ne i j with rfl | hne
    · exact hj
    obtain ⟨k, hk⟩ := P.root_sub_root_mem_of_pairingIn_pos hij hne
    refine (h k j (b.isPos_iff'.2 ?_) (b.isPos_of_mem_support hj) (by rw [hk, sub_add_cancel])).elim
    rw [b.height_sub hk, height_one_of_mem_support hj]
    rw [isPos_iff] at hi
    omega

variable [P.IsReduced]

/-- An element of the Weyl group carries the positive roots of one base onto those of another. -/
theorem exists_isPos_smul_iff (b b' : P.Base) :
    ∃ w : P.weylGroup, ∀ i, b.IsPos (w • i) ↔ b'.IsPos i := by
  classical
  have := Fintype.ofFinite ι
  let N : (ι ≃ ι) → ℤ := fun e => ∑ j with b'.IsPos j, b.height (e j)
  obtain ⟨-, ⟨w, rfl⟩, hmax⟩ := Set.exists_max_image (Set.range P.weylGroupToPerm) N
    (Set.toFinite _) ⟨_, 1, rfl⟩
  have hw (i : ι) (hi : b'.IsPos i) : b.IsPos (w • i) := by
    have hroot (j : ι) : P.root ((w.1 : P.Aut).indexEquiv (P.reflectionPerm i j)) =
        P.root (w.1.indexEquiv j) + (-P.pairingIn ℤ j i) • P.root (w.1.indexEquiv i) := by
      simp only [Equiv.root_indexEquiv_eq_smul]
      rw [root_reflectionPerm, reflection_apply_root' ℤ, smul_sub, neg_smul, ← sub_eq_add_neg]
      congr 1
      exact map_zsmul (DistribSMul.toAddMonoidHom M w.1) _ _
    have hN : N (P.weylGroupToPerm (w * weylGroup.ofIdx P i)) = N (P.weylGroupToPerm w) -
        (∑ j with b'.IsPos j, P.pairingIn ℤ j i) * b.height (w.1.indexEquiv i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := b.height_add_zsmul (hroot j)
      rw [smul_eq_mul, neg_mul, ← sub_eq_add_neg] at h
      exact h
    have h := hmax _ ⟨w * weylGroup.ofIdx P i, rfl⟩
    rw [hN, sub_le_self_iff, mul_nonneg_iff_of_pos_left hi.sum_pairingIn_pos] at h
    exact b.isPos_iff'.2 h
  refine ⟨w, fun i => ⟨fun h => ?_, hw i⟩⟩
  by_contra hi
  let := P.indexNeg
  have h' := hw _ ((IsPos.neg_iff_not b' i).2 hi)
  have hneg : w • (-i) = -(w • i) := P.root.injective <| by
    change P.root (P.weylGroupToPerm w (P.reflectionPerm i i)) =
      P.root (P.reflectionPerm (P.weylGroupToPerm w i) (P.weylGroupToPerm w i))
    rw [root_reflectionPerm, reflection_apply_self, ← weylGroup_apply_root, root_reflectionPerm,
      reflection_apply_self, smul_neg, weylGroup_apply_root]
  rw [hneg, IsPos.neg_iff_not] at h'
  exact h' h

/-- An element of the Weyl group carries the simple roots of one base onto those of another. -/
theorem exists_smul_mem_support_iff (b b' : P.Base) :
    ∃ w : P.weylGroup, ∀ i, w • i ∈ b.support ↔ i ∈ b'.support := by
  obtain ⟨w, hw⟩ := b.exists_isPos_smul_iff b'
  refine ⟨w, fun i => ?_⟩
  have hadd (j k : ι) : P.root (w • i) = P.root (w • j) + P.root (w • k) ↔
      P.root i = P.root j + P.root k := by
    change P.root (P.weylGroupToPerm w i) = P.root (P.weylGroupToPerm w j) +
      P.root (P.weylGroupToPerm w k) ↔ _
    rw [← weylGroup_apply_root, ← weylGroup_apply_root, ← weylGroup_apply_root, ← smul_add,
      smul_left_cancel_iff]
  simp only [mem_support_iff_forall_root_ne_add, hw]
  refine and_congr_right fun _ => ⟨fun h j k hj hk => ?_, fun h j k hj hk => ?_⟩
  · exact fun e => h _ _ ((hw j).2 hj) ((hw k).2 hk) ((hadd j k).2 e)
  · rw [← smul_inv_smul w j, ← smul_inv_smul w k, Ne, hadd]
    exact h _ _ ((hw _).1 (by rwa [smul_inv_smul])) ((hw _).1 (by rwa [smul_inv_smul]))

/-- **The Cartan matrix does not depend on the base**, up to the numbering of the simple roots. -/
theorem exists_equiv_cartanMatrix (b b' : P.Base) :
    ∃ e : b'.support ≃ b.support, ∀ i j, b.cartanMatrix (e i) (e j) = b'.cartanMatrix i j := by
  obtain ⟨w, hw⟩ := b.exists_smul_mem_support_iff b'
  refine ⟨(MulAction.toPerm w).subtypeEquiv fun i => (hw i).symm, fun i j => ?_⟩
  apply FaithfulSMul.algebraMap_injective ℤ R
  exact (P.algebraMap_pairingIn ℤ _ _).trans <|
    (Hom.pairing_indexEquiv w.1.toHom i.1 j.1).trans (P.algebraMap_pairingIn ℤ _ _).symm

end Base

end RootPairing
