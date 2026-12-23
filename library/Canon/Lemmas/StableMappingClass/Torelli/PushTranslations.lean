/-
The level group over the translations.
-/
import Canon.Lemmas.StableMappingClass.Torelli.PushHeisenberg

/-!
# The level group over the translations

An element of the span of the pushes translates by a vector supported on its generators and is a
power of the twist when the vector vanishes.  Hence the elements of the level group fixing the
second top class come from the first handles up to `M`, and every translation of it is realised.

## Main results

* `StableMappingClass.Torelli.levelGroup_fix_and_realise`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer Homology expo form)
open StableMappingClass.Unimodular (isometries topA topB lower inclVec)

variable {m : ℕ} {M : Subgroup (wordStabilizer (m + 2))} [M.Normal]

/-- The powers of a translation translate by the multiples of its vector. -/
theorem Translates.exists_zpow {A : Homology (m + 2) ≃ₗ[ℤ] Homology (m + 2)}
    {r : Homology (m + 1)} {k : ℤ} (h : Translates A r k) (z : ℤ) :
    ∃ k', Translates (A ^ z) (z • r) k' := by
  induction z using Int.induction_on with
  | zero => exact ⟨0, by simp, by simp, fun v => ⟨0, by simp⟩⟩
  | succ z ih =>
    obtain ⟨a, ha⟩ := ih
    rw [zpow_add_one, add_smul, one_smul]
    exact ha.mul h
  | pred z ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h.inv
    rw [zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg]
    exact ha.mul hb

namespace StepData

variable (D : StepData M) (hker : M ≤ (wordAction (m + 2)).ker)
include D

/-- An element of a span translates by a vector supported there and is a power of the twist when
that vector vanishes. -/
theorem translates_pushSpan (F : Finset (Fin (m + 1) ⊕ Fin (m + 1))) {q}
    (hq : q ∈ pushSpan M (F : Set _)) :
    ∃ r k, Translates (quotientAction hker q) r k ∧ r.support ⊆ F ∧
      (r = 0 → q ∈ Subgroup.zpowers (twistVal M)) := by
  induction F using Finset.induction_on generalizing q with
  | empty =>
    rw [pushSpan, Finset.coe_empty, Set.image_empty, insert_empty_eq,
      ← Subgroup.zpowers_eq_closure] at hq
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hq
    refine ⟨0, z * -1, ?_, by simp, fun _ => hq⟩
    rw [map_zpow]
    exact (translates_twistVal hker).zpow z
  | @insert x F hx ih =>
    set S := pushSpan M (F : Set _)
    set b := basisPush M x
    have htS : Subgroup.zpowers (twistVal M) ≤ S :=
      Subgroup.zpowers_le.2 (twistVal_mem_pushSpan _)
    have hb : Commute (twistVal M) b := D.commute_twistVal_pushVal (D.inOrbit_single x)
    have hnorm : b ∈ Subgroup.normalizer (S : Set _) := by
      rw [Subgroup.mem_normalizer_iff_map_conj_eq]
      refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ((Subgroup.closure_le _).2 ?_))
        ((Subgroup.closure_le _).2 ?_)
      · rintro _ (rfl | ⟨y, hy, rfl⟩)
        · show b * twistVal M * b⁻¹ ∈ S
          rw [← hb.eq, mul_inv_cancel_right]
          exact twistVal_mem_pushSpan _
        · show b * basisPush M y * b⁻¹ ∈ S
          simpa using mul_mem (htS (D.commutator_mem x y))
            (basisPush_mem_pushSpan (M := M) hy)
      · rintro _ (rfl | ⟨y, hy, rfl⟩)
        · refine ⟨twistVal M, twistVal_mem_pushSpan _, ?_⟩
          show b * twistVal M * b⁻¹ = twistVal M
          rw [← hb.eq, mul_inv_cancel_right]
        · obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (D.commutator_mem x y)
          refine ⟨twistVal M ^ (-z) * basisPush M y,
            mul_mem (htS (Subgroup.zpow_mem_zpowers _ _)) (basisPush_mem_pushSpan hy), ?_⟩
          show b * (twistVal M ^ (-z) * basisPush M y) * b⁻¹ = basisPush M y
          rw [← mul_assoc, ← (hb.zpow_left (-z)).eq, zpow_neg, hz]
          simp [b, mul_assoc]
    have hle : pushSpan M ((insert x F : Finset _) : Set (Fin (m + 1) ⊕ Fin (m + 1))) ≤
        Subgroup.zpowers b ⊔ S := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | ⟨y, hy, rfl⟩)
      · exact Subgroup.mem_sup_right (twistVal_mem_pushSpan _)
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
        · exact Subgroup.mem_sup_right (basisPush_mem_pushSpan hy)
    have hmem := hle hq
    rw [← SetLike.mem_coe,
      Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.zpowers_le.2 hnorm)] at hmem
    obtain ⟨_, hpz, s, hs, rfl⟩ := Set.mem_mul.1 hmem
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hpz
    obtain ⟨r, k, hr, hsupp, hzero⟩ := ih hs
    have hbz : ∃ k', Translates (quotientAction hker (b ^ z)) (z • Finsupp.single x 1) k' := by
      have h1 : Translates (quotientAction hker b) (Finsupp.single x 1) 0 :=
        D.translates_pushVal hker (D.inOrbit_single x)
      rw [map_zpow]
      exact h1.exists_zpow z
    obtain ⟨k', hk'⟩ := hbz
    obtain ⟨k'', hk''⟩ := hk'.mul hr
    refine ⟨z • Finsupp.single x 1 + r, k'', by rw [map_mul]; exact hk'', ?_, fun h0 => ?_⟩
    · refine Finsupp.support_add.trans (Finset.union_subset ?_
        (hsupp.trans (Finset.subset_insert x F)))
      exact (Finsupp.support_smul.trans Finsupp.support_single_subset).trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x F))
    · have hrx : r x = 0 := Finsupp.notMem_support_iff.1 fun h => hx (hsupp h)
      have hz : z = 0 := by simpa [hrx] using DFunLike.congr_fun h0 x
      subst hz
      rw [zpow_zero, one_mul]
      exact hzero (by simpa using h0)

/-- An element of the span that fixes the second top class is trivial. -/
theorem eq_one_of_fix {q} (hq : q ∈ pushSpan M Set.univ)
    (hfix : quotientAction hker q (topB (m + 1)) = topB (m + 1)) : q = 1 := by
  obtain ⟨r, k, hr, -, hzero⟩ := D.translates_pushSpan hker Finset.univ (q := q)
    (by simpa using hq)
  have h0 : Translates (quotientAction hker q) 0 0 := by
    refine ⟨hr.1, ?_, hr.2.2⟩
    rw [hfix]
    simp
  obtain ⟨rfl, rfl⟩ := hr.unique h0
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hzero rfl)
  exact zpow_twistVal_eq_one hker h0

/-- Every translation is realised in the span. -/
theorem exists_translates (r : Homology (m + 1)) (k : ℤ) :
    ∃ q ∈ pushSpan M Set.univ, quotientAction hker q (topB (m + 1)) =
      topB (m + 1) + k • topA (m + 1) + inclVec (lower (m + 1)) r := by
  have key : ∃ q ∈ pushSpan M Set.univ, ∃ k', Translates (quotientAction hker q) r k' := by
    induction r using Finsupp.induction_linear with
    | zero => exact ⟨1, one_mem _, 0, by simp, by simp, fun v => ⟨0, by simp⟩⟩
    | add u w hu hw =>
      obtain ⟨q, hq, a, ha⟩ := hu
      obtain ⟨q', hq', a', ha'⟩ := hw
      obtain ⟨c, hc⟩ := ha.mul ha'
      exact ⟨q * q', mul_mem hq hq', c, by rw [map_mul]; exact hc⟩
    | single x c =>
      have h1 : Translates (quotientAction hker (basisPush M x)) (Finsupp.single x 1) 0 :=
        D.translates_pushVal hker (D.inOrbit_single x)
      refine ⟨basisPush M x ^ c,
        Subgroup.zpow_mem _ (basisPush_mem_pushSpan (Set.mem_univ x)) c, ?_⟩
      rw [map_zpow, ← Finsupp.smul_single_one]
      exact h1.exists_zpow c
  obtain ⟨q, hq, k', hk'⟩ := key
  obtain ⟨hTa, hTb, -⟩ := (translates_twistVal (M := M) hker).zpow (k' - k)
  refine ⟨q * twistVal M ^ (k' - k), mul_mem hq (Subgroup.zpow_mem _ (twistVal_mem_pushSpan _) _),
    ?_⟩
  rw [map_mul, map_zpow, LinearEquiv.mul_apply, hTb, map_zero, add_zero, map_add, map_zsmul,
    hk'.1, hk'.2.1]
  module

end StepData

/-- **The level group over the translations.** -/
theorem levelGroup_fix_and_realise (D : StepData M) (hker : M ≤ (wordAction (m + 2)).ker) :
    (∀ l ∈ levelGroup M, wordAction (m + 2) l (topB (m + 1)) = topB (m + 1) →
      l ∈ (wordExt (m + 1)).range ⊔ M) ∧
    ∀ (k : ℤ) (r : Homology (m + 1)), ∃ l ∈ levelGroup M,
      wordAction (m + 2) l (topB (m + 1)) =
        topB (m + 1) + k • topA (m + 1) + inclVec (lower (m + 1)) r := by
  set S := pushSpan M Set.univ
  set π := QuotientGroup.mk' M
  have hnorm : (lowHom M).range ≤ Subgroup.normalizer (S : Set _) := by
    rintro _ ⟨γ, rfl⟩
    exact D.lowHom_mem_normalizer γ
  have hpush : QuotientGroup.mk (push (m + 2) m) ∈ S := by
    rw [← D.pushVal_last.1, ← (basisPush_eq ⟨m, Nat.lt_succ_self m⟩).1]
    exact basisPush_mem_pushSpan trivial
  constructor
  · intro l hl hfix
    have hle : levelGroup M ≤ ((lowHom M).range ⊔ S).comap π := by
      refine sup_le (sup_le ?_ ((Subgroup.closure_le _).2 ?_)) fun x hx => ?_
      · rintro _ ⟨γ, rfl⟩
        exact Subgroup.mem_sup_left (show _ ∈ (lowHom M).range from ⟨γ, rfl⟩)
      · rintro _ (rfl | ⟨k, hk, rfl⟩)
        · exact Subgroup.mem_sup_right (twistVal_mem_pushSpan _)
        · obtain rfl : k = m := by omega
          exact Subgroup.mem_sup_right hpush
      · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
        exact one_mem _
    have hmem := hle hl
    rw [Subgroup.mem_comap, ← SetLike.mem_coe,
      Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at hmem
    obtain ⟨_, ⟨γ, rfl⟩, q, hq, he⟩ := Set.mem_mul.1 hmem
    have hγ : (wordAction (m + 2) (wordExt (m + 1) γ)) (topB (m + 1)) = topB (m + 1) :=
      (homAction_wordExt_top γ).2
    have hq1 : q = 1 := by
      refine D.eq_one_of_fix hker hq ?_
      have e : wordAction (m + 2) l =
          wordAction (m + 2) (wordExt (m + 1) γ) * quotientAction hker q := by
        have := congrArg (quotientAction hker) he.symm
        rw [map_mul] at this
        exact this
      rw [e, LinearEquiv.mul_apply] at hfix
      exact (wordAction (m + 2) (wordExt (m + 1) γ)).injective (hfix.trans hγ.symm)
    subst hq1
    rw [mul_one] at he
    have hd : (wordExt (m + 1) γ)⁻¹ * l ∈ M := QuotientGroup.eq.1 he
    simpa using mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩ :
      wordExt (m + 1) γ ∈ (wordExt (m + 1)).range ⊔ M) (Subgroup.mem_sup_right hd)
  · intro k r
    have hle : S ≤ (levelGroup M).map π := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact ⟨_, levelA_mem_levelGroup, rfl⟩
      · obtain ⟨γ, hγ⟩ := D.inOrbit_single x
        rw [basisPush, ← hγ, D.pushVal_apply]
        exact ⟨_, mul_mem (mul_mem (wordExt_mem_levelGroup γ) (push_mem_levelGroup rfl))
          (inv_mem (wordExt_mem_levelGroup γ)), by simp [π, lowHom]⟩
    obtain ⟨q, hq, hqb⟩ := D.exists_translates hker r k
    obtain ⟨l, hl, rfl⟩ := hle hq
    exact ⟨l, hl, hqb⟩

end StableMappingClass.Torelli
