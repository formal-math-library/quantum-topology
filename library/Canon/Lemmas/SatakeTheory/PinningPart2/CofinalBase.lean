/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Saturation
import Mathlib.Algebra.Order.Field.Basic

/-!
# Minimal dominant coweights and sums of quasi-minuscule ones

For a based root pairing over `ℤ`, every dominant coweight lies above a minimal one, and a
minimal non-zero dominant sum of coroots is a coroot.  Adding sums of the latter to any coweight
gives an upper bound for a given finite subset of its class modulo coroots.

## Main results

* `RootPairing.Base.mem_corootCone_of_isDominant`: a dominant member of the coroot lattice is a
  non-negative combination of simple coroots.
* `RootPairing.Base.exists_minimal_sub_mem`: minimal dominant coweights below a given one.
* `RootPairing.Base.exists_eq_coroot_of_quasiMinimal`: the quasi-minuscule coweights are coroots.
* `RootPairing.Base.exists_list_sum_sub_mem`: their sums are cofinal.
-/

open Module (IsReflexive)

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- Membership in the cone of coroots, with integral coordinates. -/
theorem mem_corootCone_iff_int {v : N} :
    v ∈ b.corootCone ↔
      ∃ c : b.support → ℤ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • P.coroot i = v := by
  rw [b.mem_corootCone_iff]
  refine ⟨fun ⟨c, hc⟩ => ⟨fun i => c i, fun i => Int.natCast_nonneg _, by simpa using hc⟩,
    fun ⟨c, hc0, hc⟩ => ⟨fun i => (c i).toNat, ?_⟩⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, Int.toNat_of_nonneg (hc0 i)]

/-- A member of the coroot lattice has integral coordinates. -/
theorem exists_sum_zsmul_eq {x : N} (hx : x ∈ AddSubgroup.closure (P.coroot '' b.support)) :
    ∃ c : b.support → ℤ, ∑ i, c i • P.coroot i = x := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Fintype.mem_span_image_iff_exists_fun] at hx
  exact hx

/-- Coordinates with respect to the simple coroots are unique. -/
theorem eq_of_sum_zsmul_eq {c d : b.support → ℤ}
    (h : ∑ i, c i • P.coroot i = ∑ i, d i • P.coroot i) : c = d := by
  funext i
  have h0 : ∑ l, (c l - d l) • P.coroot l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndepOn_coroot _ h0 i)

variable [Finite ι]

/-- A simple root pairs non-positively with each term of a non-negative combination of the other
simple coroots. -/
theorem mul_pairing_nonpos {c : b.support → ℤ} (hc : ∀ i, 0 ≤ c i) {j : b.support}
    (hj : c j = 0) (i : b.support) : c i * P.pairing j i ≤ 0 := by
  rcases eq_or_ne i j with rfl | hne
  · simp [hj]
  · have := b.pairingIn_le_zero_of_ne (Subtype.coe_injective.ne hne.symm) j.2 i.2
    rw [← P.algebraMap_pairingIn ℤ, Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i) this

omit [Finite ι] in
/-- The value of a simple root on a combination of simple coroots. -/
theorem root'_sum_zsmul (c : b.support → ℤ) (j : b.support) :
    P.root' j (∑ i, c i • P.coroot i) = ∑ i, c i * P.pairing j i := by
  simp [map_sum]

/-- A simple root is non-positive on a non-negative combination of the other simple coroots. -/
theorem root'_sum_zsmul_nonpos {c : b.support → ℤ} (hc : ∀ i, 0 ≤ c i) {j : b.support}
    (hj : c j = 0) : P.root' j (∑ i, c i • P.coroot i) ≤ 0 := by
  rw [b.root'_sum_zsmul]
  exact Finset.sum_nonpos fun i _ => b.mul_pairing_nonpos hc hj i

variable [P.IsReduced]

/-- A combination of all simple coroots with positive coefficients on which every simple root is
`2`: the sum of the positive coroots. -/
theorem exists_pos_sum_root'_eq_two :
    ∃ d : b.support → ℤ, (∀ i, 0 < d i) ∧
      ∀ j : b.support, P.root' j (∑ i, d i • P.coroot i) = 2 := by
  obtain ⟨d, hd0, hd⟩ := b.mem_corootCone_iff_int.1
    (finsum_mem_induction (s := {k | b.IsPos k}) (f := P.coroot) (· ∈ b.corootCone)
      (zero_mem _) (fun _ _ => add_mem) fun _ => b.coroot_mem_corootCone_of_isPos)
  have h2 : ∀ j : b.support, P.root' j (∑ i, d i • P.coroot i) = 2 := fun j => by
    rw [hd]; exact b.root'_finsum_coroot_isPos j.2
  refine ⟨d, fun i => (hd0 i).lt_of_ne fun h => ?_, h2⟩
  have := b.root'_sum_zsmul_nonpos hd0 h.symm
  rw [h2] at this
  omega

/-- **A dominant member of the coroot lattice is a non-negative combination of simple coroots.** -/
theorem mem_corootCone_of_isDominant {x : N} (hdom : b.IsDominantCoweight x)
    (hx : x ∈ AddSubgroup.closure (P.coroot '' b.support)) : x ∈ b.corootCone := by
  obtain ⟨c, rfl⟩ := b.exists_sum_zsmul_eq hx
  refine b.mem_corootCone_iff_int.2 ⟨c, ?_, rfl⟩
  by_contra! hneg
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨d, hd0, hd⟩ := b.exists_pos_sum_root'_eq_two
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun l => (c l : ℚ) / d l)
    ⟨i, Finset.mem_univ _⟩
  have hd' : ∀ l, (0 : ℚ) < d l := fun l => by exact_mod_cast hd0 l
  have hle : ∀ l, c j * d l ≤ c l * d j := fun l => by
    have := (div_le_div_iff₀ (hd' j) (hd' l)).1 (hj l (Finset.mem_univ _))
    exact_mod_cast this
  have hcj : c j < 0 := by
    by_contra! h
    have h1 : c i * d j < 0 := mul_neg_of_neg_of_pos hi (hd0 j)
    have h2 : 0 ≤ c j * d i := mul_nonneg h (hd0 i).le
    linarith [hle i]
  have h := b.root'_sum_zsmul_nonpos (c := fun l => d j * c l - c j * d l)
    (fun l => by linarith [hle l, mul_comm (c l) (d j)]) (j := j) (by ring)
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, map_sub, map_zsmul,
    hd, smul_eq_mul] at h
  have h1 : 0 ≤ d j * P.root' j (∑ l, c l • P.coroot l) :=
    mul_nonneg (hd0 j).le (hdom j j.2)
  linarith

/-- Below a dominant coweight with a property lies a minimal one. -/
theorem exists_minimal_sub_mem (p : N → Prop) {μ : N} (hp : p μ)
    (hμ : b.IsDominantCoweight μ) :
    ∃ μ₀, p μ₀ ∧ b.IsDominantCoweight μ₀ ∧ μ - μ₀ ∈ b.corootCone ∧
      ∀ x, p x → b.IsDominantCoweight x → μ₀ - x ∈ b.corootCone → x = μ₀ := by
  set S : N → Set N := fun ν =>
    {x | p x ∧ b.IsDominantCoweight x ∧ ν - x ∈ b.corootCone}
  have hfin : ∀ ν, (S ν).Finite := fun ν => (b.finite_saturation ν).subset
    fun x hx => b.mem_saturation_of_isDominant hx.2.1 hx.2.2
  induction hn : (S μ).ncard using Nat.strongRecOn generalizing μ with
  | ind n ih =>
    by_cases h : ∀ x, p x → b.IsDominantCoweight x → μ - x ∈ b.corootCone → x = μ
    · exact ⟨μ, hp, hμ, by simp, h⟩
    push Not at h
    obtain ⟨x, hxp, hx, hle, hne⟩ := h
    have hlt : S x ⊂ S μ := by
      refine ⟨fun y hy => ⟨hy.1, hy.2.1, by simpa using add_mem hle hy.2.2⟩, fun hsub => ?_⟩
      have hx' : x - μ ∈ b.corootCone := (hsub ⟨hp, hμ, by simp⟩).2.2
      exact hne (sub_eq_zero.1
        (b.eq_zero_of_mem_corootCone hle (by rwa [neg_sub]))).symm
    obtain ⟨μ₀, h1, h2, h3, h4⟩ :=
      ih _ (hn ▸ Set.ncard_lt_ncard hlt (hfin μ)) hxp hx rfl
    exact ⟨μ₀, h1, h2, by simpa using add_mem hle h3, h4⟩

/-- **A quasi-minuscule coweight is a coroot.** -/
theorem exists_eq_coroot_of_quasiMinimal {θ : N} (h0 : θ ≠ 0)
    (hθ : b.IsDominantCoweight θ) (hcone : θ ∈ b.corootCone)
    (hmin : ∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ) :
    ∃ k, b.IsPos k ∧ P.coroot k = θ := by
  obtain ⟨k, hk, -, hd, hle⟩ := b.exists_isPos_add_coroot_isDominant hθ
    (x := 0) (fun i _ => (map_zero (P.root' i)).ge) (by simpa using hcone) (Ne.symm h0)
  rw [zero_add] at hd hle
  exact ⟨k, hk, (hmin _ hd hle).resolve_left (P.flip.ne_zero k)⟩

/-- Every simple coroot lies below a quasi-minuscule coweight. -/
theorem exists_quasiMinimal_sub_coroot_mem (j : b.support) :
    ∃ θ, θ ≠ 0 ∧ b.IsDominantCoweight θ ∧ θ ∈ b.corootCone ∧
      (∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ) ∧
      θ - P.coroot j ∈ b.corootCone := by
  classical
  have : IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  set Cov : b.support → Prop := fun i => ∃ θ, θ ≠ 0 ∧ b.IsDominantCoweight θ ∧
    θ ∈ b.corootCone ∧
    (∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ) ∧
    θ - P.coroot i ∈ b.corootCone
  by_contra hj
  change ¬ Cov j at hj
  have hcov : ∀ {e : b.support → ℤ} {θ : N}, θ ≠ 0 → b.IsDominantCoweight θ →
      (∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ) →
      (∀ i, 0 ≤ e i) → ∑ i, e i • P.coroot i = θ → ∀ i, 0 < e i → Cov i := by
    intro e θ h0 hd hmin he0 he i hi
    refine ⟨θ, h0, hd, b.mem_corootCone_iff_int.2 ⟨e, he0, he⟩, hmin,
      b.mem_corootCone_iff_int.2 ⟨e - Pi.single i 1, fun l => ?_, ?_⟩⟩
    · rcases eq_or_ne l i with rfl | hl
      · simp; omega
      · simpa [Pi.single_eq_of_ne hl] using he0 l
    · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, he, Pi.single_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨d, hd0, hd⟩ := b.exists_pos_sum_root'_eq_two
  set c : b.support → ℤ := fun i => if Cov i then 0 else d i with hc
  set y : N := ∑ i, c i • P.coroot i with hy
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hc]; split_ifs; exacts [le_rfl, (hd0 i).le]
  have hyne : y ≠ 0 := fun h => by
    have := congrFun (b.eq_of_sum_zsmul_eq (c := c) (d := 0) (by rw [← hy, h]; simp)) j
    simp only [hc, if_neg hj, Pi.zero_apply] at this
    exact (hd0 j).ne' this
  have hdom : b.IsDominantCoweight y := by
    intro i hi
    by_cases hci : Cov ⟨i, hi⟩
    · have heq : P.root' i y = 0 := by
        rw [hy, b.root'_sum_zsmul c ⟨i, hi⟩]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : Cov l
        · simp [hc, hl]
        obtain ⟨θ, h0, hθ, hcone, hmin, hiθ⟩ := hci
        obtain ⟨e, he0, he⟩ := b.mem_corootCone_iff_int.1 hcone
        obtain ⟨e', he'0, he'⟩ := b.mem_corootCone_iff_int.1 hiθ
        have hei : 0 < e ⟨i, hi⟩ := by
          have := congrFun (b.eq_of_sum_zsmul_eq (c := e' + Pi.single ⟨i, hi⟩ 1) (d := e) (by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, he', he, Pi.single_apply,
              ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
              sub_add_cancel]))
            ⟨i, hi⟩
          simp only [Pi.add_apply, Pi.single_eq_same] at this
          linarith [he'0 ⟨i, hi⟩]
        have hel : e l = 0 :=
          le_antisymm (not_lt.1 fun h => hl (hcov h0 hθ hmin he0 he l h)) (he0 l)
        have hsum : ∑ m, e m * P.pairing l m = 0 := by
          refine le_antisymm (Finset.sum_nonpos fun m _ => b.mul_pairing_nonpos he0 hel m) ?_
          rw [← b.root'_sum_zsmul, he]
          exact hθ l l.2
        have := (Finset.sum_eq_zero_iff_of_nonpos
          fun m _ => b.mul_pairing_nonpos he0 hel m).1 hsum ⟨i, hi⟩ (Finset.mem_univ _)
        rw [P.pairing_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left hei.ne'), mul_zero]
      exact heq.ge
    · have hsplit : y = (∑ l, d l • P.coroot l) -
          ∑ l, (d l - c l) • P.coroot l := by
        simp [hy, sub_smul, Finset.sum_sub_distrib]
      have hle := b.root'_sum_zsmul_nonpos (c := fun l => d l - c l)
        (fun l => by simp only [hc]; split_ifs <;> simp [(hd0 l).le]) (j := ⟨i, hi⟩)
        (by simp [hc, hci])
      rw [hsplit, map_sub, hd ⟨i, hi⟩]
      linarith
  obtain ⟨θ, ⟨h0, hcone⟩, hθ, hle, hmin⟩ := b.exists_minimal_sub_mem
    (fun x => x ≠ 0 ∧ x ∈ b.corootCone)
    ⟨hyne, b.mem_corootCone_iff_int.2 ⟨c, hc0, hy.symm⟩⟩ hdom
  have hmin' : ∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ := by
    intro x hx hxle
    refine or_iff_not_imp_left.2 fun hx0 => hmin x ⟨hx0, ?_⟩ hx hxle
    refine b.mem_corootCone_of_isDominant hx ?_
    rw [← sub_sub_cancel θ x]
    have := AddSubgroup.le_closure_toAddSubmonoid (P.coroot '' b.support)
    exact sub_mem (this hcone) (this hxle)
  obtain ⟨e, he0, he⟩ := b.mem_corootCone_iff_int.1 hcone
  obtain ⟨f, hf0, hf⟩ := b.mem_corootCone_iff_int.1 hle
  have hfe : e + f = c := b.eq_of_sum_zsmul_eq (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, he, hf, ← hy, add_sub_cancel])
  refine h0 (he ▸ Finset.sum_eq_zero fun i _ => ?_)
  rw [le_antisymm (not_lt.1 fun hi => ?_) (he0 i), zero_smul]
  have := congrFun hfe i
  simp only [Pi.add_apply, hc, if_pos (hcov h0 hθ hmin' he0 he i hi)] at this
  linarith [hf0 i]

/-- **Sums of quasi-minuscule coweights, added to `μ₀`, are cofinal in the class of `μ₀` modulo
coroots.** -/
theorem exists_list_sum_sub_mem {μ₀ : N} (F : Finset N)
    (hF : ∀ y ∈ F, y - μ₀ ∈ AddSubgroup.closure (P.coroot '' b.support)) :
    ∃ l : List N, (∀ θ ∈ l, θ ≠ 0 ∧ b.IsDominantCoweight θ ∧ θ ∈ b.corootCone ∧
      ∀ x, b.IsDominantCoweight x → θ - x ∈ b.corootCone → x = 0 ∨ x = θ) ∧
      ∀ y ∈ F, μ₀ + l.sum - y ∈ b.corootCone := by
  choose θ h0 hd hcone hmin hle using b.exists_quasiMinimal_sub_coroot_mem
  choose c hc using fun y (hy : y ∈ F) => b.exists_sum_zsmul_eq (hF y hy)
  set n : ℕ := ∑ y ∈ F.attach, ∑ i, (c y y.2 i).natAbs
  refine ⟨(List.replicate n (Finset.univ.toList.map θ)).flatten, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ((List.eq_of_mem_replicate hL) ▸ hxL)
    exact ⟨h0 i, hd i, hcone i, hmin i⟩
  have key : μ₀ + (List.replicate n (Finset.univ.toList.map θ)).flatten.sum - y =
      ∑ i, ((n : ℤ) • (θ i - P.coroot i) + ((n : ℤ) - c y hy i) • P.coroot i) := by
    rw [List.sum_flatten, List.map_replicate, List.sum_replicate, Finset.sum_map_toList,
      Finset.sum_add_distrib]
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, natCast_zsmul]
    abel
  rw [key]
  refine sum_mem fun i _ => add_mem ?_ ?_
  · rw [natCast_zsmul]
    exact nsmul_mem (hle i) n
  · have hn : (c y hy i).natAbs ≤ n :=
      (Finset.single_le_sum (f := fun l => (c y hy l).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum
          (f := fun z : F => ∑ l, (c z z.2 l).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_attach F ⟨y, hy⟩))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n : ℤ) - c y hy i)
    rw [hm, natCast_zsmul]
    exact nsmul_mem (b.coroot_mem_corootCone i.2) m

end RootPairing.Base
