import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Joint generalised eigenspaces from a flag

If commuting operators preserve a complete flag and act on its successive quotients by characters,
then the dimension of each joint generalised eigenspace is the number of quotients with that
character.
-/

open Module

namespace QuantumAffine.RankOne

variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {T : α → Module.End k V} {W : ℕ → Submodule k V} {N : ℕ} {χ : ℕ → α → k}

/-- The joint generalised eigenspace meets the flag in at most as many dimensions as there are
steps with its character. -/
theorem finrank_iInf_maxGenEigenspace_inf_le (hbot : W N = ⊥) (hanti : ∀ i < N, W (i + 1) ≤ W i)
    (hstep : ∀ i < N, finrank k (W i) ≤ finrank k (W (i + 1)) + 1)
    (hchar : ∀ i < N, ∀ a, ∀ x ∈ W i, T a x - χ i a • x ∈ W (i + 1)) (γ : α → k)
    [DecidableEq (α → k)]
    (d : ℕ) : ∀ i, i + d = N →
      finrank k (((⨅ a, (T a).maxGenEigenspace (γ a)) ⊓ W i : Submodule k V)) ≤
        ((Finset.Ico i N).filter fun l => χ l = γ).card := by
  induction d with
  | zero =>
    intro i hi
    have : W i = ⊥ := by rw [show i = N by omega, hbot]
    rw [this, inf_bot_eq]
    simp
  | succ d ih =>
    intro i hi
    set G := ⨅ a, (T a).maxGenEigenspace (γ a) with hG
    have hiN : i < N := by omega
    have hrec := ih (i + 1) (by omega)
    have hins : Finset.Ico i N = insert i (Finset.Ico (i + 1) N) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, Finset.filter_insert]
    by_cases hχ : χ i = γ
    · rw [if_pos hχ, Finset.card_insert_of_notMem (by simp)]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (G ⊓ W i) (W (i + 1))
      have hsup : finrank k ((G ⊓ W i) ⊔ W (i + 1) : Submodule k V) ≤ finrank k (W i) :=
        Submodule.finrank_mono (sup_le inf_le_right (hanti i hiN))
      have hinf : (G ⊓ W i) ⊓ W (i + 1) = G ⊓ W (i + 1) := by
        rw [inf_assoc, inf_eq_right.2 (hanti i hiN)]
      rw [hinf] at h
      have := hstep i hiN
      omega
    · rw [if_neg hχ]
      refine le_trans (Submodule.finrank_mono ?_) hrec
      rintro x ⟨hxG, hxW⟩
      refine ⟨hxG, ?_⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hχ
      obtain ⟨p, hp⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
        ((Submodule.mem_iInf _).1 hxG a)
      have key : ∀ n, ((T a - γ a • 1) ^ n) x - (χ i a - γ a) ^ n • x ∈ W (i + 1) ∧
          ((T a - γ a • 1) ^ n) x ∈ W i := by
        intro n
        induction n with
        | zero => simpa using hxW
        | succ n ihn =>
          set y := ((T a - γ a • 1) ^ n) x with hy
          have h₁ : (T a - γ a • 1) y - (χ i a - γ a) • y ∈ W (i + 1) := by
            have := hchar i hiN a y ihn.2
            simpa [sub_smul, sub_sub_sub_cancel_right] using this
          have h₂ : (χ i a - γ a) • (y - (χ i a - γ a) ^ n • x) ∈ W (i + 1) :=
            Submodule.smul_mem _ _ ihn.1
          rw [pow_succ' (T a - γ a • 1), Module.End.mul_apply, ← hy]
          refine ⟨?_, ?_⟩
          · have := add_mem h₁ h₂
            rwa [smul_sub, smul_smul, ← pow_succ', sub_add_sub_cancel] at this
          · have := add_mem (hanti i hiN h₁) (Submodule.smul_mem (W i) (χ i a - γ a) ihn.2)
            rwa [sub_add_cancel] at this
      have h := (key p).1
      rw [hp, zero_sub, Submodule.neg_mem_iff,
        Submodule.smul_mem_iff _ (pow_ne_zero p (sub_ne_zero.2 ha))] at h
      exact h

/-- **Multiplicities from a flag.** -/
theorem finrank_iInf_maxGenEigenspace_of_flag [IsAlgClosed k] [DecidableEq (α → k)]
    (hcomm : ∀ a b, Commute (T a) (T b)) (hW : W 0 = ⊤) (hbot : W N = ⊥)
    (hanti : ∀ i < N, W (i + 1) ≤ W i)
    (hstep : ∀ i < N, finrank k (W i) ≤ finrank k (W (i + 1)) + 1) (hdim : finrank k V = N)
    (hchar : ∀ i < N, ∀ a, ∀ x ∈ W i, T a x - χ i a • x ∈ W (i + 1)) (γ : α → k) :
    finrank k (⨅ a, (T a).maxGenEigenspace (γ a) : Submodule k V) =
      ((Finset.range N).filter fun l => χ l = γ).card := by
  set G : (α → k) → Submodule k V := fun γ => ⨅ a, (T a).maxGenEigenspace (γ a) with hG
  have hle : ∀ γ, finrank k (G γ) ≤ ((Finset.range N).filter fun l => χ l = γ).card := fun γ => by
    have h := finrank_iInf_maxGenEigenspace_inf_le hbot hanti hstep hchar γ N 0 (zero_add N)
    rwa [hW, inf_top_eq, ← Finset.range_eq_Ico] at h
  set S := (Finset.range N).image χ with hS
  have hzero : ∀ γ ∉ S, G γ = ⊥ := fun γ hγ => by
    rw [← Submodule.finrank_eq_zero]
    refine Nat.eq_zero_of_le_zero ((hle γ).trans (le_of_eq ?_))
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun l hl h => hγ (Finset.mem_image.2 ⟨l, hl, h⟩)
  have htop : S.sup G = ⊤ := by
    rw [eq_top_iff, ←
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      T (fun a b _ => hcomm a b) fun a => Module.End.iSup_maxGenEigenspace_eq_top (T a)]
    refine iSup_le fun γ => ?_
    by_cases h : γ ∈ S
    · exact Finset.le_sup (f := G) h
    · exact (hzero γ h).le.trans bot_le
  have hsum : ∀ s : Finset (α → k), finrank k (s.sup G : Submodule k V) ≤
      ∑ γ ∈ s, finrank k (G γ) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have hN : ∑ γ ∈ S, ((Finset.range N).filter fun l => χ l = γ).card = N := by
    rw [← Finset.card_eq_sum_card_image, Finset.card_range]
  have hge : N ≤ ∑ γ ∈ S, finrank k (G γ) := by
    have := hsum S
    rwa [htop, finrank_top, hdim] at this
  by_cases h : γ ∈ S
  · refine le_antisymm (hle γ) (not_lt.1 fun hlt => ?_)
    exact lt_irrefl N ((hge.trans_lt (Finset.sum_lt_sum (fun γ _ => hle γ) ⟨γ, h, hlt⟩)).trans_eq
      hN)
  · have h0 : ((Finset.range N).filter fun l => χ l = γ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun l hl e => h (Finset.mem_image.2 ⟨l, hl, e⟩)
    exact le_antisymm (hle γ) (h0.le.trans (Nat.zero_le _))

end QuantumAffine.RankOne
