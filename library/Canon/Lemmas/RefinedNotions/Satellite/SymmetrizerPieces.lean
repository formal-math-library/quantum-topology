/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FoamCategories.Kirby.KirbyColour
import Canon.Lemmas.FoamCategories.Kirby.DottedTLTurnbacks

/-!
# Symmetric powers are the simple parts of the powers of a strand

The images of the symmetrisers on parallel strands are simple and pairwise different for the
morphisms of degree zero of the dotted Temperley–Lieb category, and every power of a strand is the
sum of its symmetric power and of smaller ones.

## Main results

* `RefinedNotions.symmetrizer_comp_ne`, `RefinedNotions.exists_symmetrizer_comp`: **Schur's lemma** for
  the symmetric powers.
* `RefinedNotions.one_sub_symmetrizer_mem`: the rest of a power comes from smaller symmetric powers.
-/

noncomputable section

namespace RefinedNotions

open CategoryTheory FoamCat FoamCat.ShiftedDottedTL FurtherNotions.AnnularCob

variable {k : Type} [Field k] [CharZero k] (t : ℤ)

/-- The symmetriser kills cups. -/
theorem cupAt_symmetrizer (a n : ℕ) (h : a ≤ n) :
    cupAt k a n h ≫ (dottedSymmetrizer k t (n + 2)).1 = 0 := by
  have h₁ : DottedTL.turnback ⟨a, Nat.lt_succ_of_le h⟩ ≫ (dottedSymmetrizer k t (n + 2)).1 = 0 :=
    congrArg (endVal t (n + 2))
      ((tlTwo_turnback t).symmetrizer_mul_e k (⟨a, Nat.lt_succ_of_le h⟩ : Fin (n + 1)))
  rw [turnback_eq, Category.assoc] at h₁
  have h₂ := congrArg (cupAt k a n h ≫ ·) h₁
  rw [← Category.assoc, cupAt_capAt_self, Limits.comp_zero, Linear.smul_comp,
    Category.id_comp] at h₂
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

/-- The symmetriser kills caps. -/
theorem symmetrizer_capAt (a n : ℕ) (h : a ≤ n) :
    (dottedSymmetrizer k t (n + 2)).1 ≫ capAt k a n h = 0 := by
  have h₁ : (dottedSymmetrizer k t (n + 2)).1 ≫ DottedTL.turnback ⟨a, Nat.lt_succ_of_le h⟩ = 0 :=
    congrArg (endVal t (n + 2))
      ((tlTwo_turnback t).e_mul_symmetrizer k (⟨a, Nat.lt_succ_of_le h⟩ : Fin (n + 1)))
  rw [turnback_eq] at h₁
  have h₂ := congrArg (· ≫ capAt k a n h) h₁
  rw [Category.assoc, Category.assoc, cupAt_capAt_self, Limits.zero_comp, Linear.comp_smul,
    Category.comp_id, Linear.comp_smul] at h₂
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

/-- Cups end in the kernel of the symmetriser. -/
theorem cups_symmetrizer {n m : ℕ} {f : DottedTL.obj k n ⟶ DottedTL.obj k m}
    (hf : DottedTL.IsCups n m f) (h : n ≠ m) : f ≫ (dottedSymmetrizer k t m).1 = 0 := by
  induction hf with
  | id n => exact absurd rfl h
  | @cup n m a ha f hf ih =>
    rcases eq_or_ne (n + 2) m with rfl | hne
    · cases hf with
      | id => rw [Category.comp_id, cupAt_symmetrizer]
      | cup b hb hg => exact absurd hg.le (by omega)
    · rw [Category.assoc, ih hne, Limits.comp_zero]

/-- Caps and cups between different symmetric powers are zero. -/
theorem symmetrizer_folded_ne {n m : ℕ} {f : DottedTL.obj k n ⟶ DottedTL.obj k m}
    (hf : DottedTL.IsFolded n m f) (h : n ≠ m) :
    (dottedSymmetrizer k t n).1 ≫ f ≫ (dottedSymmetrizer k t m).1 = 0 := by
  cases hf with
  | cups hf => rw [cups_symmetrizer t hf h, Limits.comp_zero]
  | cap a ha hf => rw [Category.assoc, ← Category.assoc, symmetrizer_capAt, Limits.zero_comp]

/-- Caps and cups on a symmetric power are multiples of the identity. -/
theorem symmetrizer_folded_self {n : ℕ} {f : DottedTL.obj k n ⟶ DottedTL.obj k n}
    (hf : DottedTL.IsFolded n n f) :
    ∃ c : k, (dottedSymmetrizer k t n).1 ≫ f ≫ (dottedSymmetrizer k t n).1 =
      c • (dottedSymmetrizer k t n).1 := by
  cases hf with
  | cups hf =>
    cases hf with
    | id => exact ⟨1, by
        rw [Category.id_comp, one_smul]
        exact congrArg (endVal t n) (isIdempotentElem_dottedSymmetrizer k t n)⟩
    | cup a ha hf => exact absurd hf.le (by omega)
  | cap a ha hf => exact ⟨0, by
      rw [Category.assoc, ← Category.assoc, symmetrizer_capAt, Limits.zero_comp, zero_smul]⟩

/-- **Schur's lemma**: there are no maps of degree zero between different symmetric powers. -/
theorem symmetrizer_comp_ne {n m : ℕ} (f : obj k t n ⟶ obj k t m) (h : n ≠ m) :
    dottedSymmetrizer k t n ≫ f ≫ dottedSymmetrizer k t m = 0 := by
  refine Subtype.ext ?_
  change (dottedSymmetrizer k t n).1 ≫ f.1 ≫ (dottedSymmetrizer k t m).1 = 0
  have hf := DottedTL.mem_span_isFolded (Bicategory.Grading.mem_of_eq (sub_self t) f.2)
  generalize f.1 = g at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact symmetrizer_folded_ne t hg h
  | zero => rw [Limits.zero_comp, Limits.comp_zero]
  | add g g' _ _ hg hg' => rw [Preadditive.add_comp, Preadditive.comp_add, hg, hg', add_zero]
  | smul c g _ hg => rw [Linear.smul_comp, Linear.comp_smul, hg, smul_zero]

/-- **Schur's lemma**: the maps of degree zero of a symmetric power to itself are scalars. -/
theorem exists_symmetrizer_comp {n : ℕ} (f : obj k t n ⟶ obj k t n) :
    ∃ c : k, dottedSymmetrizer k t n ≫ f ≫ dottedSymmetrizer k t n =
      c • dottedSymmetrizer k t n := by
  suffices h : ∃ c : k, (dottedSymmetrizer k t n).1 ≫ f.1 ≫ (dottedSymmetrizer k t n).1 =
      c • (dottedSymmetrizer k t n).1 from h.imp fun c hc => Subtype.ext hc
  have hf := DottedTL.mem_span_isFolded (Bicategory.Grading.mem_of_eq (sub_self t) f.2)
  generalize f.1 = g at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact symmetrizer_folded_self t hg
  | zero => exact ⟨0, by rw [Limits.zero_comp, Limits.comp_zero, zero_smul]⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨c, hc⟩ := hg
    obtain ⟨c', hc'⟩ := hg'
    exact ⟨c + c', by rw [Preadditive.add_comp, Preadditive.comp_add, hc, hc', add_smul]⟩
  | smul c g _ hg =>
    obtain ⟨c', hc⟩ := hg
    exact ⟨c * c', by rw [Linear.smul_comp, Linear.comp_smul, hc, smul_smul]⟩

/-- The endomorphisms of a power of a strand that pass through smaller symmetric powers. -/
def smaller (n : ℕ) : Submodule k (End (obj k t n)) :=
  Submodule.span k {f | ∃ (m : ℕ) (_ : m < n) (a : obj k t n ⟶ obj k t m)
    (b : obj k t m ⟶ obj k t n), a ≫ dottedSymmetrizer k t m ≫ b = f}

omit [CharZero k] in
/-- What passes through smaller symmetric powers may pass through a power in between. -/
theorem comp_comp_mem_smaller {n m : ℕ} (h : m ≤ n) (a : obj k t n ⟶ obj k t m)
    (b : obj k t m ⟶ obj k t n) {f : End (obj k t m)} (hf : f ∈ smaller t m) :
    a ≫ f ≫ b ∈ smaller t n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, c, d, rfl⟩ := hf
    exact Submodule.subset_span ⟨l, hl.trans_le h, a ≫ c, d ≫ b, by simp only [Category.assoc]⟩
  | zero =>
    rw [Limits.zero_comp, Limits.comp_zero]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem hf hg
  | smul c f _ hf =>
    rw [Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ c hf

/-- The rest of a power of a strand comes from smaller symmetric powers. -/
theorem one_sub_symmetrizer_mem (n : ℕ) : 1 - dottedSymmetrizer k t n ∈ smaller t n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · exact (sub_self (1 : End (obj k t 0))).symm ▸ zero_mem _
    have hturn : ∀ i : Fin n, turnback t i ∈ smaller (k := k) t (n + 1) := by
      intro i
      have hi := i.2
      let a : obj k t (n + 1) ⟶ obj k t (n - 1) := gen .cap i (n - 1 - i)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (sub_self t).symm
      let b : obj k t (n - 1) ⟶ obj k t (n + 1) := gen .cup i (n - 1 - i)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (sub_self t).symm
      have h₁ : a ≫ dottedSymmetrizer k t (n - 1) ≫ b ∈ smaller t (n + 1) :=
        Submodule.subset_span ⟨n - 1, by omega, a, b, rfl⟩
      have h₂ := comp_comp_mem_smaller t (by omega) a b (ih (n - 1) (by omega))
      have h₃ : turnback t i = a ≫ dottedSymmetrizer k t (n - 1) ≫ b +
          a ≫ (1 - dottedSymmetrizer k t (n - 1)) ≫ b := by
        rw [← Preadditive.comp_add, ← Preadditive.add_comp, add_sub_cancel, End.one_def,
          Category.id_comp]
        rfl
      exact h₃ ▸ add_mem h₁ h₂
    let he := tlTwo_turnback (k := k) (n := n) t
    have hperm : ∀ w, 1 - he.permHom w ∈ smaller t (n + 1) := by
      intro w
      have hw : w ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top w
      induction hw using Submonoid.closure_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        rw [he.permHom_swap, sub_sub_cancel]
        exact hturn i
      | one =>
        rw [map_one, sub_self]
        exact zero_mem _
      | mul u v _ _ hu hv =>
        have h := add_mem hv (comp_comp_mem_smaller t le_rfl (he.permHom v) (𝟙 _) hu)
        have h' : 1 - he.permHom (u * v) =
            1 - he.permHom v + (1 - he.permHom u) * he.permHom v := by
          rw [map_mul, sub_mul, one_mul, sub_add_sub_cancel]
        rw [h']
        rwa [Category.comp_id] at h
    have hne : ((n + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h : 1 - dottedSymmetrizer k t (n + 1) =
        ((n + 1).factorial : k)⁻¹ • ∑ w, (1 - he.permHom w) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rfl
    exact h ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => hperm w)

end RefinedNotions
