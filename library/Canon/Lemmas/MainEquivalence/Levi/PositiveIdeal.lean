import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations that grade an algebra by the natural numbers

Let a derivation of an algebra over a field of characteristic zero act on the quotients of an
exhaustive filtration by the natural numbers `0`, `1`, `2`, …. Then it is diagonalizable with these
eigenvalues. Its image is an ideal and a complement of its kernel, the first subspace of the
filtration.

## Main results

* `Derivation.exists_ideal_isCompl`
-/

noncomputable section

open Module.End

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] {F : ℕ → Submodule k A}

/-- A linear map that acts on the quotients of an exhaustive filtration by the natural numbers is
diagonalizable. -/
theorem LinearMap.iSup_eigenspace_natCast_eq_top {e : A →ₗ[k] A} (hF : ∀ a, ∃ n, a ∈ F n)
    (h0 : ∀ a ∈ F 0, e a = 0) (hs : ∀ n, ∀ a ∈ F (n + 1), e a - (n + 1 : k) • a ∈ F n) :
    ⨆ n : ℕ, eigenspace e (n : k) = ⊤ := by
  have key (n : ℕ) : F n ≤ ⨆ m : Fin (n + 1), eigenspace e ((m : ℕ) : k) := by
    induction n with
    | zero => exact fun a ha ↦ Submodule.mem_iSup_of_mem 0 (by simpa using h0 a ha)
    | succ n ih =>
    intro a ha
    obtain ⟨g, hg, h⟩ : ∃ g ∈ ⨆ m : Fin (n + 1), eigenspace e ((m : ℕ) : k),
        e g - (n + 1 : k) • g = e a - (n + 1 : k) • a := by
      refine Submodule.iSup_induction _ (motive := fun x ↦ ∃ g ∈ ⨆ m : Fin (n + 1),
        eigenspace e ((m : ℕ) : k), e g - (n + 1 : k) • g = x) (ih (hs n a ha)) (fun m x hx ↦ ?_)
        ⟨0, zero_mem _, by simp⟩ ?_
      · have hm : ((m : ℕ) : k) - (n + 1) ≠ 0 := by
          rw [sub_ne_zero]
          exact_mod_cast m.2.ne
        refine ⟨(((m : ℕ) : k) - (n + 1))⁻¹ • x,
          Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem m hx), ?_⟩
        rw [map_smul, mem_eigenspace_iff.1 hx, smul_comm (n + 1 : k), ← smul_sub,
          ← sub_smul, smul_smul, inv_mul_cancel₀ hm, one_smul]
      · rintro x y ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g + g', add_mem hg hg', by rw [map_add, smul_add]; abel⟩
    rw [← sub_add_cancel a g]
    have hle : ⨆ m : Fin (n + 1), eigenspace e ((m : ℕ) : k) ≤
        ⨆ m : Fin (n + 2), eigenspace e ((m : ℕ) : k) :=
      iSup_le fun m ↦ le_iSup_of_le m.castSucc le_rfl
    refine add_mem (Submodule.mem_iSup_of_mem (Fin.last _) (mem_eigenspace_iff.2 ?_)) (hle hg)
    rw [Fin.val_last, map_sub, smul_sub, Nat.cast_succ]
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    exact h.symm.trans (add_comm _ _)
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨n, hn⟩ := hF a
  have hle : ⨆ m : Fin (n + 1), eigenspace e ((m : ℕ) : k) ≤ ⨆ m : ℕ, eigenspace e (m : k) :=
    iSup_le fun m ↦ le_iSup_of_le (m : ℕ) le_rfl
  exact hle (key n hn)

/-- **The positive ideal.** The image of a derivation that acts on the quotients of an exhaustive
filtration by the natural numbers is an ideal and a complement of the first subspace. -/
theorem Derivation.exists_ideal_isCompl (e : Derivation k A A) (hF : ∀ a, ∃ n, a ∈ F n)
    (h0 : ∀ a ∈ F 0, e a = 0) (hs : ∀ n, ∀ a ∈ F (n + 1), e a - (n + 1 : k) • a ∈ F n) :
    ∃ I : Ideal A, (∀ a, a ∈ I ↔ ∃ b, e b = a) ∧ IsCompl (F 0) (I.restrictScalars k) := by
  have htop := LinearMap.iSup_eigenspace_natCast_eq_top (e := e.toLinearMap) hF h0 hs
  have hmem {c : k} {x : A} : x ∈ eigenspace e.toLinearMap c ↔ e x = c • x := mem_eigenspace_iff
  let J : Submodule k A := ⨆ n : ℕ, eigenspace e.toLinearMap ((n + 1 : ℕ) : k)
  have hmul (c x : A) (hx : x ∈ J) : c * x ∈ J := by
    have hc : c ∈ ⨆ n : ℕ, eigenspace e.toLinearMap (n : k) := htop ▸ Submodule.mem_top
    induction hc using Submodule.iSup_induction' with
    | zero => simp
    | add c c' _ _ h h' => exact add_mul c c' x ▸ add_mem h h'
    | mem m c hc =>
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x x' _ _ h h' => exact mul_add c x x' ▸ add_mem h h'
    | mem n x hx =>
    refine Submodule.mem_iSup_of_mem (m + n) (hmem.2 ?_)
    rw [e.leibniz, hmem.1 hc, hmem.1 hx, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
      mul_comm x c, ← add_smul, ← Nat.cast_add]
    congr 2
    omega
  have heJ (a : A) : e a ∈ J := by
    have ha : a ∈ ⨆ n : ℕ, eigenspace e.toLinearMap (n : k) := htop ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ h h' => exact map_add e a b ▸ add_mem h h'
    | mem m a ha =>
    rw [hmem.1 ha]
    rcases m with - | m
    · simp
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem m ha)
  have hF0 : F 0 = eigenspace e.toLinearMap 0 := by
    refine le_antisymm (fun a ha ↦ hmem.2 (by rw [h0 a ha, zero_smul])) fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := hF a
    induction n with
    | zero => exact hn
    | succ n ih =>
    refine ih ?_
    have h := hs n a hn
    rw [hmem.1 ha, zero_smul, zero_sub, neg_mem_iff] at h
    exact (Submodule.smul_mem_iff _ (Nat.cast_add_one_ne_zero n)).1 h
  have hJe (a : A) (ha : a ∈ J) : ∃ b, e b = a := by
    induction ha using Submodule.iSup_induction' with
    | zero => exact ⟨0, map_zero e⟩
    | add a a' _ _ h h' =>
      obtain ⟨b, rfl⟩ := h
      obtain ⟨b', rfl⟩ := h'
      exact ⟨b + b', map_add e b b'⟩
    | mem n a ha =>
    refine ⟨((n + 1 : ℕ) : k)⁻¹ • a, ?_⟩
    rw [e.map_smul, hmem.1 ha, inv_smul_smul₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  refine ⟨{ J with smul_mem' := hmul }, fun a ↦ ⟨hJe a, fun ⟨b, hb⟩ ↦ hb ▸ heJ b⟩, ?_, ?_⟩
  · rw [hF0]
    refine (eigenspaces_iSupIndep e.toLinearMap 0).mono_right (iSup_le fun n ↦ ?_)
    exact le_iSup₂_of_le ((n + 1 : ℕ) : k) (Nat.cast_ne_zero.2 n.succ_ne_zero) le_rfl
  · rw [hF0, codisjoint_iff, eq_top_iff, ← htop]
    refine iSup_le fun n ↦ ?_
    rcases n with - | n
    · exact le_sup_of_le_left (by simp)
    · exact le_sup_of_le_right
        (le_iSup (fun n : ℕ ↦ eigenspace e.toLinearMap ((n + 1 : ℕ) : k)) n)

end
