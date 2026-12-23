import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.ColumnFrame

/-!
# Descending through chambers to a non-negative row

An integer row attached to a square exchange matrix of finite type becomes non-negative after
finitely many mutations. The row is read as a linear functional on the root lattice; one moves
from chamber to chamber across simple walls on whose root the functional is negative, carrying a
frame along, and each such step makes one more positive root negative.

## Main declarations

* `SharedLemmas.ClusterType.rowStep`: the mutation of a matrix with one more row.
* `SharedLemmas.ClusterType.exists_foldl_rowStep_nonneg`: some mutations make the row non-negative.
-/

open Cluster QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι]

/-- Mutation at `k` of an exchange matrix with one more row attached to it. -/
def rowStep (p : Matrix ι ι ℤ × (ι → ℤ)) (k : ι) : Matrix ι ι ℤ × (ι → ℤ) :=
  (matrixMutation id p.1 k, fun j =>
    if j = k then -p.2 j else p.2 j + max (p.2 k) 0 * p.1 k j + p.2 k * max (-p.1 k j) 0)

variable [Fintype ι] {r : ι → ℕ} {C : CartanDatum ι}

/-- Some mutations make the row non-negative, when the simple roots form a frame of the opposite
matrix. -/
theorem exists_foldl_rowStep_nonneg (hC : C.IsFiniteType) (hr : r.Injective) (B : Matrix ι ι ℤ)
    (y : ι → ℤ) (hinit : Frame r C (-B) fun i => Pi.single i 1) :
    ∃ ks : List ι, ∀ j, 0 ≤ (ks.foldl rowStep (B, y)).2 j := by
  classical
  let lam : (ι → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ y
  let inv : ((ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) → Finset (ι → ℤ) := fun w =>
    hC.finite_positiveRoots.toFinset.filter fun β => ¬ 0 ≤ w.symm β
  have hmem : ∀ w β, β ∈ inv w ↔ β ∈ C.positiveRoots ∧ ¬ 0 ≤ w.symm β := fun w β => by simp [inv]
  suffices key : ∀ (m : ℕ) (w : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (p : Matrix ι ι ℤ × (ι → ℤ))
      (c : ι → ι → ℤ), hC.finite_positiveRoots.toFinset.card - (inv w).card = m →
      (∀ v, w v ∈ C.roots ↔ v ∈ C.roots) → Frame r C (-p.1) c → (∀ j, 0 ≤ w.symm (c j)) →
      (∀ j, p.2 j = lam (c j)) → (∀ β ∈ inv w, lam β < 0) →
      ∃ ks : List ι, ∀ j, 0 ≤ (ks.foldl rowStep p).2 j by
    refine key _ (LinearEquiv.refl ℤ _) (B, y) _ rfl (fun v => Iff.rfl) hinit
      (fun j => Pi.single_nonneg.2 zero_le_one) (fun j => ?_) fun β hβ => ?_
    · simp [lam, Fintype.linearCombination_apply, Pi.single_apply]
    · exact absurd ((hmem _ _).1 hβ).1.2 ((hmem _ _).1 hβ).2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w p c hm hw hP hpos hlam hinv
  have hw' : ∀ v, w.symm v ∈ C.roots ↔ v ∈ C.roots := fun v => by
    rw [← hw, LinearEquiv.apply_symm_apply]
  by_cases hex : ∃ i, lam (w (Pi.single i 1)) < 0
  swap
  · push Not at hex
    refine ⟨[], fun j => ?_⟩
    change 0 ≤ p.2 j
    have hsum : w.symm (c j) = ∑ i, w.symm (c j) i • (Pi.single i 1 : ι → ℤ) := by
      funext x
      simp [Pi.single_apply]
    rw [hlam j, ← w.apply_symm_apply (c j), hsum, map_sum, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (hpos j i) (hex i)
  obtain ⟨i, hi⟩ := hex
  set a : ι → ℤ := Pi.single i 1 with ha
  have ha0 : 0 ≤ a := Pi.single_nonneg.2 zero_le_one
  have haneg : ¬ 0 ≤ -a := fun h => (nonneg_neg_iff hC (C.single_mem_roots i)).1 h ha0
  set β := w a with hβ
  have hβroot : β ∈ C.roots := (hw _).2 (C.single_mem_roots i)
  have hβpos : 0 ≤ β := by
    by_contra hn
    have := hinv (-β) ((hmem _ _).2 ⟨⟨C.neg_mem_roots hβroot, (nonneg_neg_iff hC hβroot).2 hn⟩, by
      rwa [map_neg, hβ, LinearEquiv.symm_apply_apply]⟩)
    rw [map_neg] at this
    omega
  -- a positive root other than the simple root stays positive
  have hrefl : ∀ v ∈ C.roots, 0 ≤ v → v ≠ a → 0 ≤ refl C i v := fun v hv h0 hne => by
    rw [refl_apply]
    exact (hC.rootReflection_mem_positiveRoots ⟨hv, h0⟩ hne).2
  set w' : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) := (refl C i).trans w with hw'def
  have hw'symm : ∀ v, w'.symm v = refl C i (w.symm v) := fun v => by
    rw [LinearEquiv.symm_apply_eq, hw'def, LinearEquiv.trans_apply, refl_refl,
      LinearEquiv.apply_symm_apply]
  have hroots : ∀ v, refl C i v ∈ C.roots ↔ v ∈ C.roots := fun v => by
    refine ⟨fun h => ?_, fun h => refl_apply C i v ▸ C.rootReflection_mem_roots i h⟩
    rw [← refl_refl C i v, refl_apply]
    exact C.rootReflection_mem_roots i h
  have hinv' : ∀ γ, γ ∈ inv w' ↔ γ ∈ inv w ∨ γ = β := by
    intro γ
    rw [hmem, hmem, hw'symm]
    constructor
    · rintro ⟨hγ, hn⟩
      by_contra hcon
      rw [not_or, not_and_not_right] at hcon
      exact hn (hrefl _ ((hw' γ).2 hγ.1) (hcon.1 hγ) fun e =>
        hcon.2 (by rw [hβ, ← e, LinearEquiv.apply_symm_apply]))
    · rintro (⟨hγ, hn⟩ | rfl)
      · refine ⟨hγ, fun h => ?_⟩
        have h1 : refl C i (w.symm γ) ∈ C.roots := (hroots _).2 ((hw' γ).2 hγ.1)
        by_cases he : refl C i (w.symm γ) = a
        · have h2 : γ = -β := by
            rw [← w.apply_symm_apply γ, ← refl_refl C i (w.symm γ), he, ha, refl_single_self,
              map_neg]
          exact (nonneg_neg_iff hC hβroot).1 (h2 ▸ hγ.2) hβpos
        · exact hn (by simpa using hrefl _ h1 h he)
      · refine ⟨⟨hβroot, hβpos⟩, ?_⟩
        rwa [hβ, LinearEquiv.symm_apply_apply, ha, refl_single_self]
  have hβnot : β ∉ inv w := fun h => ((hmem _ _).1 h).2 (by
    rwa [hβ, LinearEquiv.symm_apply_apply])
  have hlt : hC.finite_positiveRoots.toFinset.card - (inv w').card < m := by
    have h1 : (inv w).card < (inv w').card := Finset.card_lt_card
      ⟨fun γ hγ => (hinv' γ).2 (Or.inl hγ), fun h => hβnot (h ((hinv' β).2 (Or.inr rfl)))⟩
    have h2 : (inv w').card ≤ hC.finite_positiveRoots.toFinset.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hw1 : ∀ v, w' v ∈ C.roots ↔ v ∈ C.roots := fun v => (hw _).trans (hroots v)
  have hneg : ∀ γ ∈ inv w', lam γ < 0 := fun γ hγ =>
    ((hinv' γ).1 hγ).elim (hinv γ) fun h => h ▸ hi
  by_cases hwall : ∃ l, c l = β
  · obtain ⟨l, hl⟩ := hwall
    have hl0 : 0 ≤ c l := hl ▸ hβpos
    have hP' := hP.mutation hC hr l
    rw [matrixMutation_neg] at hP'
    have hcj : ∀ j, j ≠ l → columnMutation (-p.1) l c j = c j + max (-p.1 l j) 0 • β := by
      intro j hj
      rw [columnMutation_of_nonneg _ _ hl0 hj, hl, Matrix.neg_apply]
    have hpl : p.2 l < 0 := by rw [hlam l, hl]; exact hi
    refine (ih _ hlt w' (rowStep p l) _ rfl hw1 hP' (fun j => ?_) (fun j => ?_)
      hneg).elim fun ks hks => ⟨l :: ks, hks⟩
    · by_cases hjl : j = l
      · rw [hjl, columnMutation_self, hl, map_neg, hw'symm, hβ, LinearEquiv.symm_apply_apply, ha,
          refl_single_self, neg_neg]
        exact ha0
      · have hroot := (hw' _).2 (hP'.root j)
        rw [hw'symm]
        refine hrefl _ hroot ?_ fun he => ?_
        · rw [hcj j hjl, map_add, map_smul, hβ, LinearEquiv.symm_apply_apply]
          exact add_nonneg (hpos j) (smul_nonneg (le_max_right _ _) ha0)
        · refine (hP.ne_and_ne_neg hjl (max (-p.1 l j) 0)).1 ?_
          rw [hl, ← hcj j hjl, hβ, ← he, LinearEquiv.apply_symm_apply]
    · by_cases hjl : j = l
      · subst hjl
        simp [rowStep, columnMutation_self, hlam]
      · simp only [rowStep, if_neg hjl, hcj j hjl, map_add, map_smul, smul_eq_mul, ← hl, ← hlam,
          max_eq_right hpl.le, zero_mul, add_zero]
        ring
  · refine ih _ hlt w' p c rfl hw1 hP (fun j => ?_) hlam hneg
    rw [hw'symm]
    refine hrefl _ ((hw' _).2 (hP.root j)) (hpos j) fun he => hwall ⟨j, ?_⟩
    rw [hβ, ← he, LinearEquiv.apply_symm_apply]

end SharedLemmas.ClusterType
