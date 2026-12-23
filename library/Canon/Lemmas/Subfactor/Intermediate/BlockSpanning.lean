/-
Spanning of the Fuss–Catalan algebras by words around a generator at either end.
-/
import Canon.Lemmas.Subfactor.Intermediate.BlockRelations

/-!
# Reduction of words from either end

The normalised block generators read from the right form a Fuss–Catalan family as well. So every
element of an algebra they generate is a combination of products of words around one generator at
the last boundary, and also of products of words around one generator at the first boundary.

* `Subfactor.Intermediate.isFamily_norm_rev`;
* `Subfactor.Intermediate.induction_last`, `induction_first`.
-/

namespace Subfactor

namespace Intermediate

open TemperleyLiebB

variable {a b : ℝ}

/-- The normalised generators read from the right form a Fuss–Catalan family. -/
theorem isFamily_norm_rev (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    FussCatalanWords.IsFamily ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) (fun i => blockRho a b (N - 1 - i)) N
      (fun i => normE a b (N + 1) (N - 1 - i)) (fun i => normF a b (N + 1) (N - 1 - i)) := by
  have h := isFamily_norm ha hb (N + 1)
  rw [Nat.add_sub_cancel] at h
  have hbr : ∀ j, j + 1 < N → ∀ m, m = N - 1 - (j + 1) →
      N - 1 - j = m + 1 ∧ m + 2 < N + 1 ∧ m + 1 < N := fun j hj m hm =>
    ⟨by omega, by omega, by omega⟩
  refine ⟨fun j _ => h.e_mul_e _ (by omega), fun j _ => h.f_mul_f _ (by omega),
    fun j _ => h.e_mul_f _ (by omega), fun j _ => h.f_mul_e _ (by omega), fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun i j hij hj g hg => ?_⟩
  case refine_5 =>
    have hlt : N - 1 - i < N := by omega
    have hle : N - 1 - j + 2 ≤ N - 1 - i := by omega
    obtain ⟨h1, h2⟩ := h.far _ _ hle hlt _ (Or.inl rfl)
    obtain ⟨h3, h4⟩ := h.far _ _ hle hlt _ (Or.inr rfl)
    rcases hg with rfl | rfl
    exacts [⟨h1.symm, h3.symm⟩, ⟨h2.symm, h4.symm⟩]
  all_goals
    obtain ⟨m, hm⟩ : ∃ m, m = N - 1 - (j + 1) := ⟨_, rfl⟩
    obtain ⟨e1, hn, hN⟩ := hbr j hj m hm
    rw [← hm, e1]
  · exact (norm_braid_left ha hb hn).1
  · exact (norm_braid_left ha hb hn).2.1
  · rw [(norm_braid_left ha hb hn).2.2, (h.f_comm m hN).eq]
  · exact (h.f_comm m hN).symm

/-- The words in the generators before the last boundary come from one level below. -/
theorem exists_incl_eq (hR : BlockRelations a b) (m : ℕ)
    {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (m + 2)}
    (hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b (m + 2)) (normF a b (m + 2)) m) :
    ∃ y, FussCatalan.incl ![(b : ℂ), (a : ℂ)] (m + 1) y = x := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨j, hj, rfl | rfl⟩ := hg
    exacts [⟨_, (hR.incl_gen (m + 1) j (by omega)).1⟩, ⟨_, (hR.incl_gen (m + 1) j (by omega)).2⟩]
  | algebraMap r =>
    exact ⟨algebraMap ℂ _ r, by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hR.incl_one, ← Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨y, rfl⟩ := hp
    obtain ⟨z, rfl⟩ := hq
    exact ⟨y + z, map_add _ _ _⟩
  | mul _ _ _ _ hp hq =>
    obtain ⟨y, rfl⟩ := hp
    obtain ⟨z, rfl⟩ := hq
    exact ⟨y * z, hR.incl_mul _ _ _⟩

/-- **Induction from the right.** A linear property of the elements of a level holds for all of
them if it holds for the unit and for the two generators at the last boundary and is stable under
products with elements from the level below. -/
theorem induction_last (hR : BlockRelations a b) (n : ℕ)
    {C : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1) → Prop}
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (c : ℂ) x, C x → C (c • x)) (one : C 1)
    (last : ∀ m, n = m + 1 → C (normE a b (n + 1) m) ∧ C (normF a b (n + 1) m))
    (mul : ∀ y z x, C x → C (FussCatalan.incl _ n y * x * FussCatalan.incl _ n z))
    (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1)) : C x := by
  have hzero : C 0 := by simpa using smul 0 1 one
  have hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b (n + 1)) (normF a b (n + 1)) n := by
    have h := hR.generate (n + 1)
    rw [Nat.add_sub_cancel] at h
    rw [h]
    exact Algebra.mem_top
  rcases n with _ | m
  · rw [FussCatalanWords.wordAlg, show FussCatalanWords.gens (normE a b 1) (normF a b 1) 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => j.not_lt_zero hj, Algebra.adjoin_empty,
      Algebra.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul r 1 one
  · have hfam := hR.family (m + 2)
    have hred := hfam.mem_reduced m (by omega) x hx
    clear hx
    induction hred using Submodule.span_induction with
    | mem z hz =>
      rcases hz with hz | ⟨g, hg, u, hu, v, hv, rfl⟩
      · obtain ⟨y, rfl⟩ := exists_incl_eq hR m hz
        simpa [hR.incl_one] using mul y 1 1 one
      · obtain ⟨y, rfl⟩ := exists_incl_eq hR m hu
        obtain ⟨z, rfl⟩ := exists_incl_eq hR m hv
        refine mul y z g ?_
        rcases hg with rfl | rfl
        exacts [(last m rfl).1, (last m rfl).2]
    | zero => exact hzero
    | add p q _ _ hp hq => exact add p q hp hq
    | smul c p _ hp => exact smul c p hp

/-- **Induction from the left.** A linear property of the elements of a level holds for all of
them if it holds for the unit and for the two generators at the first boundary and is stable
under multiplication on either side by the generators at the other boundaries. -/
theorem induction_first (hR : BlockRelations a b) (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    {C : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1) → Prop}
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (c : ℂ) x, C x → C (c • x)) (one : C 1)
    (first : 0 < n → C (normE a b (n + 1) 0) ∧ C (normF a b (n + 1) 0))
    (mul : ∀ j, 1 ≤ j → j < n → ∀ g, (g = normE a b (n + 1) j ∨ g = normF a b (n + 1) j) →
      ∀ x, C x → C (g * x) ∧ C (x * g))
    (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1)) : C x := by
  have hzero : C 0 := by simpa using smul 0 1 one
  have hgen := hR.generate (n + 1)
  rw [Nat.add_sub_cancel] at hgen
  have hset : FussCatalanWords.gens (fun i => normE a b (n + 1) (n - 1 - i))
      (fun i => normF a b (n + 1) (n - 1 - i)) n =
      FussCatalanWords.gens (normE a b (n + 1)) (normF a b (n + 1)) n := by
    ext g
    constructor
    · rintro ⟨i, hi, hg⟩
      exact ⟨n - 1 - i, by omega, hg⟩
    · rintro ⟨i, hi, hg⟩
      refine ⟨n - 1 - i, by omega, ?_⟩
      beta_reduce
      rwa [show n - 1 - (n - 1 - i) = i by omega]
  have hx : x ∈ FussCatalanWords.wordAlg ℂ (fun i => normE a b (n + 1) (n - 1 - i))
      (fun i => normF a b (n + 1) (n - 1 - i)) n := by
    rw [FussCatalanWords.wordAlg, hset, ← FussCatalanWords.wordAlg, hgen]
    exact Algebra.mem_top
  rcases n with _ | m
  · rw [FussCatalanWords.wordAlg, show FussCatalanWords.gens (fun i => normE a b 1 (0 - 1 - i))
      (fun i => normF a b 1 (0 - 1 - i)) 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => j.not_lt_zero hj, Algebra.adjoin_empty,
      Algebra.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul r 1 one
  · have hm : ∀ u ∈ FussCatalanWords.wordAlg ℂ (fun i => normE a b (m + 2) (m + 1 - 1 - i))
        (fun i => normF a b (m + 2) (m + 1 - 1 - i)) m,
        ∀ z, C z → C (u * z) ∧ C (z * u) := by
      intro u hu
      induction hu using Algebra.adjoin_induction with
      | mem g hg =>
        obtain ⟨i, hi, hg⟩ := hg
        exact mul _ (by omega) (by omega) g hg
      | algebraMap r =>
        intro z hz
        rw [← Algebra.commutes r z, ← Algebra.smul_def]
        exact ⟨smul r z hz, smul r z hz⟩
      | add p q _ _ hp hq =>
        intro z hz
        rw [add_mul, mul_add]
        exact ⟨add _ _ (hp z hz).1 (hq z hz).1, add _ _ (hp z hz).2 (hq z hz).2⟩
      | mul p q _ _ hp hq =>
        intro z hz
        rw [mul_assoc, ← mul_assoc z p q]
        exact ⟨(hp _ (hq z hz).1).1, (hq _ (hp z hz).2).2⟩
    have hred := (isFamily_norm_rev ha hb (m + 1)).mem_reduced m (Nat.lt_succ_self m) x hx
    clear hx
    induction hred using Submodule.span_induction with
    | mem z hz =>
      rcases hz with hz | ⟨g, hg, u, hu, v, hv, rfl⟩
      · simpa using (hm z hz 1 one).1
      · refine (hm v hv _ ((hm u hu g ?_).1)).2
        simp only [Nat.add_sub_cancel, Nat.sub_self] at hg
        rcases hg with rfl | rfl
        exacts [(first m.succ_pos).1, (first m.succ_pos).2]
    | zero => exact hzero
    | add p q _ _ hp hq => exact add p q hp hq
    | smul c p _ hp => exact smul c p hp

end Intermediate

end Subfactor
