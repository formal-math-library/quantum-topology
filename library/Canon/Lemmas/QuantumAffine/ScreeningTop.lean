import Canon.Lemmas.QuantumAffine.ScreeningKernel
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Highest monomials in the kernel of a screening operator

An element of the kernel of the screening operator along an orbit has no highest monomial with a
negative exponent on the orbit. Here "higher" means differing by a nonempty sum of the exponents
`A` of the orbit; a group of weights in which all of these have one weight `α` of infinite order
makes this a strict order.
-/

open AddMonoidAlgebra

namespace QuantumAffine

variable {M P : Type*} [AddCommGroup M] [AddCommGroup P]

/-- A polynomial is unitriangular at `m` when it is the monomial `m` plus monomials whose
differences from `m` lie in `Γ`. -/
def IsUnitriangular (Γ : AddSubsemigroup M) (m : M) (Q : AddMonoidAlgebra ℚ M) : Prop :=
  Q - single m 1 ∈ supported ℚ ℚ {x | m - x ∈ Γ}

/-- Unitriangular polynomials multiply. -/
theorem IsUnitriangular.mul {Γ : AddSubsemigroup M} {m m' : M} {Q Q' : AddMonoidAlgebra ℚ M}
    (h : IsUnitriangular Γ m Q) (h' : IsUnitriangular Γ m' Q') :
    IsUnitriangular Γ (m + m') (Q * Q') := by
  classical
  unfold IsUnitriangular at *
  rw [show Q * Q' - single (m + m') 1 =
      single m 1 * (Q' - single m' 1) + (Q - single m 1) * single m' 1 +
        (Q - single m 1) * (Q' - single m' 1) by
    rw [show (single (m + m') (1 : ℚ) : AddMonoidAlgebra ℚ M) = single m 1 * single m' 1 by
      simp [single_mul_single]]
    ring]
  have key : ∀ A B : AddMonoidAlgebra ℚ M, (∀ x ∈ A.coeff.support, ∀ y ∈ B.coeff.support,
      (m + m') - (x + y) ∈ Γ) →
      A * B ∈ supported ℚ ℚ {x | m + m' - x ∈ Γ} := by
    intro A B hAB x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset A B hx)
    exact hAB a ha b hb
  have hone : ∀ {m x : M}, x ∈ (single m (1 : ℚ) : AddMonoidAlgebra ℚ M).coeff.support → x = m :=
    fun hx => Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine key _ _ fun x hx y hy => ?_
    rw [hone hx, add_sub_add_comm, sub_self, zero_add]
    exact h' hy
  · refine key _ _ fun x hx y hy => ?_
    rw [hone hy, add_sub_add_comm, sub_self, add_zero]
    exact h hx
  · refine key _ _ fun x hx y hy => ?_
    rw [add_sub_add_comm]
    exact Γ.add_mem (h hx) (h' hy)

/-- An element of the kernel of the screening operator along an orbit has, for each of its
monomials with a negative exponent on the orbit, a monomial above it by a nonempty sum of the
exponents `A` of the orbit. -/
theorem exists_higher_of_screening {N : ℕ} (π : ℕ → M →+ ℤ) (y a : ℕ → M)
    (hπy : ∀ k ≤ N, ∀ l ≤ N, π k (y l) = if k = l then 1 else 0)
    (hπa : ∀ k ≤ N, ∀ l < N, π k (a l) = 0) (wt : M →+ P) (α : P)
    (hα : ∀ n : ℤ, n • α = 0 → n = 0)
    (hwt : ∀ k < N, wt (y k + y (k + 1) + a k) = α) {F : AddMonoidAlgebra ℚ M}
    (hF : logDerivation (screeningLog π y a N) F = 0) {q : M} (hq : F.coeff q ≠ 0)
    (hneg : ∃ k ≤ N, π k q < 0) :
    ∃ q', F.coeff q' ≠ 0 ∧
      q' - q ∈ AddSubsemigroup.closure ((fun k => y k + y (k + 1) + a k) '' {k | k < N}) := by
  classical
  set Γ := AddSubsemigroup.closure ((fun k => y k + y (k + 1) + a k) '' {k | k < N}) with hΓ
  have hdeg : ∀ x ∈ Γ, ∃ j : ℕ, 0 < j ∧ wt x = j • α := fun x hx => by
    induction hx using AddSubsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact ⟨1, Nat.one_pos, by rw [one_nsmul, hwt k hk]⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨i, hi, hwi⟩ := hx
      obtain ⟨j, -, hwj⟩ := hx'
      exact ⟨i + j, by omega, by rw [map_add, hwi, hwj, add_nsmul]⟩
  let lead : AddSubmonoid M :=
    { carrier := {m | ∀ k ≤ N, 0 ≤ π k m}
      zero_mem' := fun k _ => by simp
      add_mem' := fun hx hy k hk => by rw [map_add]; exact add_nonneg (hx k hk) (hy k hk) }
  let bin : ℕ → AddMonoidAlgebra ℚ M := fun k =>
    single (y k) 1 + single (-(y (k + 1) + a k)) 1
  let pr : M →+ M := AddMonoidHom.id M -
    ∑ k ∈ Finset.range N, ((zmultiplesHom M) (y k)).comp (π k)
  let T : M → AddMonoidAlgebra ℚ M := fun m =>
    single (pr m) 1 * ∏ k ∈ Finset.range N, bin k ^ (π k m).toNat
  have hpr : ∀ m, pr m = m - ∑ k ∈ Finset.range N, π k m • y k := fun m => by simp [pr]
  have hbin : ∀ k < N, IsUnitriangular Γ (y k) (bin k) := by
    intro k hk x hx
    simp only [bin, add_sub_cancel_left] at hx
    rw [Finset.mem_coe] at hx
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    exact AddSubsemigroup.subset_closure ⟨k, hk, by abel_nf⟩
  have hone : IsUnitriangular Γ 0 (1 : AddMonoidAlgebra ℚ M) := by
    simp [IsUnitriangular, one_def]
  have hT : ∀ m ∈ lead, IsUnitriangular Γ m (T m) := by
    intro m hm
    have hpow : ∀ k < N, ∀ e : ℕ, IsUnitriangular Γ (e • y k) (bin k ^ e) := by
      intro k hk e
      induction e with
      | zero => simpa using hone
      | succ e ih => rw [succ_nsmul, pow_succ]; exact ih.mul (hbin k hk)
    have hprod : ∀ s ⊆ Finset.range N, IsUnitriangular Γ
        (∑ k ∈ s, (π k m).toNat • y k) (∏ k ∈ s, bin k ^ (π k m).toNat) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using hone
      | insert k s hks ih =>
        rw [Finset.sum_insert hks, Finset.prod_insert hks]
        exact (hpow k (Finset.mem_range.mp (hs (Finset.mem_insert_self k s))) _).mul
          (ih ((Finset.subset_insert k s).trans hs))
    have hsingle : IsUnitriangular Γ (pr m) (single (pr m) 1) := by simp [IsUnitriangular]
    have hm' : pr m + ∑ k ∈ Finset.range N, (π k m).toNat • y k = m := by
      rw [hpr, Finset.sum_congr rfl fun k hk => show (π k m).toNat • y k = π k m • y k by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (hm k (Finset.mem_range.mp hk).le)],
        sub_add_cancel]
    simpa only [hm'] using hsingle.mul (hprod _ subset_rfl)
  let S := Submodule.span ℚ (Set.range fun m : lead => T m)
  have hmul : ∀ A B, A ∈ S → B ∈ S → A * B ∈ S := by
    intro A B hA hB
    have hAB : A * B ∈ S * S := Submodule.mul_mem_mul hA hB
    rw [Submodule.span_mul_span] at hAB
    refine Submodule.span_le.mpr ?_ hAB
    rintro _ ⟨_, ⟨⟨m, hm⟩, rfl⟩, _, ⟨⟨m', hm'⟩, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨m + m', lead.add_mem hm hm'⟩, ?_⟩
    show T (m + m') = T m * T m'
    simp only [T]
    rw [map_add, show (single (pr m + pr m') (1 : ℚ) : AddMonoidAlgebra ℚ M) =
      single (pr m) 1 * single (pr m') 1 by simp [single_mul_single],
      Finset.prod_congr rfl fun k hk => show bin k ^ (π k (m + m')).toNat =
        bin k ^ (π k m).toNat * bin k ^ (π k m').toNat by
          rw [map_add, Int.toNat_add (hm k (Finset.mem_range.mp hk).le)
            (hm' k (Finset.mem_range.mp hk).le), pow_add],
      Finset.prod_mul_distrib]
    ring
  have hS : Algebra.adjoin ℚ (screeningGenerators π y a N) ≤
      S.toSubalgebra (Submodule.subset_span ⟨⟨0, lead.zero_mem⟩, by simp [T, one_def]⟩) hmul := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩)
    · refine Submodule.subset_span ⟨⟨u, fun l hl => (hu l hl).ge⟩, ?_⟩
      show single (pr u) 1 * ∏ l ∈ Finset.range N, bin l ^ (π l u).toNat = single u 1
      rw [hpr, Finset.sum_eq_zero fun l hl => by
          rw [hu l (Finset.mem_range.mp hl).le, zero_zsmul],
        Finset.prod_eq_one fun l hl => by
          rw [hu l (Finset.mem_range.mp hl).le, Int.toNat_zero, pow_zero],
        sub_zero, mul_one]
    · simp only [Set.mem_ofPred_eq] at hk
      have hlead : y k ∈ lead := fun l hl => by
        rw [hπy l hl k hk.le]; split_ifs <;> norm_num
      refine Submodule.subset_span ⟨⟨y k, hlead⟩, ?_⟩
      show single (pr (y k)) 1 * ∏ l ∈ Finset.range N, bin l ^ (π l (y k)).toNat = bin k
      rw [hpr, Finset.sum_eq_single k
          (fun l hl hne => by
            rw [hπy l (Finset.mem_range.mp hl).le k hk.le, if_neg hne, zero_zsmul])
          (fun h => absurd (Finset.mem_range.mpr hk) h),
        Finset.prod_eq_single k
          (fun l hl hne => by
            rw [hπy l (Finset.mem_range.mp hl).le k hk.le, if_neg hne, Int.toNat_zero, pow_zero])
          (fun h => absurd (Finset.mem_range.mpr hk) h),
        hπy k hk.le k hk.le, if_pos rfl]
      simp [← one_def]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (Submodule.mem_toSubalgebra.mp (hS (mem_adjoin_of_logDerivation_eq_zero N π y a hπy hπa F hF)))
  have hcoeff : ∀ x, F.coeff x = ∑ m ∈ c.support, c m * (T m).coeff x := fun x => by
    rw [← hc, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun m _ => by simp
  have hTcoeff : ∀ (m : lead) (x : M), (T m).coeff x ≠ 0 →
      x = m ∨ (m : M) - x ∈ Γ := by
    intro m x hx
    by_contra h
    push Not at h
    refine h.2 (hT m m.2 (Finsupp.mem_support_iff.mpr ?_))
    change ((T m) - single (m : M) 1).coeff x ≠ 0
    rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_eq_of_ne h.1, sub_zero]
    exact hx
  have hinj : ∀ {i j : ℕ}, i • α = j • α → i = j := by
    intro i j h
    have := hα ((i : ℤ) - j) (by rw [sub_smul, natCast_zsmul, natCast_zsmul, h, sub_self])
    omega
  obtain ⟨m, hm, hTm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hcoeff q).symm ▸ hq)
  have hmq : (m : M) - q ∈ Γ := (hTcoeff m q (right_ne_zero_of_mul hTm)).resolve_left fun h => by
    obtain ⟨k, hk, hlt⟩ := hneg
    exact hlt.not_ge (h ▸ m.2 k hk)
  let deg : lead → ℕ := fun m =>
    if h : ∃ j : ℕ, wt ((m : M) - q) = j • α then Nat.find h else 0
  have hdeg' : ∀ (m : lead) (j : ℕ), wt ((m : M) - q) = j • α → deg m = j := fun m j hj => by
    have hex : ∃ j : ℕ, wt ((m : M) - q) = j • α := ⟨j, hj⟩
    simp only [deg, dif_pos hex]
    exact hinj ((Nat.find_spec hex).symm.trans hj)
  obtain ⟨m₁, hm₁, hmax⟩ := (c.support.filter fun m : lead => (m : M) - q ∈ Γ).exists_max_image
    deg ⟨m, Finset.mem_filter.mpr ⟨hm, hmq⟩⟩
  obtain ⟨hm₁, hm₁q⟩ := Finset.mem_filter.mp hm₁
  refine ⟨m₁, ?_, hm₁q⟩
  rw [hcoeff, Finset.sum_eq_single m₁]
  · have h1 : (T m₁).coeff (m₁ : M) = 1 := by
      have : (m₁ : M) - m₁ ∉ Γ := fun hΓ' => by
        obtain ⟨j, hj, hw⟩ := hdeg _ hΓ'
        exact hj.ne' (hinj (j := 0) (by simpa using hw.symm))
      have h := (mem_supported'.mp (hT m₁ m₁.2)) _ this
      rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_eq_same, sub_eq_zero] at h
      exact h
    rw [h1, mul_one]
    exact Finsupp.mem_support_iff.mp hm₁
  · intro m₂ hm₂ hne
    by_contra hne0
    rcases hTcoeff m₂ _ (right_ne_zero_of_mul hne0) with h | h
    · exact hne (Subtype.ext h.symm)
    · have h₂q : (m₂ : M) - q ∈ Γ := by
        simpa only [sub_add_sub_cancel] using Γ.add_mem h hm₁q
      obtain ⟨i, hi, hwi⟩ := hdeg _ h
      obtain ⟨j, -, hwj⟩ := hdeg _ hm₁q
      have h2 := hdeg' m₂ (i + j)
        (by rw [← sub_add_sub_cancel, map_add, hwi, hwj, add_nsmul])
      have h1 := hdeg' m₁ j hwj
      have := hmax m₂ (Finset.mem_filter.mpr ⟨hm₂, h₂q⟩)
      omega
  · exact fun h => absurd hm₁ h

end QuantumAffine
