/-
The quantum dilogarithm by its difference equation, and the maps on extensions by logarithms.
-/
import Canon.StatementNotions.ClusterRealisation.LogExtension

/-!
# The difference equation of the quantum dilogarithm

The infinite product `Ψ(u) = 1 / ((1 + q u) (1 + q³ u) ⋯)` satisfies `Ψ(q² u) = (1 + q u) Ψ(u)`.
With the constant term `1` this equation determines a series in `t` for `u = x t`.  An algebra map
on the extension by logarithms is determined by what it does to the algebra and to the functions.

## Main results

* `StatementNotions.ClusterRealisation.eq_quantumDilog_single_iff`
* `StatementNotions.ClusterRealisation.coeff_seriesMap_eq`
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {q : kˣ} {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The quantum dilogarithm of `x t`, coefficient by coefficient. -/
theorem coeff_quantumDilog_single (x : A) (m : ℕ) :
    (quantumDilog q (HahnSeries.single 1 x)).coeff m = dilogCoeff (q : k) m • x ^ m := by
  show (if (0 : ℤ) ≤ m then ∑ j ∈ Finset.range ((m : ℤ).toNat + 1),
    dilogCoeff (q : k) j • (HahnSeries.single (1 : ℤ) x ^ j).coeff m else 0) = _
  rw [if_pos (Int.natCast_nonneg m), Finset.sum_eq_single_of_mem m (by simp) fun j _ hj => ?_]
  · rw [HahnSeries.single_pow, nsmul_one]
    simp
  · rw [HahnSeries.single_pow, nsmul_one, HahnSeries.coeff_single_of_ne (by simpa using hj.symm),
      smul_zero]

/-- The recursion of the coefficients. -/
theorem dilogCoeff_recursion (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1) (m : ℕ) :
    ((q : k) ^ (2 * (m + 1)) - 1) * dilogCoeff (q : k) (m + 1) = q * dilogCoeff (q : k) m := by
  have h : 1 - (q : k) ^ (2 * (m + 1)) ≠ 0 := sub_ne_zero.2 (hq _ m.succ_pos).symm
  unfold dilogCoeff
  rw [Finset.prod_range_succ, pow_succ, ← neg_sub, mul_div_assoc']
  field_simp

/-- **The difference equation of the quantum dilogarithm.**  A Laurent series `f` in `t` is `Ψ(x t)`
exactly if it has no terms of negative degree, the constant term `1`, and
`f(q² t) = (1 + q x t) f(t)`. -/
theorem eq_quantumDilog_single_iff (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1) (x : A)
    (f : HahnSeries ℤ A) :
    f = quantumDilog q (HahnSeries.single 1 x) ↔
      (∀ d < 0, f.coeff d = 0) ∧ f.coeff 0 = 1 ∧
        ∀ d : ℤ, ((q ^ (2 * d) : kˣ) : k) • f.coeff d =
          f.coeff d + (q : k) • (x * f.coeff (d - 1)) := by
  have hneg : ∀ d < 0, (quantumDilog q (HahnSeries.single 1 x)).coeff d = 0 := fun d hd =>
    if_neg (not_le.2 hd)
  have h0 : (quantumDilog q (HahnSeries.single 1 x)).coeff 0 = 1 := by
    have := coeff_quantumDilog_single (q := q) x 0
    simpa [dilogCoeff] using this
  have hpow : ∀ m : ℕ, ((q ^ (2 * ((m + 1 : ℕ) : ℤ)) : kˣ) : k) = (q : k) ^ (2 * (m + 1)) :=
    fun m => by
      rw [show (2 * ((m + 1 : ℕ) : ℤ)) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val]
  constructor
  · rintro rfl
    refine ⟨hneg, h0, fun d => ?_⟩
    rcases lt_or_ge d 0 with hd | hd
    · rw [hneg d hd, hneg (d - 1) (by omega)]
      simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      rcases m with _ | m
      · rw [Int.ofNat_zero, hneg (0 - 1) (by omega)]
        simp
      · rw [hpow, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, coeff_quantumDilog_single,
          coeff_quantumDilog_single, mul_smul_comm, ← pow_succ', smul_smul, smul_smul, ← add_smul]
        congr 1
        linear_combination dilogCoeff_recursion hq m
  · rintro ⟨h₁, h₂, h₃⟩
    refine HahnSeries.ext (funext fun d => ?_)
    rcases lt_or_ge d 0 with hd | hd
    · rw [h₁ d hd, hneg d hd]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      induction m with
      | zero => exact h₂.trans h0.symm
      | succ m ih =>
        have h := h₃ (m + 1 : ℕ)
        rw [hpow, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring,
          ih (Int.natCast_nonneg m), coeff_quantumDilog_single, mul_smul_comm, ← pow_succ',
          smul_smul, ← dilogCoeff_recursion hq, mul_smul] at h
        rw [coeff_quantumDilog_single]
        refine smul_right_injective A (sub_ne_zero.2 (hq (m + 1) m.succ_pos)) ?_
        show _ • f.coeff _ = _ • _
        rw [sub_smul, one_smul, h, add_sub_cancel_left]

/-- **The maps on series over extensions by logarithms.**  An algebra map `g` that is `φ` on the
algebra and keeps the functions of the logarithms gives `seriesMap φ`, coefficient by coefficient;
so there is only one. -/
theorem coeff_seriesMap_eq {n : ℕ} {K K' : Fin n → A} (φ : A →ₐ[k] B)
    {g : LogExtension q K K' →ₐ[k] LogExtension q (φ ∘ K) (φ ∘ K')}
    (hg : ∀ x, g (.of q K K' x) = .of q _ _ (φ x))
    (hg' : ∀ f, g (.ofFun q K K' f) = .ofFun q _ _ f)
    (s : HahnSeries ℤ (LogExtension q K K')) (d : ℤ) :
    (LogExtension.seriesMap φ s).coeff d = g (s.coeff d) := by
  have h : LogExtension.map φ = g := by
    refine RingQuot.ringQuot_ext' k (s := LogRel q K K') _ _
      (FreeAlgebra.hom_ext (funext fun z => ?_))
    have e : LogExtension.map φ (RingQuot.mkAlgHom k (LogRel q K K') (FreeAlgebra.ι k z)) =
        Sum.elim (LogExtension.of q (φ ∘ K) (φ ∘ K') ∘ φ)
          (LogExtension.ofFun q (φ ∘ K) (φ ∘ K')) z :=
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    rcases z with x | f
    · exact e.trans (hg x).symm
    · exact e.trans (hg' f).symm
  exact DFunLike.congr_fun h _

end StatementNotions.ClusterRealisation
