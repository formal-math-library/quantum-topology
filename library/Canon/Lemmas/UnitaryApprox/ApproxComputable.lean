import Canon.Lemmas.UnitaryApprox.Numeric
import Canon.Lemmas.Complexity.PolyTime.Pi

/-!
# Complex numbers approximated in polynomial time

Closure properties of `UnitaryApprox.IsApproxComputable`, the complex numbers that a machine
approximates to within `2⁻ᵖ` by a Gaussian integer over a positive denominator in time
polynomial in `p`: the Gaussian rationals, opposites, conjugates, sums and multiples by `i`. A
matrix with such entries is approximated by matrices of Gaussian integers over one shared
denominator (`UnitaryApprox.IsApproxComputable.exists_numMat`).
-/

namespace UnitaryApprox

open Complexity

/-- A Gaussian integer over a positive denominator is approximated in polynomial time, by
itself. -/
theorem isApproxComputable_natGauss_div (g : NatGauss) {d : ℕ} (hd : 0 < d) :
    IsApproxComputable (g.val / (d : ℂ)) := by
  refine ⟨fun _ => (g, d), polyTime_const _, fun p => ⟨hd, ?_⟩⟩
  rw [sub_self, norm_zero]
  positivity

/-- A natural number is approximated in polynomial time. -/
theorem isApproxComputable_natCast (n : ℕ) : IsApproxComputable (n : ℂ) := by
  have h := isApproxComputable_natGauss_div (NatGauss.ofNat n) one_pos
  rwa [NatGauss.val_ofNat, Nat.cast_one, div_one] at h

/-- The number zero is approximated in polynomial time. -/
theorem isApproxComputable_zero : IsApproxComputable 0 := by
  have h := isApproxComputable_natCast 0
  rwa [Nat.cast_zero] at h

/-- The number one is approximated in polynomial time. -/
theorem isApproxComputable_one : IsApproxComputable 1 := by
  have h := isApproxComputable_natCast 1
  rwa [Nat.cast_one] at h

/-- The opposite of a number approximated in polynomial time. -/
theorem IsApproxComputable.neg {z : ℂ} (hz : IsApproxComputable z) : IsApproxComputable (-z) := by
  obtain ⟨f, hf, hfz⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F : List Unit → NatGauss × ℕ, F = fun l => f l.length := ⟨_, rfl⟩
  rw [← hF] at hf
  refine ⟨fun p => ((f p).1.neg, (f p).2), ?_, fun p => ⟨(hfz p).1, ?_⟩⟩
  · have h : PolyTime fun l : List Unit => ((F l).1.neg, (F l).2) := by fun_prop
    rw [hF] at h
    exact h
  · have h := (hfz p).2
    rw [← norm_neg] at h
    refine le_of_eq_of_le (congrArg norm ?_) h
    rw [NatGauss.val_neg]
    ring

/-- The complex conjugate of a number approximated in polynomial time. -/
theorem IsApproxComputable.star {z : ℂ} (hz : IsApproxComputable z) :
    IsApproxComputable (star z) := by
  obtain ⟨f, hf, hfz⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F : List Unit → NatGauss × ℕ, F = fun l => f l.length := ⟨_, rfl⟩
  rw [← hF] at hf
  refine ⟨fun p => ((f p).1.conj, (f p).2), ?_, fun p => ⟨(hfz p).1, ?_⟩⟩
  · have h : PolyTime fun l : List Unit => ((F l).1.conj, (F l).2) := by fun_prop
    rw [hF] at h
    exact h
  · have h := (hfz p).2
    rw [← norm_star] at h
    refine le_of_eq_of_le (congrArg norm ?_) h
    rw [NatGauss.val_conj, star_sub, star_div₀]
    simp only [Complex.star_def, Complex.conj_natCast]

/-- The product with the imaginary unit of a number approximated in polynomial time. -/
theorem IsApproxComputable.mul_I {z : ℂ} (hz : IsApproxComputable z) :
    IsApproxComputable (z * Complex.I) := by
  obtain ⟨f, hf, hfz⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F : List Unit → NatGauss × ℕ, F = fun l => f l.length := ⟨_, rfl⟩
  rw [← hF] at hf
  refine ⟨fun p => ((f p).1.mul NatGauss.unitI, (f p).2), ?_, fun p => ⟨(hfz p).1, ?_⟩⟩
  · have h : PolyTime fun l : List Unit => ((F l).1.mul NatGauss.unitI, (F l).2) := by fun_prop
    rw [hF] at h
    exact h
  · have h := (hfz p).2
    have e : ((f p).1.mul NatGauss.unitI).val / ((f p).2 : ℂ) - z * Complex.I =
        ((f p).1.val / ((f p).2 : ℂ) - z) * Complex.I := by
      rw [NatGauss.val_mul, NatGauss.val_unitI]
      ring
    rw [e, norm_mul, Complex.norm_I, mul_one]
    exact h

/-- The sum of two numbers approximated in polynomial time. -/
theorem IsApproxComputable.add {z w : ℂ} (hz : IsApproxComputable z)
    (hw : IsApproxComputable w) : IsApproxComputable (z + w) := by
  obtain ⟨f, hf, hfz⟩ := hz
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨F, hF⟩ : ∃ F : List Unit → NatGauss × ℕ, F = fun l => f l.length := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : List Unit → NatGauss × ℕ, G = fun l => g l.length := ⟨_, rfl⟩
  rw [← hF] at hf
  rw [← hG] at hg
  refine ⟨fun p => (((f (p + 1)).1.mul (NatGauss.ofNat (g (p + 1)).2)).add
    ((g (p + 1)).1.mul (NatGauss.ofNat (f (p + 1)).2)), (f (p + 1)).2 * (g (p + 1)).2), ?_,
    fun p => ⟨Nat.mul_pos (hfz (p + 1)).1 (hgw (p + 1)).1, ?_⟩⟩
  · have h : PolyTime fun l : List Unit =>
        (((F (() :: l)).1.mul (NatGauss.ofNat (G (() :: l)).2)).add
          ((G (() :: l)).1.mul (NatGauss.ofNat (F (() :: l)).2)),
          (F (() :: l)).2 * (G (() :: l)).2) := by
      fun_prop
    rw [hF, hG] at h
    exact h
  · have h1 := (hfz (p + 1)).2
    have h2 := (hgw (p + 1)).2
    have hd1 : ((f (p + 1)).2 : ℂ) ≠ 0 := by exact_mod_cast (hfz (p + 1)).1.ne'
    have hd2 : ((g (p + 1)).2 : ℂ) ≠ 0 := by exact_mod_cast (hgw (p + 1)).1.ne'
    have e : (((f (p + 1)).1.mul (NatGauss.ofNat (g (p + 1)).2)).add
          ((g (p + 1)).1.mul (NatGauss.ofNat (f (p + 1)).2))).val /
          (((f (p + 1)).2 * (g (p + 1)).2 : ℕ) : ℂ) - (z + w) =
        ((f (p + 1)).1.val / ((f (p + 1)).2 : ℂ) - z) +
          ((g (p + 1)).1.val / ((g (p + 1)).2 : ℂ) - w) := by
      rw [NatGauss.val_add, NatGauss.val_mul, NatGauss.val_mul, NatGauss.val_ofNat,
        NatGauss.val_ofNat, Nat.cast_mul]
      field_simp
      ring
    rw [e]
    calc ‖((f (p + 1)).1.val / ((f (p + 1)).2 : ℂ) - z) +
          ((g (p + 1)).1.val / ((g (p + 1)).2 : ℂ) - w)‖
        ≤ (2⁻¹ : ℝ) ^ (p + 1) + 2⁻¹ ^ (p + 1) := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 2⁻¹ ^ p := by
          rw [pow_succ]
          ring

/-- A rational number is approximated in polynomial time. -/
theorem isApproxComputable_ratCast (q : ℚ) : IsApproxComputable (q : ℂ) := by
  have e : (q : ℂ) = ((q.num : ℤ) : ℂ) / ((q.den : ℕ) : ℂ) := by
    rw [Rat.cast_def]
  rw [e]
  rcases Int.natAbs_eq q.num with h | h
  · have h1 := isApproxComputable_natGauss_div (NatGauss.ofNat q.num.natAbs) q.den_pos
    rw [NatGauss.val_ofNat] at h1
    rw [h, Int.cast_natCast]
    exact h1
  · have h1 := (isApproxComputable_natGauss_div (NatGauss.ofNat q.num.natAbs) q.den_pos).neg
    rw [NatGauss.val_ofNat] at h1
    rw [h, Int.cast_neg, Int.cast_natCast, neg_div]
    exact h1

/-- A matrix all of whose entries are approximated in polynomial time is approximated in
polynomial time by matrices of Gaussian integers over one shared denominator: the numerator of
an entry is multiplied by the denominators of all the other entries. -/
theorem IsApproxComputable.exists_numMat {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : ∀ i k, IsApproxComputable (A i k)) :
    ∃ F : ℕ → NumMat ι, PolyTime (fun l : List Unit => F l.length) ∧
      ∀ p, 0 < (F p).2 ∧ ∀ i k, ‖(F p).val i k - A i k‖ ≤ 2⁻¹ ^ p := by
  choose f hf hfA using hA
  obtain ⟨E, hE⟩ : ∃ E : List Unit → ι → ι → NatGauss × ℕ, E = fun l i k => f i k l.length :=
    ⟨_, rfl⟩
  have hP : PolyTime E := by
    rw [hE]
    exact PolyTime.pi fun i => PolyTime.pi fun k => hf i k
  refine ⟨fun p => (fun i k => (f i k p).1.mul
      (NatGauss.ofNat (∏ x ∈ Finset.univ.erase (i, k), (f x.1 x.2 p).2)),
    ∏ x : ι × ι, (f x.1 x.2 p).2), ?_, fun p => ⟨?_, fun i k => ?_⟩⟩
  · have h : PolyTime fun l : List Unit =>
        ((fun i k => (E l i k).1.mul
          (NatGauss.ofNat (∏ x ∈ Finset.univ.erase (i, k), (E l x.1 x.2).2)) :
            ι → ι → NatGauss),
          ∏ x : ι × ι, (E l x.1 x.2).2) := by
      fun_prop
    rw [hE] at h
    exact h
  · exact Finset.prod_pos fun x _ => (hfA x.1 x.2 p).1
  · have hd : ∀ x : ι × ι, ((f x.1 x.2 p).2 : ℂ) ≠ 0 := fun x => by
      exact_mod_cast (hfA x.1 x.2 p).1.ne'
    have hprod : (∏ x ∈ Finset.univ.erase (i, k), ((f x.1 x.2 p).2 : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => hd x
    have e : (((f i k p).1.mul
          (NatGauss.ofNat (∏ x ∈ Finset.univ.erase (i, k), (f x.1 x.2 p).2))).val /
          ((∏ x : ι × ι, (f x.1 x.2 p).2 : ℕ) : ℂ)) = (f i k p).1.val / ((f i k p).2 : ℂ) := by
      rw [NatGauss.val_mul, NatGauss.val_ofNat,
        ← Finset.mul_prod_erase Finset.univ (fun x : ι × ι => (f x.1 x.2 p).2)
          (Finset.mem_univ (i, k))]
      push_cast
      rw [mul_div_mul_right _ _ hprod]
    rw [NumMat.val_apply]
    change ‖((f i k p).1.mul
          (NatGauss.ofNat (∏ x ∈ Finset.univ.erase (i, k), (f x.1 x.2 p).2))).val /
          ((∏ x : ι × ι, (f x.1 x.2 p).2 : ℕ) : ℂ) - A i k‖ ≤ 2⁻¹ ^ p
    rw [e]
    exact (hfA i k p).2

end UnitaryApprox
