import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalHom
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series

/-!
# Completeness of the quantum group and maps to series

Over any commutative `ℚ`-algebra `U_ℏ` is `ℏ`-adically separated and complete and its reduction
modulo `ℏ` is the classical limit. A solution of the relations by series over the classical limit,
congruent to the generators modulo `ℏ`, therefore gives an isomorphism of `U_ℏ` with these series.

## Main statements

* `Canon.FormalQuantumGroup.eq_zero_of_forall_parameter_pow`,
  `Canon.FormalQuantumGroup.exists_parameter_sum`
* `Canon.FormalQuantumGroup.seriesEquiv`: the isomorphism of a solution.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

section Hom

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- An algebra map of series that fixes `X` is determined by its values on constants. -/
theorem seriesHom_ext (F G : PowerSeries A →ₐ[k] PowerSeries B) (hC : ∀ a, F (C a) = G (C a))
    (hF : F X = X) (hG : G X = X) : F = G := by
  refine AlgHom.ext fun u ↦ PowerSeries.ext fun N ↦ ?_
  induction N generalizing u with
  | zero =>
    rw [eq_X_mul_shift_add_const u, map_add F, map_add G, map_mul, map_mul, hF, hG, hC, map_add,
      map_add, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ N ih =>
    rw [eq_X_mul_shift_add_const u, map_add F, map_add G, map_mul, map_mul, hF, hG, hC, map_add,
      map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]

end Hom

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

variable (a d) in
/-- The parameter `ℏ` in the quantum group. -/
def parameter : FormalQuantumGroup a d := mk a d X

/-- The quotient map is onto. -/
theorem mk_surjective : Function.Surjective (mk a d) :=
  RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)

/-- The parameter is central. -/
theorem commute_parameter (x : FormalQuantumGroup a d) : Commute (parameter a d) x := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  exact ((PowerSeries.commute_X u).symm).map (mk a d)

/-- The parameter goes to zero in the classical limit. -/
theorem classicalHom_parameter : classicalHom a d (parameter a d) = 0 := by
  rw [parameter, classicalHom_mk]; simp

/-- `U_ℏ` is `ℏ`-adically separated. -/
theorem eq_zero_of_forall_parameter_pow (x : FormalQuantumGroup a d)
    (h : ∀ N : ℕ, ∃ y, x = parameter a d ^ N * y) : x = 0 := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  obtain ⟨y, hy⟩ := h N
  obtain ⟨v, rfl⟩ := mk_surjective y
  rw [parameter, ← map_pow, ← map_mul, mk_eq_mk_iff] at hy
  have h1 := (TwoSidedIdeal.mem_iInf _).1 hy N
  have h2 : X ^ N * v ∈ TwoSidedIdeal.span ({x | Rel d a x} ∪ {(X : PowerSeries (Free I k)) ^ N}) :=
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl))
  simpa using add_mem h1 h2

/-- `U_ℏ` is `ℏ`-adically complete. -/
theorem exists_parameter_sum (x : ℕ → FormalQuantumGroup a d) :
    ∃ s, ∀ N, ∃ y, s - ∑ n ∈ Finset.range N, parameter a d ^ n * x n = parameter a d ^ N * y := by
  choose v hv using fun n ↦ mk_surjective (x n)
  let s : PowerSeries (Free I k) := .mk fun m ↦ ∑ n ∈ Finset.range (m + 1), coeff (m - n) (v n)
  refine ⟨mk a d s, fun N ↦ ⟨mk a d (.mk fun m ↦
    coeff (m + N) (s - ∑ n ∈ Finset.range N, X ^ n * v n)), ?_⟩⟩
  simp only [parameter, ← hv, ← map_pow, ← map_mul, ← map_sum, ← map_sub]
  congr 1
  ext m
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_mk, Nat.sub_add_cancel (by assumption)]
  · next hm =>
    rw [map_sub, map_sum, coeff_mk, sub_eq_zero]
    refine Finset.sum_congr rfl (fun n _ ↦ rfl) |>.trans ?_
    rw [Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range N)
      (f := fun n ↦ coeff m (X ^ n * v n))
      (Finset.range_subset_range.2 (by omega))
      (fun n _ hn ↦ by
        rw [coeff_X_pow_mul', if_neg]; simpa using hn) |>.symm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [coeff_X_pow_mul', if_pos (by simpa [Nat.lt_succ_iff] using hn)]

/-- The kernel of the classical limit is the multiples of the parameter. -/
theorem exists_eq_parameter_mul {x : FormalQuantumGroup a d} (h : classicalHom a d x = 0) :
    ∃ y, x = parameter a d * y := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [classicalHom_mk] at h
  set J := TwoSidedIdeal.span (coeff 0 '' {r : PowerSeries (Free I k) | Rel d a r})
  let π : Free I k →ₐ[k] J.ringCon.Quotient := J.ringCon.mkₐ k
  have hπ : ∀ y, π y = 0 ↔ y ∈ J := fun y => by
    rw [← map_zero π]
    exact Quotient.eq''.trans ((TwoSidedIdeal.rel_iff _ _ _).trans (by rw [sub_zero]))
  have hlift : ∀ ⦃p q⦄, ClassicalRel a k p q → π p = π q := fun p q hpq => by
    obtain ⟨r, hr, e⟩ := Classical.exists_rel_constantCoeff d hpq
    rw [← sub_eq_zero, ← map_sub, hπ, ← e, ← coeff_zero_eq_constantCoeff_apply]
    exact TwoSidedIdeal.subset_span ⟨r, hr, rfl⟩
  have hmem : constantCoeff u ∈ J :=
    (hπ _).1 (by rw [← Classical.lift_mk π hlift, h, map_zero])
  obtain ⟨r, hr, e⟩ := HAdic.exists_mem_span_coeff_zero hmem
  refine ⟨mk a d (.mk fun p ↦ coeff (p + 1) (u - r)), ?_⟩
  have hr' : mk a d r = 0 := by
    rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
    exact (TwoSidedIdeal.span_le.2 fun w hw ↦ HAdic.subset_closedSpan _ hw) hr
  rw [parameter, ← map_mul, ← sub_zero (mk a d u), ← hr', ← map_sub]
  congr 1
  ext (_ | n)
  · rw [coeff_zero_X_mul, map_sub, e, coeff_zero_eq_constantCoeff_apply, sub_self]
  · rw [coeff_succ_X_mul, coeff_mk]

/-- The reduction is onto. -/
theorem classicalHom_surjective : Function.Surjective (classicalHom a d) := fun x ↦ by
  obtain ⟨u, rfl⟩ := Classical.mk_surjective a k x
  exact ⟨mk a d (C u), by rw [classicalHom_mk, constantCoeff_C]⟩

section Series

variable (ψ : Free I k →ₐ[k] PowerSeries (Classical a k))
  (hrel : ∀ r, Rel d a r → HAdic.extend ψ r = 0)

/-- The homomorphism out of `U_ℏ` given by a solution. -/
def seriesHom : FormalQuantumGroup a d →ₐ[k] PowerSeries (Classical a k) :=
  (definingIdeal a d).ringCon.liftₐ (HAdic.extend ψ) (fun _ _ h ↦
    HAdic.extend_eq_of_sub_mem_closedSpan ψ hrel ((TwoSidedIdeal.rel_iff _ _ _).1 h))

/-- The value on the class of a series. -/
@[simp] theorem seriesHom_mk (u : PowerSeries (Free I k)) :
    seriesHom ψ hrel (mk a d u) = HAdic.extend ψ u := rfl

/-- A solution congruent to the generators is an isomorphism with the series. -/
theorem seriesHom_bijective (hψ : ∀ x, constantCoeff (ψ x) = Classical.mk a k x) :
    Function.Bijective (seriesHom ψ hrel) := by
  have hX : seriesHom ψ hrel (parameter a d) = X := HAdic.extend_X ψ
  have hred : ∀ x, constantCoeff (seriesHom ψ hrel x) = classicalHom a d x := fun x ↦ by
    obtain ⟨u, rfl⟩ := mk_surjective x
    rw [seriesHom_mk, classicalHom_mk, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_zero_extend,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hψ]
  have hcancel : ∀ y : PowerSeries (Classical a k), X * y = 0 → y = 0 := fun y hy ↦
    PowerSeries.ext fun n ↦ by simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hy
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun u ↦ ?_⟩
  · refine eq_zero_of_forall_parameter_pow x fun N ↦ ?_
    suffices ∃ y, x = parameter a d ^ N * y ∧ seriesHom ψ hrel y = 0 from this.imp fun y h ↦ h.1
    induction N with
    | zero => exact ⟨x, by simp, hx⟩
    | succ N ih =>
      obtain ⟨y, rfl, hy⟩ := ih
      obtain ⟨z, rfl⟩ := exists_eq_parameter_mul (x := y) (by rw [← hred, hy, map_zero])
      exact ⟨z, by rw [pow_succ, mul_assoc], hcancel _ (by rw [← hX, ← map_mul, hy])⟩
  · choose pre hpre using classicalHom_surjective (a := a) (d := d)
    let next : PowerSeries (Classical a k) → PowerSeries (Classical a k) := fun v ↦
      .mk fun n ↦ coeff (n + 1) (v - seriesHom ψ hrel (pre (constantCoeff v)))
    have hnext : ∀ v, v = seriesHom ψ hrel (pre (constantCoeff v)) + X * next v := fun v ↦ by
      ext (_ | n)
      · rw [map_add, coeff_zero_X_mul, add_zero, coeff_zero_eq_constantCoeff_apply,
          coeff_zero_eq_constantCoeff_apply, hred, hpre]
      · rw [map_add, coeff_succ_X_mul, coeff_mk, map_sub, add_sub_cancel]
    obtain ⟨s, hs⟩ :=
        exists_parameter_sum (a := a) (d := d) fun n ↦ pre (constantCoeff (next^[n] u))
    have hu : ∀ N, u = seriesHom ψ hrel
        (∑ n ∈ Finset.range N, parameter a d ^ n * pre (constantCoeff (next^[n] u))) +
          X ^ N * next^[N] u := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        conv_lhs => rw [ih, hnext (next^[N] u)]
        rw [Finset.sum_range_succ, map_add, map_mul, map_pow, hX, Function.iterate_succ_apply',
          pow_succ]
        noncomm_ring
    refine ⟨s, PowerSeries.ext fun N ↦ ?_⟩
    obtain ⟨y, hy⟩ := hs (N + 1)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, hX, map_add, coeff_X_pow_mul',
      if_neg (by omega), zero_add]
    conv_rhs => rw [hu (N + 1), map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- The isomorphism of a solution congruent to the generators. -/
def seriesEquiv (hψ : ∀ x, constantCoeff (ψ x) = Classical.mk a k x) :
    FormalQuantumGroup a d ≃ₐ[k] PowerSeries (Classical a k) :=
  AlgEquiv.ofBijective (seriesHom ψ hrel) (seriesHom_bijective ψ hrel hψ)

end Series

end Canon.FormalQuantumGroup

end
