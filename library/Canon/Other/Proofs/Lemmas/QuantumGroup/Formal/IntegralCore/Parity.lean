import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Completion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.SeriesValue

/-!
# The parity in `v` of the completed parameter ring

In series in `t = √ℏ` with `v = exp (t² / 2)` the completion of `ℤ[v, v⁻¹]` along `(q; q)ₙ`,
`q = v²`, is the sum of the image of the Habiro ring in `q` and its multiple by `v`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 6 and 7.1, with the grading replaced by parity.

## Main definitions

* `Canon.FormalQuantumGroup.habiroSeries`: the Habiro ring in the series in `√ℏ`; with `v` for
  its variable it is `seriesValue (constantCoeff_parameterHom_T 1)` (`seriesValue_mapLaurent`).

## Main results

* `Canon.FormalQuantumGroup.exists_eq_habiroSeries_add_mul`: the two components.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T C)

namespace Canon.FormalQuantumGroup

open PowerSeries (X constantCoeff)

theorem constantCoeff_parameterHom_T (n : ℤ) : constantCoeff (parameterHom (T n)) = 1 := by
  rw [parameterHom_T, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    HAdic.coeff_squareParameter]
  simp [QuantumGroup.formalExp]

theorem parameterHom_T_ne_one {n : ℤ} (hn : n ≠ 0) : parameterHom (T n) ≠ 1 := fun h ↦ by
  have h' := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero))
    (parameterHom_injective (h.trans (map_one _).symm))
  rw [LaurentPolynomial.eval₂_T, map_one, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    zpow_eq_one_iff_right₀ two_pos.le (by norm_num)] at h'
  exact hn h'

/-- The Habiro ring in the series in `t = √ℏ`, with `q = exp t²`. -/
def habiroSeries : HabiroRing ℤ →+* PowerSeries ℂ :=
  HabiroRing.seriesValue (constantCoeff_parameterHom_T 2)

theorem habiroSeries_injective : Function.Injective habiroSeries :=
  HabiroRing.seriesValue_injective _ (parameterHom_T_ne_one two_ne_zero)

theorem habiroSeries_q : habiroSeries (HabiroRing.q ℤ) = parameterHom (T 2) :=
  HabiroRing.seriesValue_q _

/-- Laurent polynomials in `q` are read in the even powers of `v`. -/
theorem habiroSeries_mapLaurent_T (n : ℤ) :
    habiroSeries (HabiroRing.mapLaurent (T n)) = parameterHom (T (2 * n)) := by
  have h1 : habiroSeries (HabiroRing.mapLaurent (T 1)) = parameterHom (T 2) := by
    rw [← habiroSeries_q, HabiroRing.mapLaurent, LaurentPolynomial.eval₂_T, zpow_one,
      IsUnit.unit_spec]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, LaurentPolynomial.T_add, LaurentPolynomial.T_add, map_mul, map_mul,
      map_mul, ih, h1]
  | pred n ih =>
    refine mul_right_cancel₀ (b := parameterHom (T 2)) (fun h ↦ by
      simpa [h] using constantCoeff_parameterHom_T 2) ?_
    conv_lhs => rw [← h1]
    rw [← map_mul habiroSeries, ← map_mul HabiroRing.mapLaurent, ← map_mul parameterHom,
      ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, sub_add_cancel, ih]
    congr 2
    ring

/-- A Laurent polynomial in `v` is the sum of one in `q` and `v` times another. -/
theorem exists_parameterHom_eq (c : ℤ[T;T⁻¹]) :
    ∃ a b : HabiroRing ℤ,
      parameterHom c = habiroSeries a + parameterHom (T 1) * habiroSeries b := by
  induction c using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a, b, hab⟩ := hx
    obtain ⟨a', b', hab'⟩ := hy
    exact ⟨a + a', b + b', by rw [map_add, hab, hab', map_add, map_add]; ring⟩
  | C_mul_T n z =>
    rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
    · refine ⟨(z : HabiroRing ℤ) * HabiroRing.mapLaurent (T m), 0, ?_⟩
      simp [habiroSeries_mapLaurent_T]
    · refine ⟨0, (z : HabiroRing ℤ) * HabiroRing.mapLaurent (T m), ?_⟩
      rw [map_zero, zero_add, map_mul habiroSeries, map_intCast habiroSeries,
        habiroSeries_mapLaurent_T, map_mul, eq_intCast, map_intCast parameterHom,
        LaurentPolynomial.T_add, map_mul]
      ring

/-- The Habiro ring in the variable `v` extends the embedding of `ℤ[v, v⁻¹]`. -/
theorem seriesValue_mapLaurent (g : ℤ[T;T⁻¹]) :
    HabiroRing.seriesValue (constantCoeff_parameterHom_T 1) (HabiroRing.mapLaurent g) =
      parameterHom g := by
  set φ := (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).comp HabiroRing.mapLaurent
  change φ g = parameterHom g
  have h1 : φ (T 1) = parameterHom (T 1) := by
    rw [RingHom.comp_apply, HabiroRing.mapLaurent, LaurentPolynomial.eval₂_T, zpow_one,
      IsUnit.unit_spec, HabiroRing.seriesValue_q]
  have hT : ∀ n : ℤ, φ (T n) = parameterHom (T n) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, h1]
    | pred n ih =>
      refine mul_right_cancel₀ (b := parameterHom (T 1)) (fun h ↦ by
        simpa [h] using constantCoeff_parameterHom_T 1) ?_
      conv_lhs => rw [← h1]
      rw [← map_mul φ, ← map_mul parameterHom, ← LaurentPolynomial.T_add, sub_add_cancel, ih]
  induction g using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | C_mul_T n z => rw [map_mul, map_mul, hT, eq_intCast, map_intCast, map_intCast]

/-- The symbols are those of `q = v²`. -/
theorem rootPochhammer_eq_qPochhammer (n : ℕ) :
    rootPochhammer ℂ n = qPochhammer (parameterHom (T 2)) n := by
  rw [rootPochhammer, map_qPochhammer, parameterHom_T]
  norm_num

/-- An element of the completion of `ℤ[v, v⁻¹]` has a component in the image of the Habiro ring
and one in its multiple by `v`. -/
theorem exists_eq_habiroSeries_add_mul {z : PowerSeries ℂ}
    (hz : z ∈ filteredCompletion (X : PowerSeries ℂ) (rootPochhammer ℂ)
      parameterHom.range.toAddSubgroup) :
    ∃ f g : HabiroRing ℤ, z = habiroSeries f + parameterHom (T 1) * habiroSeries g := by
  obtain ⟨u, hu, hsum⟩ := hz
  choose c hc using hu
  choose a b hab using fun i ↦ exists_parameterHom_eq (c i)
  refine ⟨HabiroRing.series a, HabiroRing.series b, PowerSeries.ext fun k ↦ ?_⟩
  obtain ⟨s, hs⟩ := hsum (k + 1)
  set n := (s.sup id + 1) + (k + 1)
  obtain ⟨y, hy⟩ := hs (Finset.range n) fun i hi ↦ Finset.mem_range.2 <| by
    have := Finset.le_sup (f := id) hi
    simp only [id_eq] at this
    omega
  have hsplit : ∑ i ∈ Finset.range n, rootPochhammer ℂ i • u i =
      ∑ i ∈ Finset.range n, habiroSeries (a i) * qPochhammer (parameterHom (T 2)) i +
        parameterHom (T 1) *
          ∑ i ∈ Finset.range n, habiroSeries (b i) * qPochhammer (parameterHom (T 2)) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc i, hab i, rootPochhammer_eq_qPochhammer, smul_eq_mul]
    ring
  have hdvd : ∀ f : ℕ → HabiroRing ℤ, (X : PowerSeries ℂ) ^ (k + 1) ∣
      habiroSeries (HabiroRing.series f) -
        ∑ i ∈ Finset.range n, habiroSeries (f i) * qPochhammer (parameterHom (T 2)) i :=
    fun f ↦ (pow_dvd_pow X (by omega)).trans
      (HabiroRing.X_pow_dvd_seriesValue_series_sub _ f n)
  have h : (X : PowerSeries ℂ) ^ (k + 1) ∣ z -
      (habiroSeries (HabiroRing.series a) +
        parameterHom (T 1) * habiroSeries (HabiroRing.series b)) := by
    have := dvd_sub (Dvd.intro y (by rw [← smul_eq_mul, ← hy]))
      (dvd_add (hdvd a) ((hdvd b).mul_left (parameterHom (T 1))))
    refine this.trans (dvd_of_eq ?_)
    rw [hsplit]
    ring
  simpa [sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 h k k.lt_succ_self

end Canon.FormalQuantumGroup

end
