/-
The mixed Hodge–Riemann property from functionals on split bundles that are positive at a class.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Induction.BundleModel
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Monoid

/-!
# Functionals of split bundles

A functional on the polynomials in `ζ` over the generators of a configuration that vanishes on
an ideal with the radical and `∏ (ζ - l r)` and on the degrees other than that of the bundle is a
multiple of the degree at `ζ ^ j` and vanishes below it: the top degree of the ring is a line.
The multiple is positive if the powers of the classes `r ζ + u`, `r > 0`, are positive for one
class `u` whose power has positive degree.  So the mixed property needs no integration along
fibres.

* `HodgeRiemann.Configuration.IsValidWith.degree_smul_eq`: the top degree is a line.
* `HodgeRiemann.Configuration.IsValidWith.exists_pos_mul_degree`: the positive multiple.
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_bundleFunctional`: the mixed property.
-/

open Polynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- Homogeneous polynomials above the dimension lie in the radical. -/
theorem IsValidWith.mem_radical_of_dim_lt (h : c.IsValidWith arr) {n : ℕ}
    {a : MvPolynomial c.Gen ℝ} (ha : a.IsHomogeneous n) (hn : h.lefschetz.dim < n) :
    a ∈ c.radical arr :=
  Ideal.Quotient.eq_zero_iff_mem.1 (h.lefschetz.eq_zero_of_dim_lt (mk_mem_gradePiece ha) hn)

/-- The top degree of the ring is a line. -/
theorem IsValidWith.degree_smul_eq (h : c.IsValidWith arr) {a b : MvPolynomial c.Gen ℝ}
    (ha : a.IsHomogeneous h.lefschetz.dim) (hb : b.IsHomogeneous h.lefschetz.dim) :
    c.degree arr b • a - c.degree arr a • b ∈ c.radical arr := by
  have hm : ∀ f, h.lefschetz.deg (Ideal.Quotient.mk (c.radical arr) f) = c.degree arr f :=
    h.isRingModel_lefschetz.deg_mk
  have hmem : c.degree arr b • a - c.degree arr a • b ∈
      MvPolynomial.homogeneousSubmodule c.Gen ℝ h.lefschetz.dim :=
    sub_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  refine Ideal.Quotient.eq_zero_iff_mem.1
    (h.lefschetz.eq_zero_of_deg_mul_eq_zero (mk_mem_gradePiece hmem) (add_zero _) fun z hz => ?_)
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk_of_mem_gradePiece hz
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hf
  rw [hf, ← map_mul, mul_comm, MvPolynomial.C_mul', ← Ideal.Quotient.mkₐ_eq_mk ℝ]
  simp only [map_smul, map_sub, Ideal.Quotient.mkₐ_eq_mk, hm, smul_eq_mul]
  ring

/-- A functional of a bundle with a positive power of `r ζ + u` for all `r > 0` is a positive
multiple of the degree at `ζ ^ j` and vanishes below. -/
theorem IsValidWith.exists_pos_mul_degree (h : c.IsValidWith arr) {j : ℕ}
    {P : (MvPolynomial c.Gen ℝ)[X]} (hP : P.Monic) (hPdeg : P.natDegree = j + 1)
    {E : Ideal (MvPolynomial c.Gen ℝ)[X]} {φ : (MvPolynomial c.Gen ℝ)[X] →ₗ[ℝ] ℝ}
    (hφE : ∀ f ∈ E, φ f = 0) (hrad : ∀ f ∈ c.radical arr, C f ∈ E) (hPE : P ∈ E)
    (hweight : ∀ (m n : ℕ) (a : MvPolynomial c.Gen ℝ), a.IsHomogeneous n →
      n + m ≠ h.lefschetz.dim + j → φ (C a * Polynomial.X ^ m) = 0)
    {u : MvPolynomial c.Gen ℝ} (hu : u.IsHomogeneous 1)
    (hudeg : 0 < c.degree arr (u ^ h.lefschetz.dim))
    (hpos : ∀ r : ℝ, 0 < r → 0 < φ ((r • Polynomial.X + C u) ^ (h.lefschetz.dim + j))) :
    ∃ κ : ℝ, 0 < κ ∧ (∀ a, φ (C a * Polynomial.X ^ j) = κ * c.degree arr a) ∧
      ∀ m < j, ∀ a, φ (C a * Polynomial.X ^ m) = 0 := by
  set D := h.lefschetz.dim with hD
  set w := u ^ D with hw
  have hwhom : w.IsHomogeneous D := by simpa using hu.pow D
  have hlow : ∀ m < j, ∀ a, φ (C a * Polynomial.X ^ m) = 0 := fun m hm a => by
    rw [← MvPolynomial.sum_homogeneousComponent a, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hn := MvPolynomial.homogeneousComponent_isHomogeneous n a
    by_cases h' : n + m = D + j
    · exact hφE _ (E.mul_mem_right _ (hrad _ (h.mem_radical_of_dim_lt hn (by omega))))
    · exact hweight m n _ hn h'
  set κ := φ (C w * Polynomial.X ^ j) / c.degree arr w with hκ
  have htop : ∀ a, φ (C a * Polynomial.X ^ j) = κ * c.degree arr a := fun a => by
    rw [← MvPolynomial.sum_homogeneousComponent a, map_sum, Finset.sum_mul, map_sum,
      ← h.degreeMap_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn := MvPolynomial.homogeneousComponent_isHomogeneous n a
    rw [h.degreeMap_apply]
    by_cases h' : n = D
    · subst h'
      have hmem := hφE _ (E.mul_mem_right (Polynomial.X ^ j) (hrad _ (h.degree_smul_eq hn hwhom)))
      rw [C_sub, ← smul_C, ← smul_C, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at hmem
      rw [hκ, div_mul_eq_mul_div, eq_div_iff hudeg.ne', mul_comm, hmem, mul_comm]
    · rw [hweight j n _ hn (by omega),
        h.degree_eq_zero hn (by rw [hD, h.isRingModel_lefschetz.dim_eq] at h'; omega), mul_zero]
  refine ⟨κ, ?_, htop, hlow⟩
  set N := D + j with hN
  set b : ℕ → ℝ := fun m =>
    (N.choose m : ℝ) * φ (C (u ^ (N - m)) * Polynomial.X ^ m) with hb
  have hexp : ∀ r : ℝ, φ ((r • Polynomial.X + C u) ^ N) =
      ∑ m ∈ Finset.range (N + 1), r ^ m * b m := fun r => by
    rw [add_pow, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (r • Polynomial.X) ^ m * C u ^ (N - m) * (N.choose m : (MvPolynomial c.Gen ℝ)[X]) =
        (r ^ m * (N.choose m : ℝ)) • (C (u ^ (N - m)) * Polynomial.X ^ m) := by
      rw [smul_pow, smul_mul_assoc, smul_mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul ℝ,
        nsmul_eq_mul, C_pow]
      ring_nf
    rw [this, map_smul, smul_eq_mul, hb, mul_assoc]
  have hblow : ∀ m < j, b m = 0 := fun m hm => by
    simp only [hb]
    rw [hlow m hm, mul_zero]
  -- the value at `r = 0` of the power divided by `r ^ j`
  have hbj : 0 ≤ b j := by
    set g : ℝ → ℝ := fun r => ∑ m ∈ Finset.range (N + 1), r ^ (m - j) * b m with hg
    have hg0 : g 0 = b j := by
      rw [hg]
      refine (Finset.sum_eq_single j (fun m _ hm => ?_) fun hj => ?_).trans (by simp)
      · rcases lt_or_gt_of_ne hm with hm | hm
        · rw [hblow m hm, mul_zero]
        · rw [zero_pow (by omega), zero_mul]
      · simp only [Finset.mem_range] at hj
        omega
    have hgpos : ∀ r, 0 < r → 0 ≤ g r := fun r hr => by
      have hgr : r ^ j * g r = ∑ m ∈ Finset.range (N + 1), r ^ m * b m := by
        rw [hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases lt_or_ge m j with hm | hm
        · rw [hblow m hm]
          simp
        · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
      have := hpos r hr
      rw [hexp, ← hgr] at this
      exact (pos_of_mul_pos_right this (pow_nonneg hr.le j)).le
    have hc : Continuous g := continuous_finsetSum _ fun m _ =>
      (continuous_pow (m - j)).mul continuous_const
    rw [← hg0]
    exact ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) hgpos)
  have hκne : κ ≠ 0 := fun h0 => by
    refine (hpos 1 one_pos).ne' ?_
    set f := ((1 : ℝ) • Polynomial.X + C u) ^ N
    rw [← modByMonic_add_div f P, map_add, hφE _ (E.mul_mem_right _ hPE), add_zero,
      (f %ₘ P).as_sum_range' (j + 1) (by
        have := natDegree_modByMonic_lt f hP (by intro h1; rw [h1] at hPdeg; simp at hPdeg)
        omega),
      map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [← C_mul_X_pow_eq_monomial]
    rcases (Nat.le_of_lt_succ (Finset.mem_range.1 hm)).lt_or_eq with hm | rfl
    · exact hlow m hm _
    · rw [htop, h0, zero_mul]
  have hbκ : b j = (N.choose j : ℝ) * (κ * c.degree arr w) := by
    rw [hb, ← htop, hw, show D = N - j by omega]
  rw [hbκ] at hbj
  have hch : (0 : ℝ) < N.choose j := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right hudeg).1
    ((mul_nonneg_iff_of_pos_left hch).1 hbj)) hκne.symm

/-- The mixed Hodge–Riemann property from functionals of the split bundles that vanish in the
other degrees and are positive on the powers of `r ζ + u`. -/
theorem IsValidWith.isMixedHR_of_bundleFunctional (h : c.IsValidWith arr)
    {u : MvPolynomial c.Gen ℝ} (hu : u.IsHomogeneous 1)
    (hudeg : 0 < c.degree arr (u ^ h.lefschetz.dim))
    (hmodel : ∀ i j : ℕ, 2 * i + j = h.lefschetz.dim →
      ∀ t : Fin (j + 1) → c.Gen → ℕ, (∀ r x, 0 < t r x) →
      ∃ (E : Ideal (MvPolynomial c.Gen ℝ)[X]) (φ : (MvPolynomial c.Gen ℝ)[X] →ₗ[ℝ] ℝ),
        (∀ f ∈ E, φ f = 0) ∧ (∀ f ∈ c.radical arr, C f ∈ E) ∧
        (∏ r, (Polynomial.X - C (c.natClass arr (t r)))) ∈ E ∧
        (∀ (m n : ℕ) (a : MvPolynomial c.Gen ℝ), a.IsHomogeneous n →
          n + m ≠ h.lefschetz.dim + j → φ (C a * Polynomial.X ^ m) = 0) ∧
        (∀ r : ℝ, 0 < r → 0 < φ ((r • Polynomial.X + C u) ^ (h.lefschetz.dim + j))) ∧
        ∀ y : (MvPolynomial c.Gen ℝ)[X], y.natDegree ≤ j →
          (∀ m ≤ j, (y.coeff m).IsHomogeneous (i + j - m)) → Polynomial.X * y ∈ E →
          0 ≤ (-1) ^ (i + j) * φ (y * y)) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  refine h.isMixedHR_of_bundle fun i j hij t ht => ?_
  obtain ⟨E, φ, hφE, hrad, hP, hweight, hpos, hnn⟩ := hmodel i j hij t ht
  obtain ⟨κ, hκ, htop, hlow⟩ := h.exists_pos_mul_degree (monic_prod_X_sub_C _ _)
    (by rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C _]; simp)
    hφE hrad hP hweight hu hudeg hpos
  exact ⟨E, φ, κ, hκ, hφE, hrad, hP, htop, hlow, hnn⟩

end HodgeRiemann.Configuration
