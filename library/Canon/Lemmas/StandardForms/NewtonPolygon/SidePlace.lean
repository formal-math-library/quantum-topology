/-
The point at infinity of a plane curve on a side of its Newton polygon.
-/
import Canon.Algebra.NewtonPolygon
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Analysis.Convex.Combination
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# A place on a side of a Newton polygon

A side of the Newton polygon of a complex polynomial `f` in two variables is taken by coordinates
`(I, J)` on the lattice of exponents to a piece of the line `J = 0`, all of the support having
`0 ≤ J`, with equality only on the side.  A non-zero root `t₀` of the polynomial of the side in
`t` gives the point `(t₀, 0)` of the transformed curve, and a valuation centred there gives a zero
`(l, m)` of `f` at which the monomials of the side are the largest ones, and no others are.

## Main result

* `StandardForms.NewtonPolygon.exists_place_of_isNewtonSide`.
-/

noncomputable section

open MvPolynomial

namespace StandardForms.NewtonPolygon

/-- A side of a Newton polygon has a primitive direction `(q, p)` for which no exponent lies on
the negative side of its line, the exponents on the line being those on the side. -/
theorem exists_side_direction {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R}
    {u v : ℤ × ℤ} (h : f.IsNewtonSide u v) :
    ∃ p q g : ℤ, IsCoprime p q ∧ g ≠ 0 ∧ v.1 - u.1 = g * q ∧ v.2 - u.2 = g * p ∧
      ∀ e ∈ f.support, 0 ≤ q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) ∧
        (q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) = 0 →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) := by
  obtain ⟨huv, hexp⟩ := h
  have hgcd : 0 < Int.gcd (v.1 - u.1) (v.2 - u.2) := Nat.pos_of_ne_zero fun h0 => by
    rw [Int.gcd_eq_zero_iff] at h0
    exact huv (Prod.ext (by omega) (by omega))
  obtain ⟨n, q, p, hn, hcop, hq, hp⟩ := Int.exists_gcd_one' hgcd
  have hpq : IsCoprime p q := (Int.isCoprime_iff_gcd_eq_one.2 hcop).symm
  obtain ⟨φ, hφ⟩ := hexp ⟨_, left_mem_segment ℝ _ _⟩
  have hP : ∀ e ∈ f.support, ((e 0 : ℝ), (e 1 : ℝ)) ∈ f.newtonPolygon := fun e he =>
    subset_convexHull ℝ _ ⟨e, he, rfl⟩
  have hu := hφ.subset (left_mem_segment ℝ _ _)
  have hv := hφ.subset (right_mem_segment ℝ _ _)
  set α := φ (1, 0)
  set β := φ (0, 1)
  have hlin : ∀ x y : ℝ, φ (x, y) = x * α + y * β := fun x y => by
    have : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  -- the form vanishes in the direction of the side
  have horth : (q : ℝ) * α + p * β = 0 := by
    have hval := le_antisymm (hv.2 _ hu.1) (hu.2 _ hv.1)
    rw [hlin, hlin] at hval
    have hq' : (v.1 : ℝ) - u.1 = q * n := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hq
    have hp' : (v.2 : ℝ) - u.2 = p * n := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hp
    have : ((q : ℝ) * α + p * β) * n = 0 := by
      linear_combination -hval - α * hq' - β * hp'
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hsq : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases eq_or_ne q 0 with rfl | hq0
    · have hp0 : (p : ℝ) ≠ 0 := by
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with rfl | rfl <;> norm_num
      positivity
    · have : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      positivity
  set c := ((q : ℝ) * β - p * α) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)
  have hα : α = -(c * p) := by
    simp only [c]
    field_simp
    linear_combination (q : ℝ) * horth
  have hβ : β = c * q := by
    simp only [c]
    field_simp
    linear_combination (p : ℝ) * horth
  set D : (Fin 2 →₀ ℕ) → ℤ := fun e => q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) with hD
  have hdiff : ∀ e : Fin 2 →₀ ℕ,
      φ ((e 0 : ℝ), (e 1 : ℝ)) - φ ((u.1 : ℝ), (u.2 : ℝ)) = c * (D e : ℝ) := fun e => by
    rw [hlin, hlin, hα, hβ]
    simp only [hD]
    push_cast
    ring
  have hle : ∀ e ∈ f.support, c * (D e : ℝ) ≤ 0 := fun e he =>
    hdiff e ▸ sub_nonpos.2 (hu.2 _ (hP e he))
  have hseg : ∀ e ∈ f.support, D e = 0 → (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) := fun e he h0 => by
    refine hφ.symm.subset ⟨hP e he, fun y hy => (hu.2 y hy).trans (le_of_eq ?_)⟩
    have := hdiff e
    rw [h0, Int.cast_zero, mul_zero, sub_eq_zero] at this
    exact this.symm
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact ⟨p, q, n, hpq, by omega, by rw [hq, mul_comm], by rw [hp, mul_comm], fun e he =>
      ⟨by exact_mod_cast nonneg_of_mul_nonpos_right (hle e he) hc, hseg e he⟩⟩
  · -- a form that vanishes identically: the polygon is the side
    refine ⟨p, q, n, hpq, by omega, by rw [hq, mul_comm], by rw [hp, mul_comm], fun e he => ?_⟩
    have hall : (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
        segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) :=
      hφ.symm.subset ⟨hP e he, fun y _ => by simp [hlin, hα, hβ, hc]⟩
    refine ⟨le_of_eq ?_, fun _ => hall⟩
    obtain ⟨a, b, -, -, hab, he'⟩ := hall
    have h1 := congrArg Prod.fst he'
    have h2 := congrArg Prod.snd he'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have hq' : (v.1 : ℝ) - u.1 = q * n := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hq
    have hp' : (v.2 : ℝ) - u.2 = p * n := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hp
    have hz : ((q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination (-(q : ℝ)) * h2 + p * h1 + (b * q) * hp' - (b * p) * hq' +
        (q * u.2 - p * u.1 : ℝ) * hab
    exact_mod_cast hz.symm
  · refine ⟨-p, -q, -n, hpq.neg_neg, by omega, by rw [hq]; ring, by rw [hp]; ring,
      fun e he => ⟨?_, fun h0 => hseg e he ?_⟩⟩
    · have : D e ≤ 0 := by exact_mod_cast nonpos_of_mul_nonpos_right (hle e he) hc
      simp only [hD] at this
      linarith
    · simp only [hD]
      linarith

/-- An affine function on exponents is, somewhere on the support and on the line of a side, at
most its value at a point of the polygon on that line. -/
theorem exists_le_of_mem_newtonPolygon {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R}
    {x : ℝ × ℝ} (hx : x ∈ f.newtonPolygon) {F G : ℝ × ℝ →ᵃ[ℝ] ℝ}
    (hF : ∀ e ∈ f.support, 0 ≤ F ((e 0 : ℝ), (e 1 : ℝ))) (hFx : F x = 0) :
    ∃ e ∈ f.support, F ((e 0 : ℝ), (e 1 : ℝ)) = 0 ∧ G ((e 0 : ℝ), (e 1 : ℝ)) ≤ G x := by
  classical
  rw [newtonPolygon, ← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  set s := f.support.image fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))
  have hval : ∀ H : ℝ × ℝ →ᵃ[ℝ] ℝ, H x = ∑ y ∈ s, w y * H y := fun H => by
    rw [H.decomp, ← hwx]
    simp only [Pi.add_apply, map_sum, map_smul, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  by_contra! hcon
  have hzero : ∀ y ∈ s, w y * F y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    exact mul_nonneg (hw0 _ hy) (hF e he)).1 ((hval F).symm.trans hFx)
  have hpos : ∀ y ∈ s, 0 ≤ w y * (G y - G x) := fun y hy => by
    rcases mul_eq_zero.1 (hzero y hy) with h0 | h0
    · simp [h0]
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      exact mul_nonneg (hw0 _ hy) (sub_nonneg.2 (hcon e he h0).le)
  obtain ⟨y, hy, hwy⟩ : ∃ y ∈ s, 0 < w y := by
    by_contra! hall
    exact absurd hw1 ((Finset.sum_nonpos hall).trans_lt one_pos).ne
  have hsum : ∑ y ∈ s, w y * (G y - G x) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← hval G, ← Finset.sum_mul, hw1, one_mul, sub_self]
  have hGy := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 hsum y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
  exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 hGy).resolve_left hwy.ne'))
    (hcon e he ((mul_eq_zero.1 (hzero _ hy)).resolve_left hwy.ne')).ne'

/-- A complex polynomial with two non-zero coefficients has a non-zero root. -/
theorem exists_ne_zero_eval_eq_zero {P : Polynomial ℂ} {i j : ℕ} (hij : i < j)
    (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ P.eval c = 0 := by
  have hP : P ≠ 0 := fun h => hi (by simp [h])
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 fun d (hd : d < P.natTrailingDegree) =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : Q.coeff 0 ≠ 0 := fun h0 => by
    refine Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hP ?_
    rw [Polynomial.trailingCoeff]
    nth_rewrite 1 [hQ]
    rw [Polynomial.coeff_X_pow_mul' Q, if_pos le_rfl, Nat.sub_self, h0]
  have hdeg : P.natTrailingDegree + Q.natDegree = P.natDegree := by
    conv_rhs => rw [hQ]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (fun h => h0 (by simp [h])),
      Polynomial.natDegree_X_pow]
  have hne : Q.degree ≠ 0 := fun hd => by
    have := Polynomial.natTrailingDegree_le_of_ne_zero hi
    have := Polynomial.le_natDegree_of_ne_zero hj
    have : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hne
  refine ⟨c, fun h => h0 ?_, by rw [hQ, Polynomial.eval_mul, hc, mul_zero]⟩
  subst h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact hc

/-- The first end point of a side of a Newton polygon is an extreme point of the polygon. -/
theorem mem_extremePoints_of_isNewtonSide {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ} (h : f.IsNewtonSide u v) :
    (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ∈ Set.extremePoints ℝ f.newtonPolygon := by
  refine h.2.isExtreme.extremePoints_subset_extremePoints ⟨left_mem_segment ℝ _ _, ?_⟩
  set a : ℝ × ℝ := ((u.1 : ℝ), (u.2 : ℝ))
  set b : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))
  have hab : b - a ≠ 0 := sub_ne_zero.2 fun hba => h.1 <| by
    simp only [a, b, Prod.mk.injEq, Int.cast_inj] at hba
    exact Prod.ext hba.1.symm hba.2.symm
  intro x hx y hy hxy
  rw [segment_eq_image'] at hx hy
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨r', hr', rfl⟩ := hy
  obtain ⟨c, d, hc, hd, hcd, he⟩ := hxy
  have h0 : (c * r + d * r') • (b - a) = 0 := by
    have he' : (c + d) • a + (c * r + d * r') • (b - a) = a := by
      refine Eq.trans ?_ he
      dsimp only
      module
    rwa [hcd, one_smul, add_eq_left] at he'
  have hsum := (smul_eq_zero.1 h0).resolve_right hab
  have h1 := mul_nonneg hc.le hr.1
  have h2 := mul_nonneg hd.le hr'.1
  have hr0 : r = 0 := (mul_eq_zero.1 (show c * r = 0 by linarith)).resolve_left hc.ne'
  simp [hr0]

/-- The exposed segment of a side, taken in the other direction, is a side. -/
theorem isNewtonSide_symm {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R}
    {u v : ℤ × ℤ} (h : f.IsNewtonSide u v) : f.IsNewtonSide v u :=
  ⟨h.1.symm, segment_symm ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) _ ▸ h.2⟩

/-- The end points of a side of a Newton polygon are exponents of monomials of the polynomial. -/
theorem exists_support_eq_of_isNewtonSide {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ} (h : f.IsNewtonSide u v) :
    ∃ e ∈ f.support, (e 0 : ℤ) = u.1 ∧ (e 1 : ℤ) = u.2 := by
  obtain ⟨e, he, heu⟩ := extremePoints_convexHull_subset (mem_extremePoints_of_isNewtonSide h)
  simp only [Prod.mk.injEq] at heu
  exact ⟨e, he, by exact_mod_cast heu.1, by exact_mod_cast heu.2⟩

/-- A side that contains both end points of a side is that side. -/
theorem segment_eq_of_isNewtonSide {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin 2) R}
    {u v u' v' : ℤ × ℤ} (h : f.IsNewtonSide u v) (h' : f.IsNewtonSide u' v')
    (hu : (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ)))
    (hv : (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ))) :
    segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ)) =
      segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) := by
  have hu' := h'.2.subset (left_mem_segment ℝ _ _)
  have hv' := h'.2.subset (right_mem_segment ℝ _ _)
  have hend : ∀ {z : ℤ × ℤ}, (((z.1 : ℝ), (z.2 : ℝ)) : ℝ × ℝ) ∈
      Set.extremePoints ℝ f.newtonPolygon → (((z.1 : ℝ), (z.2 : ℝ)) : ℝ × ℝ) ∈
      segment ℝ (((u'.1 : ℝ), (u'.2 : ℝ)) : ℝ × ℝ) ((v'.1 : ℝ), (v'.2 : ℝ)) →
      z = u' ∨ z = v' := fun {z} hz hzs => by
    rcases (mem_extremePoints_iff_forall_segment.1 hz).2 _ hu' _ hv' hzs with he | he <;>
      simp only [Prod.mk.injEq, Int.cast_inj] at he
    · exact Or.inl (Prod.ext he.1.symm he.2.symm)
    · exact Or.inr (Prod.ext he.1.symm he.2.symm)
  rcases hend (mem_extremePoints_of_isNewtonSide h) hu with rfl | rfl <;>
    rcases hend (mem_extremePoints_of_isNewtonSide (isNewtonSide_symm h)) hv with rfl | rfl
  · exact absurd rfl h.1
  · rfl
  · exact segment_symm ℝ _ _
  · exact absurd rfl h.1

/-- A valuation subring of a field over a subring on which a point is given, in which the functions
that vanish at the point are no units. -/
theorem exists_valuationSubring_lt_one {R K : Type*} [CommRing R] [Field K] (χ : R →+* K)
    (hχ : Function.Injective χ) (ev : R →+* ℂ) :
    ∃ O : ValuationSubring K, (∀ z, χ z ∈ O) ∧ ∀ z, ev z = 0 → O.valuation (χ z) < 1 := by
  let e : R ≃+* χ.range := RingEquiv.ofBijective χ.rangeRestrict
    ⟨fun x y hxy => hχ (congrArg Subtype.val hxy), χ.rangeRestrict_surjective⟩
  let M := (RingHom.ker ev).comap e.symm.toRingHom
  have := RingHom.ker_isPrime ev
  have hM : M.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨O, hO, hMO⟩ := M.image_subset_nonunits_valuationSubring hM.ne_top
  refine ⟨O, fun z => hO ⟨z, rfl⟩, fun z hz => O.mem_nonunits_iff.1 (hMO ⟨e z, ?_, rfl⟩)⟩
  show ev (e.symm (e z)) = 0
  rw [RingEquiv.symm_apply_apply]
  exact hz

/-- A valuation subring over `ℂ` gives value one to the non-zero constants. -/
theorem valuation_algebraMap_eq_one {K : Type*} [Field K] [Algebra ℂ K] (O : ValuationSubring K)
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) {c : ℂ} (hc : c ≠ 0) :
    O.valuation (algebraMap ℂ K c) = 1 := by
  have hu : IsUnit (⟨algebraMap ℂ K c, hC c⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨_, hC c⁻¹⟩, Subtype.ext
      (by show algebraMap ℂ K c * algebraMap ℂ K c⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ hc, map_one])⟩
  exact (O.valuation_eq_one_iff ⟨_, hC c⟩).1 hu

/-- An element with a value other than one at a valuation subring over `ℂ` is transcendental. -/
theorem transcendental_of_valuation_ne_one {K : Type*} [Field K] [Algebra ℂ K]
    (O : ValuationSubring K) (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) {z : K} (hz : z ≠ 0)
    (hv : O.valuation z ≠ 1) : Transcendental ℂ z := by
  intro halg
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ℂ z
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg.isIntegral))
  exact hv (valuation_algebraMap_eq_one O hC fun h => hz (by simp [h]))

/-- For a side from `u` to `v` of the Newton polygon of `f` there are a field with a valuation
subring over `ℂ` and non-zero elements `l`, `m` with `f (l, m) = 0`, the units among the monomials
in `l`, `m` being those in the direction of the side, such that no monomial of `f` is larger than
that of `u` and only those on the side are as large. -/
theorem exists_place_of_isNewtonSide {f : MvPolynomial (Fin 2) ℂ} {u v : ℤ × ℤ}
    (h : f.IsNewtonSide u v) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (O : ValuationSubring K) (l m : K),
      (∀ c : ℂ, algebraMap ℂ K c ∈ O) ∧ l ≠ 0 ∧ m ≠ 0 ∧ aeval ![l, m] f = 0 ∧
      (∀ i j : ℤ, O.valuation (l ^ i * m ^ j) = 1 ↔ i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
      ∀ e ∈ f.support, O.valuation (l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2)) ≤ 1 ∧
        (O.valuation (l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2)) = 1 →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) := by
  classical
  obtain ⟨p, q, g, hpq, hg, hvq, hvp, hside⟩ := exists_side_direction h
  obtain ⟨b, a, hab⟩ := hpq
  set S := f.support
  set I : (Fin 2 →₀ ℕ) → ℤ := fun e => a * ((e 0 : ℤ) - u.1) + b * ((e 1 : ℤ) - u.2) with hI
  set J : (Fin 2 →₀ ℕ) → ℤ := fun e => q * ((e 1 : ℤ) - u.2) - p * ((e 0 : ℤ) - u.1) with hJ
  have hJ0 : ∀ e ∈ S, 0 ≤ J e := fun e he => (hside e he).1
  -- two exponents on the line of the side
  obtain ⟨e₁, he₁, hJe₁, hIe₁, e₂, he₂, hJe₂, hIe₂⟩ :
      ∃ e₁ ∈ S, J e₁ = 0 ∧ I e₁ * g ≤ 0 ∧ ∃ e₂ ∈ S, J e₂ = 0 ∧ g * g ≤ I e₂ * g := by
    let Φ : ℝ → ℝ → (ℝ × ℝ →ᵃ[ℝ] ℝ) := fun r r' =>
      (r • LinearMap.fst ℝ ℝ ℝ + r' • LinearMap.snd ℝ ℝ ℝ).toAffineMap -
        AffineMap.const ℝ (ℝ × ℝ) (r * u.1 + r' * u.2)
    have hΦ : ∀ r r' (e : Fin 2 →₀ ℕ), Φ r r' ((e 0 : ℝ), (e 1 : ℝ)) =
        r * ((e 0 : ℝ) - u.1) + r' * ((e 1 : ℝ) - u.2) := fun r r' e => by
      simp [Φ]
      ring
    have hFJ : ∀ e : Fin 2 →₀ ℕ, Φ (-p) q ((e 0 : ℝ), (e 1 : ℝ)) = (J e : ℝ) := fun e => by
      rw [hΦ]; simp [hJ]; ring
    have hF : ∀ e ∈ S, 0 ≤ Φ (-p) q ((e 0 : ℝ), (e 1 : ℝ)) := fun e he => by
      rw [hFJ]; exact_mod_cast hJ0 e he
    have hmem := h.2.subset
    have hvq' : (v.1 : ℝ) - u.1 = g * q := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hvq
    have hvp' : (v.2 : ℝ) - u.2 = g * p := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hvp
    have hab' : (b : ℝ) * p + a * q = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hab
    obtain ⟨e₁, he₁, h1, h1'⟩ := exists_le_of_mem_newtonPolygon
      (hmem (left_mem_segment ℝ _ _)) (G := Φ (g * a) (g * b)) hF (by simp [Φ])
    obtain ⟨e₂, he₂, h2, h2'⟩ := exists_le_of_mem_newtonPolygon
      (hmem (right_mem_segment ℝ _ _)) (G := Φ (-(g * a)) (-(g * b))) hF (by
        simp [Φ]
        linear_combination (q : ℝ) * hvp' - p * hvq')
    rw [hFJ] at h1 h2
    refine ⟨e₁, he₁, by exact_mod_cast h1, ?_, e₂, he₂, by exact_mod_cast h2, ?_⟩
    · rw [hΦ] at h1'
      have : ((I e₁ * g : ℤ) : ℝ) ≤ 0 := by
        simp [Φ] at h1'
        simp [hI]
        linarith
      exact_mod_cast this
    · rw [hΦ] at h2'
      have : ((g * g : ℤ) : ℝ) ≤ ((I e₂ * g : ℤ) : ℝ) := by
        simp [Φ] at h2'
        simp [hI]
        have hgg : (g : ℝ) * a * (v.1 - u.1) + g * b * (v.2 - u.2) = g * g := by
          rw [hvq', hvp']
          linear_combination (g : ℝ) * g * hab'
        linarith
      exact_mod_cast this
  have hI12 : I e₁ ≠ I e₂ := fun he => by
    have : (0 : ℤ) < g * g := mul_self_pos.2 hg
    rw [he] at hIe₁
    omega
  obtain ⟨e₀, he₀, hmin⟩ := S.exists_min_image I ⟨_, he₁⟩
  set i₀ := I e₀
  have hinj : ∀ e e', I e = I e' → J e = J e' → e = e' := fun e e' h1 h2 => by
    simp only [hI, hJ] at h1 h2
    have h3 : (e 0 : ℤ) = e' 0 := by
      linear_combination q * h1 - b * h2 - ((e 0 : ℤ) - e' 0) * hab
    have h4 : (e 1 : ℤ) = e' 1 := by
      linear_combination p * h1 + a * h2 - ((e 1 : ℤ) - e' 1) * hab
    ext k
    fin_cases k
    · simpa using h3
    · simpa using h4
  -- the polynomial in the new coordinates `t` and `s`
  set B : MvPolynomial (Fin 2) ℂ :=
    ∑ e ∈ S, C (f.coeff e) * X 0 ^ (I e - i₀).toNat * X 1 ^ (J e).toNat with hB
  set P : Polynomial ℂ :=
    ∑ e ∈ S with J e = 0, Polynomial.monomial (I e - i₀).toNat (f.coeff e) with hP
  have hBP : aeval ![Polynomial.X, (0 : Polynomial ℂ)] B = P := by
    rw [hB, map_sum, hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
    have := hJ0 e he
    split_ifs with h0
    · simp [h0]
    · rw [zero_pow (by omega), mul_zero]
  have hcoeff : ∀ e ∈ S, J e = 0 → P.coeff (I e - i₀).toNat = f.coeff e := fun e he hJe => by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
    · simp
    · intro e' he' hne
      rw [Polynomial.coeff_monomial, if_neg]
      intro h1
      rw [Finset.mem_filter] at he'
      refine hne (hinj _ _ ?_ (he'.2.trans hJe.symm))
      have := hmin e he; have := hmin e' he'.1; omega
    · exact fun hn => absurd (Finset.mem_filter.2 ⟨he, hJe⟩) hn
  obtain ⟨t₀, ht₀, hroot⟩ : ∃ c : ℂ, c ≠ 0 ∧ P.eval c = 0 := by
    have h1 : P.coeff (I e₁ - i₀).toNat ≠ 0 := by
      rw [hcoeff _ he₁ hJe₁]; exact mem_support_iff.1 he₁
    have h2 : P.coeff (I e₂ - i₀).toNat ≠ 0 := by
      rw [hcoeff _ he₂ hJe₂]; exact mem_support_iff.1 he₂
    have := hmin e₁ he₁
    have := hmin e₂ he₂
    rcases lt_or_gt_of_ne (show (I e₁ - i₀).toNat ≠ (I e₂ - i₀).toNat by omega) with hlt | hlt
    · exact exists_ne_zero_eval_eq_zero hlt h1 h2
    · exact exists_ne_zero_eval_eq_zero hlt h2 h1
  have hP0 : P ≠ 0 := fun h0 => mem_support_iff.1 he₁ (by rw [← hcoeff _ he₁ hJe₁, h0]; simp)
  have hev : eval ![t₀, 0] B = 0 := by
    have key : ((Polynomial.aeval t₀).comp
        (aeval ![Polynomial.X, (0 : Polynomial ℂ)]) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) =
        aeval ![t₀, 0] := MvPolynomial.algHom_ext fun k => by fin_cases k <;> simp
    have := DFunLike.congr_fun key B
    rw [AlgHom.comp_apply, hBP, Polynomial.coe_aeval_eq_eval, hroot] at this
    exact this.symm
  -- a component through the point
  obtain ⟨γ, hγ, hγB, hγ0⟩ : ∃ γ, Irreducible γ ∧ γ ∣ B ∧ eval ![t₀, 0] γ = 0 := by
    have hB0 : B ≠ 0 := fun h0 => hP0 (by rw [← hBP, h0, map_zero])
    obtain ⟨F, hF, w, hw⟩ := WfDvdMonoid.exists_factors B hB0
    have hker : (RingHom.ker (eval ![t₀, (0 : ℂ)])).IsPrime := RingHom.ker_isPrime _
    have hmem : F.prod ∈ RingHom.ker (eval ![t₀, (0 : ℂ)]) :=
      ((hker.mem_or_mem (show F.prod * w ∈ RingHom.ker (eval ![t₀, (0 : ℂ)]) by
        rw [hw]; exact hev)).resolve_right fun h0 =>
          hker.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 w.isUnit))
    obtain ⟨γ, hγF, hγ0⟩ := (hker.multiset_prod_mem_iff_exists_mem F).1 hmem
    exact ⟨γ, hF γ hγF, (Multiset.dvd_prod hγF).trans ⟨_, hw.symm⟩, hγ0⟩
  have hγp : (Ideal.span {γ}).IsPrime := (Ideal.span_singleton_prime hγ.ne_zero).2 hγ.prime
  let K := FractionRing (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {γ})
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {γ}) K).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {γ}))
  have hψ : ∀ z, ψ z = 0 ↔ γ ∣ z := fun z => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {γ}) K)
  set t : K := ψ (X 0)
  set s : K := ψ (X 1)
  have hs : s ≠ 0 := fun h0 => by
    have hXγ : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ γ :=
      (hγ.associated_of_dvd (X_prime (i := 1)).irreducible ((hψ _).1 h0)).symm.dvd
    obtain ⟨c, hc⟩ := hXγ.trans hγB
    refine hP0 ?_
    rw [← hBP, hc, map_mul]
    simp
  have ht : t ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (hψ _).1 h0
    have := congrArg (eval ![t₀, 0]) hc
    simp [hγ0, ht₀] at this
  -- a valuation centred at the point
  let ev : MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {γ} →+* ℂ :=
    Ideal.Quotient.lift _ (eval ![t₀, 0]) fun z hz => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hz
      simp [hγ0]
  obtain ⟨O, hOq, hltq⟩ := exists_valuationSubring_lt_one
    (algebraMap (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {γ}) K) (IsFractionRing.injective _ K) ev
  have hlt : ∀ z, eval ![t₀, 0] z = 0 → O.valuation (ψ z) < 1 := fun z hz =>
    hltq (Ideal.Quotient.mk _ z) hz
  have hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O := fun c => by
    rw [← ψ.commutes c]
    exact hOq _
  have hvt : O.valuation t = 1 := by
    have h2 : t = algebraMap ℂ K t₀ + ψ (X 0 - C t₀) := by
      rw [map_sub, ← MvPolynomial.algebraMap_eq, ψ.commutes]
      ring
    rw [h2, Valuation.map_add_eq_of_lt_left _
      (by rw [valuation_algebraMap_eq_one O hC ht₀]; exact hlt _ (by simp)),
      valuation_algebraMap_eq_one O hC ht₀]
  have hvs : O.valuation s < 1 := hlt _ (by simp)
  have hvs0 : O.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  -- the old coordinates
  set l := t ^ a * s ^ (-p) with hl
  set m := t ^ b * s ^ q with hm
  have hmono : ∀ x y : ℤ, l ^ x * m ^ y = t ^ (a * x + b * y) * s ^ (q * y - p * x) := by
    intro x y
    rw [hl, hm, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ ht, ← zpow_add₀ hs]
    ring_nf
  have hvmono : ∀ x y : ℤ, O.valuation (l ^ x * m ^ y) = O.valuation s ^ (q * y - p * x) :=
    fun x y => by rw [hmono, map_mul, map_zpow₀, map_zpow₀, hvt, one_zpow, one_mul]
  have hl0 : l ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)
  have hm0 : m ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs)
  refine ⟨K, inferInstance, inferInstance, O, l, m, hC, hl0, hm0, ?_, fun i j => ?_,
    fun e he => ⟨?_, fun h1 => (hside e he).2 ?_⟩⟩
  · have hzero : ψ B = 0 := (hψ B).2 hγB
    rw [hB, map_sum] at hzero
    rw [f.as_sum, map_sum]
    calc ∑ e ∈ S, aeval ![l, m] (monomial e (f.coeff e))
        = ∑ e ∈ S, (l ^ u.1 * m ^ u.2 * t ^ i₀) *
            ψ (C (f.coeff e) * X 0 ^ (I e - i₀).toNat * X 1 ^ (J e).toNat) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h1 : (l ^ e 0 * m ^ e 1 : K) =
              l ^ u.1 * m ^ u.2 * (t ^ I e * s ^ J e) := by
            rw [← hmono ((e 0 : ℤ) - u.1) ((e 1 : ℤ) - u.2), mul_mul_mul_comm, ← zpow_add₀ hl0,
              ← zpow_add₀ hm0, add_sub_cancel, add_sub_cancel, zpow_natCast, zpow_natCast]
          rw [aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [h1, map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, ψ.commutes,
            ← zpow_natCast t (I e - i₀).toNat, ← zpow_natCast s (J e).toNat,
            Int.toNat_of_nonneg (sub_nonneg.2 (hmin e he)), Int.toNat_of_nonneg (hJ0 e he),
            show t ^ I e = t ^ i₀ * t ^ (I e - i₀) by rw [← zpow_add₀ ht, add_sub_cancel]]
          ring
      _ = 0 := by rw [← Finset.mul_sum, hzero, mul_zero]
  · rw [hvmono, zpow_eq_one_iff_right₀ zero_le hvs.ne, hvq, hvp]
    constructor
    · intro h0; linear_combination -g * h0
    · intro h0
      have : g * (q * j - p * i) = 0 := by linear_combination -h0
      exact (mul_eq_zero.1 this).resolve_left hg
  · rw [hvmono]; change O.valuation s ^ J e ≤ 1; rw [← Int.toNat_of_nonneg (hJ0 e he), zpow_natCast]
    exact pow_le_one₀ zero_le hvs.le
  · rw [hvmono, zpow_eq_one_iff_right₀ zero_le hvs.ne] at h1
    exact h1

end StandardForms.NewtonPolygon
