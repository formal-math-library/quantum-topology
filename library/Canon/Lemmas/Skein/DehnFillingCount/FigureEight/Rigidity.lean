/-
Local rigidity of the representations of the Dehn fillings of the figure-eight knot.
-/
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Representations
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Rigidity of the representations of the fillings of the figure-eight knot

Over a local `ℂ`-algebra with residue field `ℂ` a pair of matrices of determinant one with the
relations of the `p / q` filling, `|p| ≠ 4 |q|`, has constant trace of the first matrix and of the
product: this is `Skein.FigureEightFilling.exists_trace_eq_algebraMap`.
-/

open Matrix IsLocalRing

namespace Skein

namespace FigureEightFilling

section FirstOrder

variable {R : Type*} [CommRing R]

/-- An integer power of a unit `1 + ε` with `ε * ε = 0` is `1 + k * ε`. -/
theorem units_zpow_eq_one_add (w : Rˣ) {ε : R} (hε : ε * ε = 0) (hw : (w : R) = 1 + ε) (k : ℤ) :
    ((w ^ k : Rˣ) : R) = 1 + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, hw]
    push_cast
    linear_combination (k : R) * hε
  | pred k ih =>
    have hinv : ((w⁻¹ : Rˣ) : R) = 1 - ε :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hw]; linear_combination -hε)
    rw [zpow_sub_one, Units.val_mul, ih, hinv]
    push_cast
    linear_combination (k : R) * hε

variable [Algebra ℂ R]

/-- At a parameter of the `p / q` filling the two equations have no solution of first order other
than the parameter itself. -/
theorem eq_zero_of_first_order {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    {m₀ n₀ t₀ : ℂ} (h₀ : m₀ * n₀ = 1) (hm2 : m₀ ^ 2 ≠ 1) (hφ₀ : rileyRel m₀ n₀ t₀ = 0)
    (hs₀ : m₀ ^ p * longitudeEntry m₀ n₀ t₀ ^ q = 1)
    {ε η : R} (hεε : ε * ε = 0) (hεη : ε * η = 0) (hηη : η * η = 0)
    {m n t : R} (hm : m = algebraMap ℂ R m₀ * (1 + ε)) (hn : n = algebraMap ℂ R n₀ * (1 - ε))
    (ht : t = algebraMap ℂ R t₀ + η) (hφ : rileyRel m n t = 0) (u v : Rˣ) (hu : (u : R) = m)
    (hv : (v : R) = longitudeEntry m n t) (hs : u ^ p * v ^ q = 1) : ε = 0 ∧ η = 0 := by
  have hl₀ : longitudeEntry m₀ n₀ t₀ ≠ 0 :=
    left_ne_zero_of_mul_eq_one (longitudeEntry_mul_swap_eq_one h₀ hφ₀)
  set l₀ := longitudeEntry m₀ n₀ t₀ with hl₀def
  set a := -4 * n₀ ^ 4 + 4 * n₀ ^ 2 + 2 * m₀ ^ 2 - 2 * (n₀ ^ 2 + m₀ ^ 2) * t₀ with hadef
  -- the linear part of Riley's relation
  have heq₁ : algebraMap ℂ R (2 * (t₀ - 1) * (m₀ ^ 2 - n₀ ^ 2)) * ε +
      algebraMap ℂ R (2 * t₀ - 3 + (m₀ ^ 2 + n₀ ^ 2)) * η = 0 := by
    have h := congrArg (algebraMap ℂ R) hφ₀
    rw [map_rileyRel, map_zero] at h
    rw [hm, hn, ht] at hφ
    simp only [rileyRel] at h hφ
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    grind
  have hlexp : longitudeEntry m n t = algebraMap ℂ R l₀ +
      (algebraMap ℂ R a * ε + algebraMap ℂ R (n₀ ^ 2 - m₀ ^ 2) * η) := by
    rw [hm, hn, ht, hl₀def, hadef, map_longitudeEntry]
    simp only [longitudeEntry, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
    grind
  -- the linear part of the slope equation
  obtain ⟨δ, hδ⟩ : ∃ δ : R, δ = algebraMap ℂ R l₀⁻¹ *
      (algebraMap ℂ R a * ε + algebraMap ℂ R (n₀ ^ 2 - m₀ ^ 2) * η) := ⟨_, rfl⟩
  have hδδ : δ * δ = 0 := by
    rw [hδ]
    grind
  have hεδ : ε * δ = 0 := by
    rw [hδ]
    grind
  set cm : Rˣ :=
    Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 m₀ (left_ne_zero_of_mul_eq_one h₀))
  set cl : Rˣ := Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 l₀ hl₀)
  have hw₁ : ((cm⁻¹ * u : Rˣ) : R) = 1 + ε := by
    rw [Units.val_mul, hu, hm, ← mul_assoc]
    have : ((cm⁻¹ : Rˣ) : R) * algebraMap ℂ R m₀ = 1 := cm.inv_mul
    rw [this, one_mul]
  have hw₂ : ((cl⁻¹ * v : Rˣ) : R) = 1 + δ := by
    have h1 : ((cl⁻¹ : Rˣ) : R) = algebraMap ℂ R l₀⁻¹ := by
      simp [cl, Units.coe_map_inv]
    rw [Units.val_mul, hv, hlexp, h1, mul_add, ← map_mul, inv_mul_cancel₀ hl₀, map_one, hδ]
  have hc : cm ^ p * cl ^ q = 1 := by
    rw [← map_zpow, ← map_zpow, ← map_mul]
    have : Units.mk0 m₀ (left_ne_zero_of_mul_eq_one h₀) ^ p * Units.mk0 l₀ hl₀ ^ q = 1 :=
      Units.ext (by simpa using hs₀)
    rw [this, map_one]
  have hw : (cm⁻¹ * u) ^ p * (cl⁻¹ * v) ^ q = 1 := by
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, hs, mul_one, inv_zpow, inv_zpow, ← mul_inv, hc,
      inv_one]
  have hval := congrArg Units.val hw
  rw [Units.val_mul, units_zpow_eq_one_add _ hεε hw₁, units_zpow_eq_one_add _ hδδ hw₂,
    Units.val_one] at hval
  have hlin : (p : R) * ε + (q : R) * δ = 0 := by
    linear_combination hval - (p : R) * (q : R) * hεδ
  have heq₂ : algebraMap ℂ R ((p : ℂ) * l₀ + q * a) * ε +
      algebraMap ℂ R ((q : ℂ) * (n₀ ^ 2 - m₀ ^ 2)) * η = 0 := by
    have hll : algebraMap ℂ R l₀ * algebraMap ℂ R l₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hl₀, map_one]
    simp only [map_add, map_mul, map_intCast]
    linear_combination algebraMap ℂ R l₀ * hlin - (q : R) * algebraMap ℂ R l₀ * hδ -
      (q : R) * (algebraMap ℂ R a * ε + algebraMap ℂ R (n₀ ^ 2 - m₀ ^ 2) * η) * hll
  have hdet : IsUnit (algebraMap ℂ R ((2 * (t₀ - 1) * (m₀ ^ 2 - n₀ ^ 2)) *
      ((q : ℂ) * (n₀ ^ 2 - m₀ ^ 2)) -
      (2 * t₀ - 3 + (m₀ ^ 2 + n₀ ^ 2)) * ((p : ℂ) * l₀ + q * a))) := by
    refine (Ne.isUnit fun h => linearDet_ne_zero hpq hp h4 h₀ hm2 hφ₀ hs₀ ?_).map _
    rw [hl₀def, hadef] at h
    linear_combination -h
  constructor
  · refine hdet.mul_right_eq_zero.1 ?_
    simp only [map_sub, map_mul] at heq₁ heq₂ ⊢
    linear_combination (algebraMap ℂ R ↑q * (algebraMap ℂ R (n₀ ^ 2) - algebraMap ℂ R (m₀ ^ 2))) *
      heq₁ - algebraMap ℂ R (2 * t₀ - 3 + (m₀ ^ 2 + n₀ ^ 2)) * heq₂
  · refine hdet.mul_right_eq_zero.1 ?_
    simp only [map_sub, map_mul] at heq₁ heq₂ ⊢
    linear_combination (algebraMap ℂ R 2 * (algebraMap ℂ R t₀ - algebraMap ℂ R 1) *
      (algebraMap ℂ R (m₀ ^ 2) - algebraMap ℂ R (n₀ ^ 2))) * heq₂ -
      algebraMap ℂ R ((p : ℂ) * l₀ + q * a) * heq₁

omit [Algebra ℂ R] in
/-- An identity of two by two matrices: for `A` of determinant one and trace `x`, `x ^ 2 - 5`
times a matrix `E` is a combination of the images of `A E A⁻¹ + A⁻¹ E A - 3 E`. -/
theorem sq_sub_five_smul (A : SpecialLinearGroup (Fin 2) R) (E P : Matrix (Fin 2) (Fin 2) R)
    (hP : P = (A : Matrix (Fin 2) (Fin 2) R) * E * ((A⁻¹ : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) + ((A⁻¹ : SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) * E * (A : Matrix (Fin 2) (Fin 2) R) - (E + E + E)) :
    ((A : Matrix (Fin 2) (Fin 2) R).trace ^ 2 - 5) • E =
      (3 - (A : Matrix (Fin 2) (Fin 2) R).trace ^ 2) • P +
        (A : Matrix (Fin 2) (Fin 2) R).trace • ((A : Matrix (Fin 2) (Fin 2) R) * P +
          P * (A : Matrix (Fin 2) (Fin 2) R)) -
        ((A : Matrix (Fin 2) (Fin 2) R) * P * (A : Matrix (Fin 2) (Fin 2) R) +
          (A : Matrix (Fin 2) (Fin 2) R) * P * (A : Matrix (Fin 2) (Fin 2) R)) := by
  subst hP
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> grind

end FirstOrder

section Local

variable {S : Type*} [CommRing S] [IsLocalRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)

/-- In a local `ℂ`-algebra with residue map `π` the maximal ideal is the kernel of `π`. -/
theorem mem_maximalIdeal_iff_eq_zero {s : S} : s ∈ maximalIdeal S ↔ π s = 0 := by
  have hsurj : Function.Surjective π := fun c => ⟨algebraMap ℂ S c, by simp⟩
  have hker := RingHom.ker_isMaximal_of_surjective π.toRingHom hsurj
  rw [← eq_maximalIdeal hker, RingHom.mem_ker]
  exact Iff.rfl

/-- In a local `ℂ`-algebra with residue map `π` the elements not killed by `π` are units. -/
theorem isUnit_of_apply_ne_zero {s : S} (h : π s ≠ 0) : IsUnit s := by
  by_contra hs
  exact h ((mem_maximalIdeal_iff_eq_zero π).1 ((mem_maximalIdeal s).2 hs))

omit [Algebra ℂ S] in
/-- Nakayama's lemma for a finitely generated ideal of a local ring. -/
theorem eq_bot_of_le_maximalIdeal_mul {J : Ideal S} (hJ : J.FG) (h : J ≤ maximalIdeal S * J) :
    J = ⊥ :=
  Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) J hJ (by rwa [smul_eq_mul])
    (maximalIdeal_le_jacobson ⊥)

omit [Algebra ℂ S] in
/-- In the quotient by the product of the maximal ideal with `J` the product of two elements of
`J` is zero. -/
theorem mk_mul_mk_eq_zero {J : Ideal S} (hJ : J ≤ maximalIdeal S) {a b : S} (ha : a ∈ J)
    (hb : b ∈ J) : Ideal.Quotient.mk (maximalIdeal S * J) a *
      Ideal.Quotient.mk (maximalIdeal S * J) b = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_mul (hJ ha) hb

/-- A pair of triangular matrices with the relations of the filling, the lower left entry of the
second a unit, has constant diagonal and constant trace of the product. -/
theorem eq_algebraMap_of_isFillingPair_triangular {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {m n c d : S} (h : m * n = 1) (hd : π d ≠ 0)
    (hf : IsFillingPair p q (upperMatrix m n c h) (lowerMatrix m n d h)) :
    m = algebraMap ℂ S (π m) ∧ c * d = algebraMap ℂ S (π (c * d)) := by
  have h₀ : π m * π n = 1 := by rw [← map_mul, h, map_one]
  have hu₀ : SpecialLinearGroup.map π.toRingHom (upperMatrix m n c h) =
      upperMatrix (π m) (π n) (π c) h₀ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_upperMatrix]
  have hl₀' : SpecialLinearGroup.map π.toRingHom (lowerMatrix m n d h) =
      lowerMatrix (π m) (π n) (π d) h₀ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_lowerMatrix]
  have hf₀ := hf.map (SpecialLinearGroup.map π.toRingHom)
  rw [hu₀, hl₀'] at hf₀
  obtain ⟨-, hm2, hφ₀, hs₀⟩ := parameter_of_isFillingPair_triangular hp h₀ hd hf₀
  rw [← map_mul] at hφ₀ hs₀
  have hmu : IsUnit m := .of_mul_eq_one _ h
  have hφ : rileyRel m n (c * d) = 0 :=
    ((hmu.mul (isUnit_of_apply_ne_zero π hd)).mul_right_eq_zero).1
      (mul_rileyRel_eq_zero h hf.1)
  obtain ⟨hl1, hl0⟩ := longitudeWord_apply h hφ
  set um : Sˣ := ⟨m, n, h, by rw [mul_comm, h]⟩ with hum
  set ul : Sˣ := ⟨longitudeEntry m n (c * d), longitudeEntry n m (c * d),
    longitudeEntry_mul_swap_eq_one h hφ,
    by rw [mul_comm, longitudeEntry_mul_swap_eq_one h hφ]⟩ with hul
  have hs : um ^ p * ul ^ q = 1 :=
    units_zpow_mul_zpow_eq_one (by simp [coe_upperMatrix]) hl1 um ul
      (by simp [coe_upperMatrix, hum]) hl0 hf.2
  set a := m - algebraMap ℂ S (π m) with ha
  set b := c * d - algebraMap ℂ S (π (c * d)) with hb
  set J : Ideal S := Ideal.span {a, b} with hJ
  have hJle : J ≤ maximalIdeal S := by
    rw [hJ, Ideal.span_le, Set.pair_subset_iff]
    constructor <;> rw [SetLike.mem_coe, mem_maximalIdeal_iff_eq_zero π] <;> simp [ha, hb]
  have haJ : a ∈ J := Ideal.subset_span (by simp)
  have hbJ : b ∈ J := Ideal.subset_span (by simp)
  suffices hle : J ≤ maximalIdeal S * J by
    have hbot := eq_bot_of_le_maximalIdeal_mul (J := J) (Submodule.fg_span (Set.toFinite _)) hle
    rw [hJ, Ideal.span_eq_bot] at hbot
    exact ⟨sub_eq_zero.1 (hbot a (by simp)), sub_eq_zero.1 (hbot b (by simp))⟩
  set mk := Ideal.Quotient.mk (maximalIdeal S * J) with hmk
  have hm0 : π m ≠ 0 := left_ne_zero_of_mul_eq_one h₀
  set ε := mk (algebraMap ℂ S (π n)) * mk a with hεdef
  have hnn : mk (algebraMap ℂ S (π m)) * mk (algebraMap ℂ S (π n)) = 1 := by
    rw [← map_mul, ← map_mul, h₀, map_one, map_one]
  have hεε : ε * ε = 0 := by
    rw [hεdef, mul_mul_mul_comm, mk_mul_mk_eq_zero hJle haJ haJ, mul_zero]
  have hεη : ε * mk b = 0 := by
    rw [hεdef, mul_assoc, mk_mul_mk_eq_zero hJle haJ hbJ, mul_zero]
  have hmε : mk m = mk (algebraMap ℂ S (π m)) * (1 + ε) := by
    rw [hεdef, ha, map_sub]
    linear_combination -(mk m - mk (algebraMap ℂ S (π m))) * hnn
  have hnε : mk n = mk (algebraMap ℂ S (π n)) * (1 - ε) := by
    have h1 : mk m * mk n = 1 := by rw [← map_mul, h, map_one]
    rw [hmε] at h1
    linear_combination -(mk n) * hnn + mk (algebraMap ℂ S (π n)) * (1 - ε) * h1 +
      mk (algebraMap ℂ S (π n)) * mk (algebraMap ℂ S (π m)) * mk n * hεε
  have hzero := eq_zero_of_first_order (R := S ⧸ maximalIdeal S * J) hpq hp h4 h₀ hm2 hφ₀ hs₀
    hεε hεη (mk_mul_mk_eq_zero hJle hbJ hbJ) (m := mk m) (n := mk n) (t := mk (c * d))
    hmε hnε (by rw [hb, map_sub, ← Ideal.Quotient.mk_algebraMap]; ring)
    (by rw [← map_rileyRel, hφ, map_zero])
    (Units.map mk.toMonoidHom um) (Units.map mk.toMonoidHom ul) rfl
    (by rw [← map_longitudeEntry]; rfl) (by rw [← map_zpow, ← map_zpow, ← map_mul, hs, map_one])
  rw [hJ, Ideal.span_le, Set.pair_subset_iff]
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.1 ?_, Ideal.Quotient.eq_zero_iff_mem.1 hzero.2⟩
  calc mk a = mk (algebraMap ℂ S (π m)) * ε := by
        rw [hεdef, ← mul_assoc, hnn, one_mul]
    _ = 0 := by rw [hzero.1, mul_zero]

/-- If the two matrices of a filling pair agree at the closed point and the residual trace `x`
satisfies `x ^ 2 ≠ 5`, they are equal. -/
theorem eq_of_map_eq {p q : ℤ} {A B : SpecialLinearGroup (Fin 2) S} (hf : IsFillingPair p q A B)
    (hAB : SpecialLinearGroup.map π.toRingHom A = SpecialLinearGroup.map π.toRingHom B)
    (hx : π (A : Matrix (Fin 2) (Fin 2) S).trace ^ 2 ≠ 5) : A = B := by
  set G : Matrix (Fin 2) (Fin 2) S := ((B * A⁻¹ : SpecialLinearGroup (Fin 2) S) :
    Matrix (Fin 2) (Fin 2) S) with hG
  set J : Ideal S := Ideal.span (Set.range fun ij : Fin 2 × Fin 2 => (G - 1) ij.1 ij.2) with hJ
  have hentry : ∀ i j, (G - 1) i j ∈ J := fun i j => Ideal.subset_span ⟨(i, j), rfl⟩
  have hJle : J ≤ maximalIdeal S := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal_iff_eq_zero π]
    have h1 : SpecialLinearGroup.map π.toRingHom (B * A⁻¹) = 1 := by
      rw [map_mul, map_inv, hAB, mul_inv_cancel]
    have h2 := congrFun (congrFun (congrArg Subtype.val h1) i) j
    simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      SpecialLinearGroup.coe_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    change π ((G - 1) i j) = 0
    rw [Matrix.sub_apply, map_sub, hG, h2, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  suffices hle : J ≤ maximalIdeal S * J by
    have hbot := eq_bot_of_le_maximalIdeal_mul (J := J) (Submodule.fg_span (Set.finite_range _)) hle
    have h1 : B * A⁻¹ = 1 := by
      apply Subtype.ext
      ext i j
      have := hentry i j
      rw [hbot, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
      simpa [hG] using this
    exact (mul_inv_eq_one.1 h1).symm
  set mk := Ideal.Quotient.mk (maximalIdeal S * J) with hmk
  set φ := SpecialLinearGroup.map (n := Fin 2) mk with hφdef
  set a := φ A with hadef
  set g := φ (B * A⁻¹) with hgdef
  set e : Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J) := (G - 1).map mk with hedef
  have hge : (g : Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J)) = 1 + e := by
    rw [hgdef, hφdef, hedef, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ← hG,
      Matrix.map_sub _ (map_sub mk), Matrix.map_one _ (map_zero mk) (map_one mk),
      add_sub_cancel]
  have hquad : ∀ X : Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J), e * X * e = 0 := by
    intro X
    have hprod : ∀ i j k l, e i j * e k l = 0 := fun i j k l =>
      mk_mul_mk_eq_zero hJle (hentry i j) (hentry k l)
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    linear_combination X 0 0 * hprod i 0 0 j + X 0 1 * hprod i 0 1 j + X 1 0 * hprod i 1 0 j +
      X 1 1 * hprod i 1 1 j
  have hgi : ((g⁻¹ : SpecialLinearGroup (Fin 2) (S ⧸ maximalIdeal S * J)) :
      Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J)) = 1 - e := by
    have h1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, hge] at h1
    have h2 := hquad 1
    rw [mul_one] at h2
    calc _ = _ * ((1 + e) * (1 - e)) := by
          rw [show (1 + e) * (1 - e) = 1 by
            calc (1 + e) * (1 - e) = 1 - e * e := by noncomm_ring
              _ = 1 := by rw [h2, sub_zero], mul_one]
      _ = 1 - e := by rw [← mul_assoc, h1, one_mul]
  have hrel : (a⁻¹ * g * a) * g⁻¹ * (a * g * a⁻¹) = g * g := by
    have h1 : Related (φ A) (φ B) := (hf.map φ).1
    have hB : φ B = g * a := by rw [hgdef, hadef, ← map_mul, inv_mul_cancel_right]
    rw [Related, ← hadef, hB] at h1
    calc _ = a⁻¹ * (g * a) * a * (g * a)⁻¹ * a * (g * a) * (a * a)⁻¹ := by group
      _ = (g * a) * a⁻¹ * (g * a) * a * (a * a)⁻¹ := by rw [h1]
      _ = g * g := by group
  have hmat := congrArg Subtype.val hrel
  simp only [SpecialLinearGroup.coe_mul] at hmat
  generalize hadj : ((a⁻¹ : SpecialLinearGroup (Fin 2) (S ⧸ maximalIdeal S * J)) :
    Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J)) = a' at hmat
  generalize haa : (a : Matrix (Fin 2) (Fin 2) (S ⧸ maximalIdeal S * J)) = a₀ at hmat
  rw [hge, hgi] at hmat
  have ha1 : a' * a₀ = 1 := by
    rw [← hadj, ← haa, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]
    rfl
  have ha2 : a₀ * a' = 1 := by
    rw [← hadj, ← haa, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  have hP : a₀ * e * a' + a' * e * a₀ - (e + e + e) = 0 := by
    have q1 : a' * e * a₀ * e = 0 := by
      calc _ = a' * (e * a₀ * e) := by noncomm_ring
        _ = 0 := by rw [hquad, mul_zero]
    have q2 : a' * e * a₀ * (a₀ * e * a') = 0 := by
      calc _ = a' * (e * (a₀ * a₀) * e) * a' := by noncomm_ring
        _ = 0 := by rw [hquad, mul_zero, zero_mul]
    have q3 : e * (a₀ * e * a') = 0 := by
      calc _ = (e * a₀ * e) * a' := by noncomm_ring
        _ = 0 := by rw [hquad, zero_mul]
    have q4 : e * e = 0 := by simpa using hquad 1
    have e1 : a' * (1 + e) * a₀ = 1 + a' * e * a₀ := by
      rw [mul_add, add_mul, mul_one, ha1]
    have e2 : a₀ * (1 + e) * a' = 1 + a₀ * e * a' := by
      rw [mul_add, add_mul, mul_one, ha2]
    rw [e1, e2] at hmat
    have hexp : (1 + a' * e * a₀) * (1 - e) * (1 + a₀ * e * a') - (1 + e) * (1 + e) =
        a₀ * e * a' + a' * e * a₀ - (e + e + e) - a' * e * a₀ * e + a' * e * a₀ * (a₀ * e * a') -
          e * (a₀ * e * a') - a' * e * a₀ * e * (a₀ * e * a') - e * e := by
      noncomm_ring
    rw [hmat, sub_self, q1, q2, q3, q4, zero_mul, sub_zero, add_zero, sub_zero, sub_zero,
      sub_zero] at hexp
    exact hexp.symm
  have hkey := sq_sub_five_smul a e 0 (by rw [hadj, haa, hP])
  simp only [mul_zero, zero_mul, add_zero, smul_zero, sub_zero] at hkey
  have hunit : IsUnit ((A : Matrix (Fin 2) (Fin 2) S).trace ^ 2 - 5) :=
    isUnit_of_apply_ne_zero π (by simpa [map_sub, map_ofNat, sub_ne_zero] using hx)
  rw [hJ, Ideal.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((hunit.map mk).mul_right_eq_zero.1 ?_)
  have h3 := congrFun (congrFun hkey i) j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h3
  refine Eq.trans ?_ h3
  congr 1

/-- A matrix of finite order and determinant one over the local algebra has constant trace. -/
theorem trace_eq_algebraMap_of_pow_eq_one {A : SpecialLinearGroup (Fin 2) S} {N : ℕ} (hN : N ≠ 0)
    (hA : A ^ N = 1) {m n : S} (h : m * n = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) S).trace = m + n) :
    (A : Matrix (Fin 2) (Fin 2) S).trace =
      algebraMap ℂ S (π (A : Matrix (Fin 2) (Fin 2) S).trace) := by
  have hAN : (A : Matrix (Fin 2) (Fin 2) S) ^ N = 1 := by
    rw [← SpecialLinearGroup.coe_pow, hA, SpecialLinearGroup.coe_one]
  set A₀ : Matrix (Fin 2) (Fin 2) S := (A : Matrix (Fin 2) (Fin 2) S) with hA₀
  have hdet : A₀ 0 0 * A₀ 1 1 - A₀ 0 1 * A₀ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.det_coe
  have h₀ : π m * π n = 1 := by rw [← map_mul, h, map_one]
  -- a root `x` of the characteristic polynomial with a unit entry of `A - y` is a root of unity
  have key : ∀ x y : S, x * y = 1 → A₀.trace = x + y →
      (∃ i j, π ((A₀ - y • 1) i j) ≠ 0) → A₀.trace = algebraMap ℂ S (π A₀.trace) := by
    rintro x y hxy htxy ⟨i, j, hij⟩
    rw [Matrix.trace_fin_two] at htxy
    have hAx : A₀ * (A₀ - y • 1) = x • (A₀ - y • 1) := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
    have hpow : ∀ k : ℕ, A₀ ^ k * (A₀ - y • 1) = x ^ k • (A₀ - y • 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, hAx, Matrix.mul_smul, ih, smul_smul, pow_succ']
    have hx : x ^ N = 1 := by
      have h1 := congrFun (congrFun (hpow N) i) j
      rw [hAN, one_mul, Matrix.smul_apply, smul_eq_mul] at h1
      have h2 : (x ^ N - 1) * (A₀ - y • 1) i j = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((isUnit_of_apply_ne_zero π hij).mul_left_eq_zero.1 h2)
    have hxc : x = algebraMap ℂ S (π x) := by
      set c := algebraMap ℂ S (π x)
      have hc : c ^ N = 1 := by rw [← map_pow, ← map_pow, hx, map_one, map_one]
      have hg := geom_sum₂_mul x c N
      rw [hx, hc, sub_self] at hg
      refine sub_eq_zero.1 ((isUnit_of_apply_ne_zero π ?_).mul_right_eq_zero.1 hg)
      have hterm : ∀ i ∈ Finset.range N,
          π (x ^ i * c ^ (N - 1 - i)) = π x ^ (N - 1) := fun i hi => by
        rw [map_mul, map_pow, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply,
          ← pow_add]
        congr 1
        have := Finset.mem_range.1 hi
        omega
      rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ ?_)
      exact left_ne_zero_of_mul_eq_one (b := π y) (by rw [← map_mul, hxy, map_one])
    have hyc : y = algebraMap ℂ S (π y) := by
      have h1 : x * algebraMap ℂ S (π y) = 1 := by
        rw [hxc, ← map_mul, ← map_mul, hxy, map_one, map_one]
      exact (left_inv_eq_right_inv (by rw [mul_comm, hxy]) h1)
    rw [Matrix.trace_fin_two, htxy, map_add, map_add, ← hxc, ← hyc]
  by_cases hn : ∃ i j, π ((A₀ - n • 1) i j) ≠ 0
  · exact key m n h htr hn
  by_cases hm : ∃ i j, π ((A₀ - m • 1) i j) ≠ 0
  · exact key n m (by rw [mul_comm, h]) (by rw [htr, add_comm]) hm
  push Not at hn hm
  -- now `A` is a scalar `e = ±1` at the closed point
  have hmn : π m = π n := by
    have e1 := hn 0 0
    have e2 := hm 0 0
    simp [sub_eq_zero] at e1 e2
    exact e2.symm.trans e1
  set e := algebraMap ℂ S (π m) with he
  have he2 : e * e = 1 := by rw [he, ← map_mul]; nth_rw 2 [hmn]; rw [h₀, map_one]
  set g : Matrix (Fin 2) (Fin 2) S := e • A₀ with hg
  have hg2 : g ^ (2 * N) = 1 := by
    rw [hg, smul_pow, pow_mul, sq, he2, one_pow, one_smul, mul_comm, pow_mul, hAN, one_pow]
  have hgπ : π.toRingHom.mapMatrix g = 1 := by
    ext i j
    have := hm i j
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [hg, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    change π e * π (A₀ i j) = _
    rw [this, Matrix.smul_apply, smul_eq_mul, map_mul, he, AlgHom.commutes,
      Algebra.algebraMap_self_apply, ← mul_assoc]
    nth_rw 2 [hmn]
    rw [h₀, one_mul, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hsum : IsUnit (∑ k ∈ Finset.range (2 * N), g ^ k) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_of_apply_ne_zero π ?_
    change π.toRingHom _ ≠ 0
    rw [RingHom.map_det, map_sum]
    simp only [map_pow, hgπ, one_pow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hg1 : g = 1 := by
    refine sub_eq_zero.1 (hsum.mul_right_eq_zero.1 ?_)
    rw [geom_sum_mul, hg2, sub_self]
  have hA1 : A₀ = e • 1 := by rw [← hg1, hg, smul_smul, he2, one_smul]
  rw [hA1, Matrix.trace_smul, Matrix.trace_one, he]
  simp [map_ofNat π, map_ofNat (algebraMap ℂ S)]

/-- **Rigidity.**  For `|p| ≠ 4 |q|` a pair with the relations of the `p / q` filling over a local
`ℂ`-algebra with residue field `ℂ` has constant traces of the first matrix and of the product. -/
theorem exists_trace_eq_algebraMap {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {A B : SpecialLinearGroup (Fin 2) S} (hf : IsFillingPair p q A B)
    {m n : S} (h : m * n = 1) (htr : (A : Matrix (Fin 2) (Fin 2) S).trace = m + n) :
    (A : Matrix (Fin 2) (Fin 2) S).trace =
        algebraMap ℂ S (π (A : Matrix (Fin 2) (Fin 2) S).trace) ∧
      ((A * B : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S).trace =
        algebraMap ℂ S (π ((A * B : SpecialLinearGroup (Fin 2) S) :
          Matrix (Fin 2) (Fin 2) S).trace) := by
  have h₀ : π m * π n = 1 := by rw [← map_mul, h, map_one]
  have hf₀ := hf.map (SpecialLinearGroup.map π.toRingHom)
  have htr₀ : ((SpecialLinearGroup.map π.toRingHom A : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = π m + π n := by
    rw [← map_add, ← htr]
    simp [Matrix.trace_fin_two]
  rcases eq_or_exists_conj_triangular hp hf₀ h₀ htr₀ with hAB | ⟨P₀, c, d, hA, hB, hc, hd, -⟩
  · have hf1 := hf₀
    rw [← hAB, IsFillingPair, longitudeWord_self, one_zpow, mul_one] at hf1
    obtain ⟨P, a, ha⟩ := exists_conj_upperMatrix_complex _ h₀ htr₀
    have hpow : (π m) ^ p = 1 := by
      have h1 : upperMatrix (π m) (π n) a h₀ ^ p = 1 := by
        rw [← ha, ← MulAut.conj_apply, ← map_zpow, hf1.2, map_one]
      simpa using congrArg Units.val (units_zpow_mul_zpow_eq_one (q := 0)
        (X := upperMatrix (π m) (π n) a h₀) (Y := 1) (by simp [coe_upperMatrix]) (by simp)
        (Units.mk0 (π m) (left_ne_zero_of_mul_eq_one h₀)) 1 (by simp [coe_upperMatrix]) (by simp)
        (by rw [zpow_zero, mul_one, h1]))
    have hAB' : A = B := eq_of_map_eq π hf hAB fun h5 => sq_add_sq_ne_three hp h₀ hpow <| by
      rw [htr, map_add] at h5
      linear_combination h5 - 2 * h₀
    subst hAB'
    have hAp : A ^ p = 1 := by
      simpa [longitudeWord_self] using hf.2
    have hx := trace_eq_algebraMap_of_pow_eq_one π (Int.natAbs_ne_zero.2 hp)
      (pow_natAbs_eq_one.2 hAp) h htr
    refine ⟨hx, ?_⟩
    have hsq : ((A * A : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S).trace =
        (A : Matrix (Fin 2) (Fin 2) S).trace ^ 2 - 2 := by
      have hdet := A.det_coe
      rw [Matrix.det_fin_two] at hdet
      simp [SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -2 * hdet
    rw [hsq, map_sub, map_pow, map_ofNat, map_sub, map_pow, map_ofNat, ← hx]
  · set P := SpecialLinearGroup.map (algebraMap ℂ S) P₀ with hP
    have hPπ : SpecialLinearGroup.map π.toRingHom P = P₀ := by
      apply Subtype.ext
      ext i j
      simp [hP]
    generalize hA₁ : P * A * P⁻¹ = A₁
    generalize hB₁ : P * B * P⁻¹ = B₁
    have hA₁π : SpecialLinearGroup.map π.toRingHom A₁ = upperMatrix (π m) (π n) c h₀ := by
      rw [← hA, ← hA₁, map_mul, map_mul, map_inv, hPπ]
    have hB₁π : SpecialLinearGroup.map π.toRingHom B₁ = lowerMatrix (π m) (π n) d h₀ := by
      rw [← hB, ← hB₁, map_mul, map_mul, map_inv, hPπ]
    have e01 : π ((A₁ : Matrix (Fin 2) (Fin 2) S) 0 1) = c := by
      simpa [coe_upperMatrix] using congrFun (congrFun (congrArg Subtype.val hA₁π) 0) 1
    have e00 : π ((A₁ : Matrix (Fin 2) (Fin 2) S) 0 0) = π m := by
      simpa [coe_upperMatrix] using congrFun (congrFun (congrArg Subtype.val hA₁π) 0) 0
    obtain ⟨s, hs, hA₂⟩ := exists_conj_upperMatrix h
      (A := A₁) (by rw [← hA₁, trace_conj, htr]) (isUnit_of_apply_ne_zero π (e01.symm ▸ hc))
    have hs0 : π s = 0 := by
      have := congrArg π hs
      rw [map_mul, map_sub, e01, e00, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right hc
    generalize hB₂ : lowerMatrix 1 1 s (one_mul 1) * B₁ *
      (lowerMatrix 1 1 s (one_mul 1))⁻¹ = B₂
    have hB₂π : π ((B₂ : Matrix (Fin 2) (Fin 2) S) 1 0) = d := by
      have h1 : SpecialLinearGroup.map π.toRingHom (lowerMatrix 1 1 s (one_mul 1)) = 1 := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [coe_lowerMatrix, hs0]
      have h2 : SpecialLinearGroup.map π.toRingHom B₂ = lowerMatrix (π m) (π n) d h₀ := by
        rw [← hB₂, map_mul, map_mul, map_inv, h1, hB₁π, one_mul, inv_one, mul_one]
      simpa [coe_lowerMatrix] using congrFun (congrFun (congrArg Subtype.val h2) 1) 0
    have htrB : (B₂ : Matrix (Fin 2) (Fin 2) S).trace = m + n := by
      rw [← hB₂, trace_conj, ← hB₁, trace_conj, hf.1.trace_eq, htr]
    obtain ⟨r, hr⟩ := exists_conj_lowerMatrix h htrB
      (isUnit_of_apply_ne_zero π (hB₂π.symm ▸ hd))
    set Q := upperMatrix 1 1 r (one_mul 1) * lowerMatrix 1 1 s (one_mul 1) * P with hQ
    have hQA : Q * A * Q⁻¹ =
        upperMatrix m n ((A₁ : Matrix (Fin 2) (Fin 2) S) 0 1 + r * (n - m)) h := by
      rw [← conj_upperMatrix m n _ r h, ← hA₂, ← hA₁, hQ]
      simp only [_root_.mul_inv_rev, mul_assoc]
    have hQB : Q * B * Q⁻¹ = lowerMatrix m n ((B₂ : Matrix (Fin 2) (Fin 2) S) 1 0) h := by
      rw [← hr, ← hB₂, ← hB₁, hQ]
      simp only [_root_.mul_inv_rev, mul_assoc]
    have hf' := hf.map (MulAut.conj Q).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hQA, hQB] at hf'
    obtain ⟨hm, ht⟩ :=
      eq_algebraMap_of_isFillingPair_triangular π hpq hp h4 h (hB₂π.symm ▸ hd) hf'
    have hn : n = algebraMap ℂ S (π n) := by
      refine left_inv_eq_right_inv (a := m) (by rw [mul_comm, h]) ?_
      rw [hm, ← map_mul, h₀, map_one]
    refine ⟨by rw [htr, map_add, map_add, ← hm, ← hn], ?_⟩
    have hprod : ((A * B : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S).trace =
        m ^ 2 + n ^ 2 + ((A₁ : Matrix (Fin 2) (Fin 2) S) 0 1 + r * (n - m)) *
          (B₂ : Matrix (Fin 2) (Fin 2) S) 1 0 := by
      rw [← trace_upperMatrix_mul_lowerMatrix m n _ _ h, ← hQA, ← hQB, ← trace_conj Q (A * B)]
      rw [show Q * A * Q⁻¹ * (Q * B * Q⁻¹) = Q * (A * B) * Q⁻¹ by simp [mul_assoc]]
    rw [hprod]
    simp only [map_add, map_pow]
    rw [← hm, ← hn, ← ht]

end Local

end FigureEightFilling

end Skein
