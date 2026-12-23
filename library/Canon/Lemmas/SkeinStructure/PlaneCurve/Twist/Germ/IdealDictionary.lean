/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.XExpansion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.YExpansion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.CutSwap
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Window

/-!
# Ideals of a Weierstrass germ as subspaces of the window

For a distinguished polynomial `W` of degree `n` the ideals of colength `l` of its germ are, through
the projection of a truncation onto the window of length `l + 1`, the subspaces stable under `x`
and `y` of colength `l`; the number of generators is the dimension that `x` and `y` leave over.

## Main definitions

* `SkeinStructure.PlaneCurve.windowExpansion`: a series in the coordinates of the window.

## Main results

* `SkeinStructure.PlaneCurve.exists_windowMap`, `SkeinStructure.PlaneCurve.exists_windowProjection`.
-/

open Module Polynomial
open SkeinStructure.PlaneGerm (xSeries toSeries coeff_toSeries IsYRegular exists_toSeries_add_mul
  xVar eq_pow_mul_shift)
open SkeinStructure.Constructible (generatorCount_add_finrank_truncate truncate_maximalIdeal_mul)
open _root_.PlaneCurve (convergentSeries LocalRing Truncation truncate nestedPairs generatorCount
  maximalIdeal truncationX toTruncation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SkeinStructure.PlaneCurve

variable (W : Polynomial xSeries) (L : ℕ)

/-- A high power of `y` lies in the ideal of the window of a distinguished polynomial. -/
theorem X_pow_mem_truncIdeal
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) :
    (Polynomial.X : Polynomial (PowerSeries ℂ)) ^ ((W.map xExpansion).natDegree * L) ∈
      truncIdeal (W.map xExpansion) L := by
  set f := W.map xExpansion
  obtain ⟨r, hr⟩ : Polynomial.C PowerSeries.X ∣ Polynomial.X ^ f.natDegree - f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [PowerSeries.X_dvd_iff, ← Polynomial.coeff_map, Polynomial.map_sub, h0]
    simp
  have h : (Polynomial.X : Polynomial (PowerSeries ℂ)) ^ (f.natDegree * L) -
      (Polynomial.C PowerSeries.X * r) ^ L ∈ truncIdeal f L := by
    rw [pow_mul]
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (Polynomial.X ^ f.natDegree)
      (Polynomial.C PowerSeries.X * r) L
    rw [hc, ← hr, sub_sub_cancel]
    exact Ideal.mul_mem_right _ _ self_mem_truncIdeal
  have h' : (Polynomial.C PowerSeries.X * r) ^ L ∈ truncIdeal f L := by
    rw [mul_pow, ← map_pow]
    exact Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal
  simpa using Ideal.add_mem _ h h'

variable {L}

/-- Expanding the coefficients keeps the degree. -/
theorem natDegree_map_xExpansion (hW : W.Monic) :
    (W.map xExpansion).natDegree = W.natDegree :=
  hW.natDegree_map _

/-- The germ of a distinguished polynomial of degree `n` is regular of order `n` in `y`. -/
theorem isYRegular_toSeries (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) :
    IsYRegular W.natDegree (toSeries W) := by
  have h : ∀ j, MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) j) (toSeries W).1 =
      if j = W.natDegree then 1 else 0 := fun j => by
    have h1 := congrArg (fun p => Polynomial.coeff p j) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, natDegree_map_xExpansion W hW] at h1
    rw [coeff_toSeries]
    simpa [xExpansion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] using h1
  exact ⟨fun j hj => by rw [h, if_neg hj.ne], by rw [h, if_pos rfl]; exact one_ne_zero⟩

/-- The expansion in powers of `y` cut at `y ^ (n L)`, in the coordinates of the window of
length `L`. -/
def windowExpansion (W : Polynomial xSeries) (L : ℕ) :
    convergentSeries →ₗ[ℂ] (Fin L × Fin (W.map xExpansion).natDegree → ℂ) :=
  (toCoord (W.map xExpansion) L).comp
    { toFun := fun g => PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion g)
      map_add' := fun g h => by simp
      map_smul' := fun c g => Polynomial.ext fun i => PowerSeries.ext fun j => by
        rw [RingHom.id_apply, map_smul yExpansion c g]
        simp only [PowerSeries.coeff_trunc, Polynomial.coeff_smul]
        split_ifs <;> simp }

variable {W}

/-- Only the powers of `y` below `n L` matter in the window. -/
theorem windowExpansion_eq_toCoord (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree)
    {g : convergentSeries} {q : Polynomial (PowerSeries ℂ)}
    (h : ∀ i < (W.map xExpansion).natDegree * L,
      PowerSeries.coeff i (yExpansion g) = q.coeff i) :
    windowExpansion W L g = toCoord (W.map xExpansion) L q := by
  show toCoord _ L (PowerSeries.trunc _ (yExpansion g)) = _
  refine (toCoord_eq_iff (hW.map _) _ _).2 ?_
  obtain ⟨c, hc⟩ : Polynomial.X ^ ((W.map xExpansion).natDegree * L) ∣
      PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion g) - q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hi, h i hi, sub_self]
  rw [hc]
  exact Ideal.mul_mem_right _ _ (X_pow_mem_truncIdeal W L h0)

/-- Multiplication by `x` goes to that of the window. -/
theorem windowExpansion_X_zero_mul (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) (g : convergentSeries) :
    windowExpansion W L (_root_.PlaneCurve.X 0 * g) =
      mulX L (W.map xExpansion).natDegree (windowExpansion W L g) := by
  rw [windowExpansion_eq_toCoord hW h0 (q := Polynomial.C PowerSeries.X *
    PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion g)) fun i hi => ?_,
    toCoord_C_X_mul]
  · rfl
  · rw [map_mul, yExpansion_X_zero, PowerSeries.coeff_C_mul, Polynomial.coeff_C_mul,
      PowerSeries.coeff_trunc, if_pos hi]

/-- Multiplication by `y` goes to that of the window. -/
theorem windowExpansion_X_one_mul (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) (g : convergentSeries) :
    windowExpansion W L (_root_.PlaneCurve.X 1 * g) =
      mulY (W.map xExpansion) L (W.map xExpansion).natDegree (windowExpansion W L g) := by
  rw [windowExpansion_eq_toCoord hW h0 (q := Polynomial.X *
    PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion g)) fun i hi => ?_,
    toCoord_X_mul (hW.map _)]
  · rfl
  · rw [map_mul, yExpansion_X_one]
    cases i with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_X_mul, PowerSeries.coeff_trunc,
        if_pos (by omega)]

/-- The germ and the high powers of the maximal ideal vanish in the window. -/
theorem windowExpansion_eq_zero (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) {g : convergentSeries}
    (hg : g ∈ Ideal.span {toSeries W} ⊔
      _root_.PlaneCurve.origin ^ (((W.map xExpansion).natDegree + 1) * L)) :
    windowExpansion W L g = 0 := by
  have hmulW : ∀ a, windowExpansion W L (toSeries W * a) = 0 := fun a => by
    rw [windowExpansion_eq_toCoord hW h0
      (q := W.map xExpansion * PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion a))
      fun i hi => ?_,
      toCoord_eq_zero_iff (hW.map _)]
    · exact Ideal.mul_mem_right _ _ self_mem_truncIdeal
    · rw [map_mul, yExpansion_toSeries, PowerSeries.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]
  have hkill0 : ∀ a, windowExpansion W L (_root_.PlaneCurve.X 0 ^ L * a) = 0 := fun a => by
    rw [windowExpansion_eq_toCoord hW h0 (q := Polynomial.C (PowerSeries.X ^ L) *
      PowerSeries.trunc ((W.map xExpansion).natDegree * L) (yExpansion a)) fun i hi => ?_,
      toCoord_eq_zero_iff (hW.map _)]
    · exact Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal
    · rw [map_mul, map_pow, yExpansion_X_zero, ← map_pow, PowerSeries.coeff_C_mul,
        Polynomial.coeff_C_mul, PowerSeries.coeff_trunc, if_pos hi]
  have hkill1 : ∀ a, windowExpansion W L
      (_root_.PlaneCurve.X 1 ^ ((W.map xExpansion).natDegree * L) * a) = 0 := fun a => by
    rw [windowExpansion_eq_toCoord hW h0 (q := 0) fun i hi => ?_, map_zero]
    rw [map_mul, map_pow, yExpansion_X_one, PowerSeries.coeff_X_pow_mul', if_neg (by omega),
      Polynomial.coeff_zero]
  have hN : _root_.PlaneCurve.origin ^ (((W.map xExpansion).natDegree + 1) * L) ≤
      Ideal.span {_root_.PlaneCurve.X 0 ^ L} ⊔
        Ideal.span {_root_.PlaneCurve.X 1 ^ ((W.map xExpansion).natDegree * L)} := by
    rw [add_one_mul, add_comm, _root_.PlaneCurve.origin, Ideal.span_insert,
      ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_add_le_pow_sup_pow
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hN hb)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hv
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.1 ha
  simp [hmulW, hkill0, hkill1]

/-- Every vector of the window is the expansion of a polynomial in `y`. -/
theorem windowExpansion_surjective (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) :
    Function.Surjective (windowExpansion W L) := fun v => by
  let p : Polynomial xSeries := ∑ i : Fin (W.map xExpansion).natDegree,
    Polynomial.monomial (i : ℕ) (∑ j : Fin L, algebraMap ℂ xSeries (v (j, i)) * xVar ^ (j : ℕ))
  refine ⟨toSeries p, ?_⟩
  rw [windowExpansion_eq_toCoord hW h0 (q := p.map xExpansion) fun i _ => by
    rw [yExpansion_toSeries, Polynomial.coeff_coe]]
  funext q
  obtain ⟨j, i⟩ := q
  have hdeg : (p.map xExpansion).degree < (W.map xExpansion).degree := by
    refine degree_map_le.trans_lt ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    rw [Polynomial.degree_eq_natDegree (hW.map _).ne_zero]
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => ?_
    exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 k.isLt)
  rw [toCoord_apply, (Polynomial.modByMonic_eq_self_iff (hW.map _)).2 hdeg, Polynomial.coeff_map]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), map_sum, map_sum]
  simp [xExpansion_xVar, xExpansion_algebraMap, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    Fin.val_inj]

/-- **The projection of a truncation onto the window.**  For a distinguished `W` of degree `n` the
truncation at `(n + 1) L` of its germ maps onto the window of length `L`, multiplications by `x`
and `y` going to those of the window, with kernel in `x ^ L`. -/
theorem exists_windowMap (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff =
      Polynomial.X ^ (W.map xExpansion).natDegree) :
    ∃ π : Truncation (toSeries W) (((W.map xExpansion).natDegree + 1) * L) →ₗ[ℂ]
        (Fin L × Fin (W.map xExpansion).natDegree → ℂ),
      Function.Surjective π ∧
        (∀ t, π (truncationX _ _ 0 * t) = mulX L (W.map xExpansion).natDegree (π t)) ∧
        (∀ t, π (truncationX _ _ 1 * t) = mulY (W.map xExpansion) L
          (W.map xExpansion).natDegree (π t)) ∧
        ∀ t, π t = 0 → ∃ s, t = truncationX _ _ 0 ^ L * s := by
  set n := (W.map xExpansion).natDegree with hn
  let Q : Ideal convergentSeries :=
    Ideal.span {toSeries W} ⊔ _root_.PlaneCurve.origin ^ ((n + 1) * L)
  let mk : convergentSeries →ₗ[ℂ] Truncation (toSeries W) ((n + 1) * L) :=
    (Ideal.Quotient.mkₐ ℂ Q).toLinearMap
  have hmk : Function.Surjective mk := Ideal.Quotient.mkₐ_surjective ℂ Q
  obtain ⟨s, hs⟩ := mk.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hmk)
  have hπ : ∀ g, (windowExpansion W L ∘ₗ s) (mk g) = windowExpansion W L g := fun g => by
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    refine windowExpansion_eq_zero hW h0 (Ideal.Quotient.eq.1 ?_)
    exact LinearMap.congr_fun hs (mk g)
  refine ⟨windowExpansion W L ∘ₗ s, fun v => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨g, rfl⟩ := windowExpansion_surjective hW h0 v
    exact ⟨mk g, hπ g⟩
  · obtain ⟨g, rfl⟩ := hmk t
    rw [hπ, ← windowExpansion_X_zero_mul hW h0]
    exact hπ (_root_.PlaneCurve.X 0 * g)
  · obtain ⟨g, rfl⟩ := hmk t
    rw [hπ, ← windowExpansion_X_one_mul hW h0]
    exact hπ (_root_.PlaneCurve.X 1 * g)
  · obtain ⟨g, rfl⟩ := hmk t
    rw [hπ] at ht
    obtain ⟨p, q, hp, rfl⟩ := exists_toSeries_add_mul (isYRegular_toSeries W hW h0) g
    rw [map_add, windowExpansion_eq_zero hW h0 (Ideal.mem_sup_left
        (Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self _))), add_zero,
      windowExpansion_eq_toCoord hW h0 (q := p.map xExpansion) fun i _ => by
        rw [yExpansion_toSeries, Polynomial.coeff_coe]] at ht
    have hnW : n = W.natDegree := natDegree_map_xExpansion W hW
    have hdeg : (p.map xExpansion).degree < (W.map xExpansion).degree := by
      rw [Polynomial.degree_eq_natDegree (hW.map _).ne_zero, ← hn, hnW]
      exact degree_map_le.trans_lt hp
    have hlow : ∀ d : Fin 2 →₀ ℕ, d 0 < L → MvPowerSeries.coeff d (toSeries p).1 = 0 := by
      intro d hd
      rw [coeff_toSeries]
      by_cases hdn : d 1 < n
      · have h := congrFun ht (⟨d 0, hd⟩, ⟨d 1, hdn⟩)
        rw [toCoord_apply, (Polynomial.modByMonic_eq_self_iff (hW.map _)).2 hdeg,
          Polynomial.coeff_map] at h
        simpa [xExpansion] using h
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
          (hp.trans_le (Nat.cast_le.2 (hnW ▸ not_lt.1 hdn)))]
        simp
    refine ⟨mk ⟨_, SkeinStructure.PlaneGerm.isConvergent_shift L (toSeries p)⟩, ?_⟩
    show Ideal.Quotient.mk Q _ = Ideal.Quotient.mk Q (_root_.PlaneCurve.X 0) ^ L *
      Ideal.Quotient.mk Q _
    rw [← map_pow, ← map_mul, ← eq_pow_mul_shift L (toSeries p) hlow, Ideal.Quotient.eq]
    simpa using Ideal.mem_sup_left (T := _root_.PlaneCurve.origin ^ ((n + 1) * L))
      (Ideal.mul_mem_left (Ideal.span {toSeries W}) q (Ideal.mem_span_singleton_self _))

section

variable {g : convergentSeries} {f : Polynomial (PowerSeries ℂ)} {l N : ℕ}
  {π : Truncation g N →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ)}

/-- Beyond the level `l + 1` the power of the maximal ideal is in `𝔪 I`. -/
theorem maximalIdeal_pow_le_mul_of_colength (hN : l + 1 ≤ N) {I : Ideal (LocalRing g)}
    (hI : (I, I) ∈ nestedPairs g l 0) : maximalIdeal g ^ N ≤ maximalIdeal g * I := by
  refine (Ideal.pow_le_pow_right hN).trans ?_
  rw [pow_succ']
  exact Ideal.mul_mono le_rfl (_root_.PlaneCurve.maximalIdeal_pow_le_of_rank_eq hI.2.2.1)

/-- A kernel inside `𝔪 I` is inside `I`. -/
theorem ker_le_truncate (hN : l + 1 ≤ N)
    (hker : ∀ I, (I, I) ∈ nestedPairs g l 0 →
      LinearMap.ker π ≤ truncate g N (maximalIdeal g * I))
    {I : Ideal (LocalRing g)} (hI : (I, I) ∈ nestedPairs g l 0) :
    LinearMap.ker π ≤ truncate g N I :=
  (hker I hI).trans ((_root_.PlaneCurve.truncate_le_truncate_iff
    ((maximalIdeal_pow_le_mul_of_colength hN hI).trans Ideal.mul_le_right)).2 Ideal.mul_le_right)

variable (hsurj : Function.Surjective π)
  (h0 : ∀ t, π (truncationX g N 0 * t) = mulX (l + 1) f.natDegree (π t))
  (h1 : ∀ t, π (truncationX g N 1 * t) = mulY f (l + 1) f.natDegree (π t))
include hsurj h0 h1

/-- The image of an ideal of colength `l` and the dimensions that `x` and `y` leave over it. -/
theorem map_truncate_mem_idealSubspaces (hN : l + 1 ≤ N)
    (hker : ∀ I, (I, I) ∈ nestedPairs g l 0 →
      LinearMap.ker π ≤ truncate g N (maximalIdeal g * I))
    {I : Ideal (LocalRing g)} (hI : (I, I) ∈ nestedPairs g l 0) :
    (truncate g N I).map π ∈ idealSubspaces f l ∧
      finrank ℂ ((truncate g N I).map π) -
        finrank ℂ ↥(((truncate g N I).map π).map (mulX (l + 1) f.natDegree) ⊔
          ((truncate g N I).map π).map (mulY f (l + 1) f.natDegree)) = generatorCount g I := by
  have := _root_.PlaneCurve.finite_truncation g N
  have hpow := maximalIdeal_pow_le_mul_of_colength hN hI
  have hcomm : ∀ (i : Fin 2) (u : _ →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ)),
      (∀ t, π (truncationX g N i * t) = u (π t)) → ∀ T : Submodule ℂ (Truncation g N),
      (T.map (LinearMap.mulLeft ℂ (truncationX g N i))).map π = (T.map π).map u :=
    fun i u hu T => by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      exact LinearMap.ext hu
  have hm : truncate g N (maximalIdeal g * I) =
      (truncate g N I).map (LinearMap.mulLeft ℂ (truncationX g N 0)) ⊔
        (truncate g N I).map (LinearMap.mulLeft ℂ (truncationX g N 1)) := by
    rw [truncate_maximalIdeal_mul]
    exact le_antisymm (iSup_le fun i => by fin_cases i <;> simp)
      (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  have hT := finrank_map_add_finrank_ker π (ker_le_truncate hN hker hI)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← Submodule.map_le_iff_le_comap, ← hcomm 0 _ h0]
    refine Submodule.map_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact _root_.PlaneCurve.mul_mem_truncate Ideal.mul_le_right 0 hw
  · rw [← Submodule.map_le_iff_le_comap, ← hcomm 1 _ h1]
    refine Submodule.map_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact _root_.PlaneCurve.mul_mem_truncate Ideal.mul_le_right 1 hw
  · have h2 := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
    have h3 := (truncate g N I).finrank_quotient_add_finrank
    rw [Module.finrank_eq_of_rank_eq ((_root_.PlaneCurve.rank_quotient_truncate
      (hpow.trans Ideal.mul_le_right)).trans hI.2.2.1)] at h3
    omega
  · have h2 := finrank_map_add_finrank_ker π (hker I hI)
    have h3 := generatorCount_add_finrank_truncate hpow
    rw [hm, Submodule.map_sup, hcomm 0 _ h0, hcomm 1 _ h1] at h2
    rw [hm] at h3
    omega

/-- Every member of `idealSubspaces` is the image of an ideal of colength `l`. -/
theorem exists_map_truncate_eq {V : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
    (hV : V ∈ idealSubspaces f l) :
    ∃ I, (I, I) ∈ nestedPairs g l 0 ∧ (truncate g N I).map π = V := by
  have := _root_.PlaneCurve.finite_truncation g N
  have hcomap : (V.comap π).map π = V := Submodule.map_comap_eq_of_surjective hsurj V
  obtain ⟨I, hI, hIW⟩ := _root_.PlaneCurve.exists_ideal_of_mul_mem g N (V.comap π)
    fun i t ht => by
      fin_cases i
      · show π (truncationX g N 0 * t) ∈ V
        rw [h0]
        exact hV.1 ht
      · show π (truncationX g N 1 * t) ∈ V
        rw [h1]
        exact hV.2.1 ht
  have hr : Module.rank ℂ (LocalRing g ⧸ I) = l := by
    rw [← _root_.PlaneCurve.rank_quotient_truncate hI, hIW, ← finrank_eq_rank, Nat.cast_inj]
    have h2 := finrank_map_add_finrank_ker π (Submodule.comap_mono bot_le : _ ≤ V.comap π)
    have h3 := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3
    have h4 := (V.comap π).finrank_quotient_add_finrank
    rw [hcomap] at h2
    have h5 := hV.2.2
    omega
  exact ⟨I, ⟨le_rfl, Ideal.mul_le_right, hr, by simpa using hr⟩, by rw [hIW, hcomap]⟩

end

/-- **The dictionary.**  The projection onto the window carries the ideals of colength `l` with
`k` generators onto the stable subspaces of colength `l` over which `x` and `y` leave `k`
dimensions. -/
theorem exists_windowProjection (hW : W.Monic) (l : ℕ)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree) :
    ∃ π : Truncation (toSeries W) (((W.map xExpansion).natDegree + 1) * (l + 1)) →ₗ[ℂ]
        (Fin (l + 1) × Fin (W.map xExpansion).natDegree → ℂ),
      Function.Surjective π ∧
        (∀ I, (I, I) ∈ nestedPairs (toSeries W) l 0 →
          LinearMap.ker π ≤ truncate (toSeries W) _ I) ∧
        ∀ k, (fun I => (truncate (toSeries W) _ I).map π) ''
            {I | (I, I) ∈ nestedPairs (toSeries W) l 0 ∧ generatorCount (toSeries W) I = k} =
          {V ∈ idealSubspaces (W.map xExpansion) l | finrank ℂ V -
            finrank ℂ ↥(V.map (mulX (l + 1) (W.map xExpansion).natDegree) ⊔
              V.map (mulY (W.map xExpansion) (l + 1) (W.map xExpansion).natDegree)) = k} := by
  obtain ⟨π, hsurj, hπ0, hπ1, hπ⟩ := exists_windowMap (L := l + 1) hW
    (by rwa [natDegree_map_xExpansion W hW])
  have hN : l + 1 ≤ ((W.map xExpansion).natDegree + 1) * (l + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hker : ∀ I, (I, I) ∈ nestedPairs (toSeries W) l 0 →
      LinearMap.ker π ≤ truncate (toSeries W) _ (maximalIdeal (toSeries W) * I) := by
    intro I hI t ht
    obtain ⟨s, rfl⟩ := hπ t ht
    obtain ⟨g, rfl⟩ := _root_.PlaneCurve.toTruncation_surjective (toSeries W) _ s
    let x : LocalRing (toSeries W) := Ideal.Quotient.mk _ (_root_.PlaneCurve.X 0)
    rw [show truncationX (toSeries W) _ 0 = toTruncation (toSeries W) _ x from rfl, ← map_pow,
      ← map_mul, _root_.PlaneCurve.toTruncation_mem_truncate_iff
        (maximalIdeal_pow_le_mul_of_colength hN hI)]
    refine Ideal.mul_mem_right _ _ ?_
    have hxm : x ∈ maximalIdeal (toSeries W) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    rw [pow_succ']
    exact Ideal.mul_mem_mul hxm
      (_root_.PlaneCurve.maximalIdeal_pow_le_of_rank_eq hI.2.2.1 (Ideal.pow_mem_pow hxm l))
  refine ⟨π, hsurj, fun I hI => ker_le_truncate hN hker hI, fun k => ?_⟩
  refine Set.Subset.antisymm ?_ fun V ⟨hV, hk⟩ => ?_
  · rintro _ ⟨I, ⟨hI, rfl⟩, rfl⟩
    exact map_truncate_mem_idealSubspaces hsurj hπ0 hπ1 hN hker hI
  · obtain ⟨I, hI, rfl⟩ := exists_map_truncate_eq hsurj hπ0 hπ1 hV
    exact ⟨I, ⟨hI, (map_truncate_mem_idealSubspaces hsurj hπ0 hπ1 hN hker hI).2.symm.trans hk⟩,
      rfl⟩

end SkeinStructure.PlaneCurve

end
