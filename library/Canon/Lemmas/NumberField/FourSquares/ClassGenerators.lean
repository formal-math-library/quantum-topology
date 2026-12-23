import Canon.Lemmas.NumberField.FourSquares.SUnits
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finite sets of places that generate the class group

A finite set of finite places generates the class group when every other place carries an element
that has order one there and order zero at all other places outside the set.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

variable {K : Type*} [Field K] [NumberField K]

/-- The places of `S` generate the class group: each place outside `S` has an element of order one
there and of order zero at the other places outside `S`. -/
def Generates (S : Finset (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ v ∉ S, ∃ π : Kˣ, v.valuation K (π : K) = exp (-1 : ℤ) ∧
    ∀ w ∉ S, w ≠ v → w.valuation K (π : K) = 1

/-- A larger set of places still generates the class group. -/
theorem Generates.mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (h : Generates S) (hST : S ⊆ T) :
    Generates T := fun v hv => by
  obtain ⟨π, h1, h2⟩ := h v fun h => hv (hST h)
  exact ⟨π, h1, fun w hw => h2 w fun h => hw (hST h)⟩

/-- Some finite set of places generates the class group. -/
theorem exists_generates : ∃ S : Finset (HeightOneSpectrum (𝓞 K)), Generates S := by
  classical
  choose J hJ using fun c : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective c
  have hfin : ∀ c : ClassGroup (𝓞 K),
      {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ (J c : Ideal (𝓞 K))}.Finite :=
    fun c => Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.1 (J c).2)
  refine ⟨Finset.univ.biUnion fun c => (hfin c).toFinset, fun v hv => ?_⟩
  have hv' : ∀ c, ¬ v.asIdeal ∣ (J c : Ideal (𝓞 K)) := fun c h =>
    hv (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hfin c).mem_toFinset.2 h⟩)
  have hmem : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  set c := (ClassGroup.mk0 ⟨v.asIdeal, hmem⟩)⁻¹ with hc
  have hp : (((⟨v.asIdeal, hmem⟩ * J c : nonZeroDivisors (Ideal (𝓞 K))) :
      Ideal (𝓞 K))).IsPrincipal := by
    refine (ClassGroup.mk0_eq_one_iff (I := _) (SetLike.coe_mem _)).1 ?_
    rw [Subtype.coe_eta, map_mul, hJ, hc, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hp.principal
  have ha' : Ideal.span {a} = v.asIdeal * (J c : Ideal (𝓞 K)) := ha.symm
  have hJ0 : (J c : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 (J c).2
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0] at ha'
    simp at ha'
    exact (mul_ne_zero v.ne_bot hJ0) (by simp [← ha'])
  have hval : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (algebraMap _ K a) =
      exp (-(((Associates.mk w.asIdeal).count (Associates.mk v.asIdeal).factors +
        (Associates.mk w.asIdeal).count (Associates.mk (J c : Ideal (𝓞 K))).factors : ℕ) : ℤ)) := by
    intro w
    rw [w.valuation_of_algebraMap, w.intValuation_if_neg ha0, ha', ← Associates.mk_mul_mk,
      Associates.count_mul (Associates.mk_ne_zero.2 v.ne_bot) (Associates.mk_ne_zero.2 hJ0)
      w.associates_irreducible]
  have hzero : ∀ w : HeightOneSpectrum (𝓞 K), ¬ w.asIdeal ∣ (J c : Ideal (𝓞 K)) →
      (Associates.mk w.asIdeal).count (Associates.mk (J c : Ideal (𝓞 K))).factors = 0 := by
    intro w hw
    by_contra h
    exact hw (Associates.mk_le_mk_iff_dvd.1 (Associates.le_of_count_ne_zero
      (Associates.mk_ne_zero.2 hJ0) w.associates_irreducible h))
  refine ⟨Units.mk0 (algebraMap _ K a)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).2 ha0), ?_, fun w hw hwv => ?_⟩
  · rw [Units.val_mk0, hval, hzero v (hv' c), Associates.count_self v.associates_irreducible]
    rfl
  · rw [Units.val_mk0, hval, hzero w fun h => hw (Finset.mem_biUnion.2
      ⟨c, Finset.mem_univ _, (hfin c).mem_toFinset.2 h⟩),
      Associates.count_eq_zero_of_ne w.associates_irreducible v.associates_irreducible
      fun h => hwv (HeightOneSpectrum.ext (Associates.mk_injective h))]
    simp

/-- Orders outside a generating set can be prescribed. -/
theorem exists_of_valuations {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : Generates S)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hn : ∀ v ∉ T, v ∉ S → n v = 0) :
    ∃ l : Kˣ, ∀ v ∉ S, v.valuation K (l : K) = exp (n v) := by
  classical
  choose π hπv hπw using fun v : {v // v ∉ S} => hS v.1 v.2
  refine ⟨∏ v ∈ T, if h : v ∈ S then 1 else π ⟨v, h⟩ ^ (- n v), fun v hv => ?_⟩
  rw [Units.coe_prod, map_prod]
  have hz : ∀ w ∈ T, w ≠ v →
      v.valuation K ((if h : w ∈ S then (1 : Kˣ) else π ⟨w, h⟩ ^ (- n w) : Kˣ) : K) = 1 := by
    intro w _ hwv
    by_cases h : w ∈ S
    · simp [h]
    · rw [dif_neg h, Units.val_zpow_eq_zpow_val, map_zpow₀, hπw ⟨w, h⟩ v hv (Ne.symm hwv),
        one_zpow]
  by_cases hvT : v ∈ T
  · rw [Finset.prod_eq_single v hz (fun h => absurd hvT h), dif_neg hv,
      Units.val_zpow_eq_zpow_val, map_zpow₀, hπv ⟨v, hv⟩, ← exp_zsmul, smul_eq_mul,
      neg_mul_neg, mul_one]
  · rw [hn v hvT hv, exp_zero]
    exact Finset.prod_eq_one fun w hw => hz w hw fun h => hvT (h ▸ hw)

end NumberField.LocalSquares
