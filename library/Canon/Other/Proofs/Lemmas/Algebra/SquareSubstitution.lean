import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Irreducibility after substituting a square for the parameter

An irreducible monic polynomial in `Y` over `K[X]` whose value at `X = 0` is squarefree stays
irreducible when `X ^ 2` is substituted for `X`: a factor and its mirror image in `X` would
otherwise have the product as given, which is a square at `X = 0`.

## Main results

* `Canon.irreducible_map_expand_two`
-/

noncomputable section

open Polynomial

namespace Canon

variable {K : Type*} [Field K]

/-- The substitution of `-X` for `X`. -/
private def mirror (K : Type*) [Field K] : K[X] →+* K[X] := (compRingHom (-X))

private theorem mirror_mirror (q : K[X]) : mirror K (mirror K q) = q := by
  simp [mirror, comp_assoc]

private theorem mirror_expand (q : K[X]) : mirror K (expand K 2 q) = expand K 2 q := by
  simp [mirror, expand_eq_comp_X_pow, comp_assoc]

private theorem coeff_mirror (q : K[X]) (i : ℕ) :
    (mirror K q).coeff i = (-1) ^ i * q.coeff i := by
  simp only [mirror, coe_compRingHom, show (-X : K[X]) = C (-1) * X by simp]
  rw [comp_C_mul_X_coeff, mul_comm]

/-- A polynomial fixed by the mirror image is one in `X ^ 2`. -/
private theorem mem_range_expand_of_mirror [NeZero (2 : K)] {q : K[X]} (h : mirror K q = q) :
    q ∈ (expand K 2).toRingHom.range := by
  refine ⟨contract 2 q, ?_⟩
  ext i
  show (expand K 2 (contract 2 q)).coeff i = _
  rw [coeff_expand two_pos]
  split_ifs with hi
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hi]
  · have h' := congrArg (coeff · i) h
    simp only [coeff_mirror, (Nat.not_even_iff_odd.1 (mt Even.two_dvd hi)).neg_one_pow] at h'
    exact ((mul_eq_zero.1 (by linear_combination -h' : (2 : K) * q.coeff i = 0)).resolve_left
      two_ne_zero).symm

/-- A monic polynomial fixed coefficientwise by the mirror image comes from one in `X ^ 2`. -/
private theorem exists_map_expand [NeZero (2 : K)] {f : K[X][X]} (hm : f.Monic)
    (h : f.map (mirror K) = f) : ∃ g : K[X][X], g.Monic ∧ g.map (expand K 2).toRingHom = f := by
  have hmem : f ∈ lifts (expand K 2).toRingHom := (lifts_iff_coeff_lifts f).2 fun j =>
    mem_range_expand_of_mirror (by simpa using congrArg (coeff · j) h)
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hmem
  exact ⟨g, monic_of_injective (expand_injective two_pos) (by rwa [hg]), hg⟩

/-- A monic irreducible polynomial in `Y` with squarefree value at `X = 0` stays irreducible with
`X ^ 2` for `X`. -/
theorem irreducible_map_expand_two [NeZero (2 : K)] {Φ : K[X][X]} (hm : Φ.Monic)
    (hirr : Irreducible Φ) (hsq : Squarefree (Φ.map (evalRingHom 0))) :
    Irreducible (Φ.map (expand K 2).toRingHom) := by
  set ex := (expand K 2).toRingHom
  have hex : Function.Injective ex := expand_injective two_pos
  have hF : (Φ.map ex).Monic := hm.map ex
  have hFu : ¬ IsUnit (Φ.map ex) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_map_eq_of_injective hex] at this
    exact hirr.not_isUnit (hm.natDegree_eq_zero.1 this ▸ isUnit_one)
  obtain ⟨g₀, hg₀, k, hk⟩ := WfDvdMonoid.exists_irreducible_factor hFu hF.ne_zero
  have hlead : IsUnit g₀.leadingCoeff :=
    IsUnit.of_mul_eq_one k.leadingCoeff (by rw [← leadingCoeff_mul, ← hk, hF.leadingCoeff])
  obtain ⟨u, hu⟩ := hlead
  set f := C (↑u⁻¹ : K[X]) * g₀ with hf
  have hfm : f.Monic := by rw [hf, Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.inv_mul]
  have hassoc : Associated g₀ f := (associated_unit_mul_left g₀ _ (isUnit_C.2 u⁻¹.isUnit)).symm
  have hfi : Irreducible f := hassoc.irreducible hg₀
  have hfF : f ∣ Φ.map ex := hassoc.dvd_iff_dvd_left.1 ⟨k, hk⟩
  have hΦfix : (Φ.map ex).map (mirror K) = Φ.map ex :=
    Polynomial.ext fun j => by simp [ex, mirror_expand]
  by_cases hfix : f.map (mirror K) = f
  · -- a factor in `X ^ 2` is everything
    obtain ⟨g, hgm, hg⟩ := exists_map_expand hfm hfix
    have hgΦ : g ∣ Φ := (map_dvd_map ex hex hgm).1 (hg.symm ▸ hfF)
    have : g = Φ := eq_of_monic_of_associated hgm hm
      ((hirr.dvd_iff.1 hgΦ).resolve_left fun h => hfi.not_isUnit (hg ▸ h.map (mapRingHom ex))).symm
    rw [← this, hg]
    exact hfi
  · exfalso
    set f' := f.map (mirror K)
    have hf'm : f'.Monic := hfm.map _
    have hf'F : f' ∣ Φ.map ex := hΦfix ▸ Polynomial.map_dvd _ hfF
    have hback : f'.map (mirror K) = f := Polynomial.ext fun j => by simp [f', mirror_mirror]
    have hrel : IsRelPrime f f' := hfi.isRelPrime_iff_not_dvd.2 fun hdvd => hfix <| by
      have h' := Polynomial.map_dvd (mirror K) hdvd
      rw [hback] at h'
      exact eq_of_monic_of_associated hf'm hfm (associated_of_dvd_dvd h' hdvd)
    obtain ⟨g, hgm, hg⟩ := exists_map_expand (hfm.mul hf'm)
      (by rw [Polynomial.map_mul, hback, mul_comm])
    have hgΦ : g ∣ Φ := (map_dvd_map ex hex hgm).1 (hg.symm ▸ hrel.mul_dvd hfF hf'F)
    have hgu : ¬ IsUnit g := fun h =>
      hfi.not_isUnit (isUnit_of_mul_isUnit_left (hg ▸ h.map (mapRingHom ex) : IsUnit (f * f')))
    have : g = Φ := eq_of_monic_of_associated hgm hm ((hirr.dvd_iff.1 hgΦ).resolve_left hgu).symm
    -- at `X = 0` it is the square of the factor
    have h0 : (evalRingHom (0 : K)).comp ex = evalRingHom 0 := by
      refine RingHom.ext fun q => ?_
      simp [ex, expand_eq_comp_X_pow, eval_comp]
    have h0' : (evalRingHom (0 : K)).comp (mirror K) = evalRingHom 0 := by
      refine RingHom.ext fun q => ?_
      simp [mirror, eval_comp]
    have hsquare : Φ.map (evalRingHom 0) = f.map (evalRingHom 0) * f.map (evalRingHom 0) := by
      rw [← this, ← h0, ← Polynomial.map_map, hg, Polynomial.map_mul, h0, Polynomial.map_map, h0']
    have hu0 : IsUnit (f.map (evalRingHom 0)) := hsq _ ⟨1, by rw [mul_one, ← hsquare]⟩
    exact hfi.not_isUnit <| hfm.natDegree_eq_zero.1
      (by rw [← hfm.natDegree_map (evalRingHom 0)]; exact natDegree_eq_zero_of_isUnit hu0) ▸
        isUnit_one

end Canon

end
