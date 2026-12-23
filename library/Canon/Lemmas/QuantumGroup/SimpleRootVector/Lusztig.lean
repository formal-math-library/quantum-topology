/-
The root vector of a simple root is the generator: the generic quantum group over `ℚ(q)`.
-/
import Canon.Lemmas.Crystal.GlobalImage
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Words
import Canon.Lemmas.QuantumGroup.UhIntegral.Generic

/-!
# The root vector of a simple root, over `ℚ(q)`

Let `C` be a Cartan datum of finite type and `U` its quantum group over `ℚ(q)` at the parameter
`v = q⁻¹`, with the braid automorphisms `T_i` (Lusztig's `T''_{i,1}`).  If `b ++ [l]` is a
reduced word and `b` sends the simple root `α_l` to the simple root `α_m`, then
`T_b (E_l) = E_m` (`Uq.braidWord_E_eq_E_ratFunc`): the root vector of a position of a reduced
word whose root is simple is the generator of that simple root.

It is known (`Uq.exists_braidWord_E_eq_smul`) that `T_b (E_l) = c • E_m` with `c ≠ 0`.  The
scalar is found in Lusztig's algebra `f`: the word extends to a longest word `w`
(`CartanDatum.IsReducedWord.exists_isLongestWord_append`), `c • θ_m` is a PBW monomial of `w`,
its norm is that of `θ_m` since `d l = d m`, so `c ^ 2 = 1`; and the member `θ_m` of the lower
global basis is congruent to a PBW monomial of `w` modulo `q`
(`LusztigAlgebraB.exists_pbwMonomial_sub_mem_of_mem_globalBasis`), which excludes `c = -1`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open Crystal (regularAtZero evalZero)

variable {I : Type*} {C : CartanDatum I}

/-- Every generator `θ_j` of `f` is a member of the lower global basis. -/
theorem theta_mem_globalBasis (j : I) : theta C j ∈ globalBasis C := by
  have h : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
      (theta C j) 1 ∈ globalBasis C :=
    (mem_globalBasis_iff C).mpr
      ⟨Algebra.subset_adjoin ⟨j, 1, rfl⟩, dividedPower_theta_mem_monomialSpan C j 1,
        bar_dividedPower_theta C j 1, mk_dividedPower_theta_mem_monomialResidues C j 1⟩
  rwa [dividedPower_one] at h

variable [Fintype I] [DecidableEq I]

/-- **The sign of a PBW monomial of the weight of a simple root.**  For a longest word `w`, if
`c • θ_j` is a PBW monomial of `w` and `c ^ 2 = 1`, then `c = 1`: the member `θ_j` of the lower
global basis is congruent modulo `q` to a PBW monomial of `w`, and this monomial cannot be
`-θ_j`. -/
theorem eq_one_of_smul_theta_mem_pbwMonomials (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {j : I} {c : RatFunc ℚ} (hp : c • theta C j ∈ pbwMonomials C w)
    (hc : c ^ 2 = 1) : c = 1 := by
  classical
  have hc' : (c - 1) * (c + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hc' with h | h
  · exact sub_eq_zero.mp h
  exfalso
  have hc1 : c = -1 := eq_neg_of_add_eq_zero_left h
  subst hc1
  obtain ⟨p', hp', hsub⟩ :=
    exists_pbwMonomial_sub_mem_of_mem_globalBasis hC hw (theta_mem_globalBasis (C := C) j)
  obtain ⟨p, hpdef⟩ : ∃ p, p = (-1 : RatFunc ℚ) • theta C j := ⟨_, rfl⟩
  rw [← hpdef] at hp
  have hN : form C p p = form C (theta C j) (theta C j) := by
    rw [hpdef, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hN0 : form C p p ≠ 0 := form_self_ne_zero_of_mem_pbwMonomials hC hw.1 hp
  have key : ∀ y ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' pbwMonomials C w),
      ∃ a ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)},
        form C y p = RatFunc.X * a * form C p p := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p'', hp'', rfl⟩ := hy
      by_cases h : p'' = p
      · refine ⟨1, one_mem _, ?_⟩
        rw [h, LinearMap.map_smul₂, smul_eq_mul, mul_one]
      · refine ⟨0, zero_mem _, ?_⟩
        rw [LinearMap.map_smul₂, form_eq_zero_of_mem_pbwMonomials hC hw.1 hp'' hp h,
          smul_zero, mul_zero, zero_mul]
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, LinearMap.zero_apply, mul_zero, zero_mul]⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, h1⟩ := hy
      obtain ⟨b, hb, h2⟩ := hz
      exact ⟨a + b, add_mem ha hb, by rw [map_add, LinearMap.add_apply, h1, h2]; ring⟩
    | smul t y _ hy =>
      obtain ⟨a, ha, h1⟩ := hy
      refine ⟨t * a, mul_mem t.2 ha, ?_⟩
      have ht : t • y = (t : RatFunc ℚ) • y := rfl
      rw [ht, LinearMap.map_smul₂, h1, smul_eq_mul]
      ring
  obtain ⟨a, ha, h1⟩ := key _ hsub
  have ha' := mem_regularAtZero_of_mem_adjoin_X ha
  have h2 : form C (theta C j) p = -form C p p := by
    rw [hN, hpdef, LinearMap.map_smul, smul_eq_mul]
    ring
  rw [map_sub, LinearMap.sub_apply, h2] at h1
  by_cases h : p' = p
  · rw [h] at h1
    have h3 : ((-2 : ℤ) : RatFunc ℚ) = RatFunc.X * a := by
      apply mul_right_cancel₀ hN0
      push_cast
      linear_combination h1
    have h4 := congrArg evalZero h3
    rw [evalZero_intCast, Crystal.evalZero_X_mul ha'] at h4
    norm_num at h4
  · rw [form_eq_zero_of_mem_pbwMonomials hC hw.1 hp' hp h] at h1
    have h3 : ((-1 : ℤ) : RatFunc ℚ) = RatFunc.X * a := by
      apply mul_right_cancel₀ hN0
      push_cast
      linear_combination h1
    have h4 := congrArg evalZero h3
    rw [evalZero_intCast, Crystal.evalZero_X_mul ha'] at h4
    norm_num at h4

end LusztigAlgebraB

namespace Uq

open Finsupp LusztigAlgebraB

open LusztigFree (vParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The root vector of a simple root, over `ℚ(q)`.**  In the quantum group over `ℚ(q)` at the
parameter `v = q⁻¹` of a Cartan datum of finite type: if `b ++ [l]` is a reduced word and `b`
sends the simple root `α_l` to the simple root `α_m`, then `T_b (E_l) = E_m`. -/
theorem braidWord_E_eq_E_ratFunc (hC : C.IsFiniteType) {b : List I} {l m : I}
    (h : C.IsReducedWord (b ++ [l])) (hm : C.wordProd b (single l 1) = single m 1) :
    braidWord (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one b
        (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) l) =
      E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) m := by
  obtain ⟨c, -, hc⟩ := exists_braidWord_E_eq_smul (k := RatFunc ℚ) (q := vParameter) hC
    inv_mk0_X_pow_ne_one h hm
  obtain ⟨u, hw⟩ := CartanDatum.IsReducedWord.exists_isLongestWord_append C hC h
  have hlen : b.length < ((b ++ [l]) ++ u).length := by
    rw [List.length_append, List.length_append, List.length_singleton]
    omega
  have htake : ((b ++ [l]) ++ u).take b.length = b := by
    rw [List.append_assoc, List.take_left']
    rfl
  have hget : ((b ++ [l]) ++ u).get ⟨b.length, hlen⟩ = l := by
    simp
  have hroot : rootVectorE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
      (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1)))
      ((b ++ [l]) ++ u) ⟨b.length, hlen⟩ =
      c • E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) m := by
    rw [rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
    simp only [htake, hget]
    exact hc
  have hstar : toUq hC (star C (c • theta C m)) =
      pbwDividedE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1)))
        ((b ++ [l]) ++ u) (Pi.single ⟨b.length, hlen⟩ 1) := by
    rw [pbwDividedE_single, hroot, map_smul, star_theta, map_smul, toUq_theta]
  have hmem : c • theta C m ∈ pbwMonomials C ((b ++ [l]) ++ u) :=
    (mem_pbwMonomials_iff_toUq_star hC _ _).mpr ⟨_, hstar⟩
  have hform := form_eq_of_toUq_star_eq hC hw.1 hstar hstar
  rw [if_pos rfl, Finset.prod_eq_single ⟨b.length, hlen⟩ (fun s _ hs => by
      rw [Pi.single_eq_of_ne hs, Finset.range_zero, Finset.prod_empty])
      (fun hs => absurd (Finset.mem_univ _) hs), Pi.single_eq_same, Finset.prod_range_one, hget,
    C.d_eq_of_wordProd_single_eq_single hm, LinearMap.map_smul₂, LinearMap.map_smul,
    form_theta_theta_self, smul_eq_mul, smul_eq_mul] at hform
  have hX : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d m) ^ (2 * (0 + 1)))⁻¹ ≠ 0 := by
    intro h0
    have h1 := form_self_ne_zero_of_mem_pbwMonomials hC hw.1 hmem
    rw [LinearMap.map_smul₂, LinearMap.map_smul, form_theta_theta_self, smul_eq_mul,
      smul_eq_mul] at h1
    apply h1
    have h2 : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d m) ^ 2)⁻¹ = 0 := by
      simpa using h0
    rw [h2, mul_zero, mul_zero]
  have hc2 : c ^ 2 = 1 := by
    apply mul_right_cancel₀ hX
    linear_combination hform
  rw [hc, eq_one_of_smul_theta_mem_pbwMonomials hC hw hmem hc2, one_smul]

end Uq

end QuantumGroup
