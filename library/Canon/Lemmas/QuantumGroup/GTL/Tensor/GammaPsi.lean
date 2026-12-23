/-
The loop Cartan elements of a Drinfeld tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.CartanRelations
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Tensor.GammaTensor

/-!
# The loop Cartan elements of a tensor product

The monodromy of `ξ_i(u)` of a tensor product with shift `s` is `S₁(u - s) S₂(u)`, so the
coefficients of its expansions at the two ends are the convolutions of those of the factors,
twisted by `exp (± 2πis)`.

## Main results

* `QuantumGroup.GTL.eq_sum_mul_of_hasSum`: the coefficients of a product of two power series.
* `QuantumGroup.GTL.RepPair.loopPsi_tensorHom`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

open Yangian

/-- **The coefficients of a product of two convergent power series.** -/
theorem eq_sum_mul_of_hasSum {E : Type*} [NormedCommRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {a b c : ℕ → E} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ A B, HasSum (fun n => w ^ n • a n) A ∧
      HasSum (fun n => w ^ n • b n) B ∧ HasSum (fun n => w ^ n • c n) (A * B)) (m : ℕ) :
    c m = ∑ p ∈ range (m + 1), a p * b (m - p) := by
  refine sub_eq_zero.1 (coeff_eq_zero_of_hasSum
    (c := fun m => c m - ∑ p ∈ range (m + 1), a p * b (m - p)) ?_ m)
  have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ A B, HasSum (fun n => (2 * w) ^ n • a n) A ∧
      HasSum (fun n => (2 * w) ^ n • b n) B :=
    (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul (2 : ℂ)).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw => mul_ne_zero two_ne_zero hw⟩
      |>.eventually h).mono fun w ⟨A, B, hA, hB, _⟩ => ⟨A, B, hA, hB⟩
  filter_upwards [h, h2] with w ⟨A, B, hA, hB, hC⟩ ⟨A', B', hA', hB'⟩
  have habs : ∀ {f : ℕ → E} {F : E}, HasSum (fun n => (2 * w) ^ n • f n) F →
      Summable fun n => ‖w ^ n • f n‖ := by
    intro f F hF
    obtain ⟨M, hM⟩ := hF.summable.tendsto_atTop_zero.norm.bddAbove_range
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_left M)
    have hn : ‖(2 * w) ^ n • f n‖ ≤ M := hM ⟨n, rfl⟩
    rw [mul_pow, mul_smul, norm_smul, norm_pow, Complex.norm_two] at hn
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hn
  have hprod := hasSum_sum_range_mul_of_summable_norm (habs hA') (habs hB')
  rw [hA.tsum_eq, hB.tsum_eq] at hprod
  have := hC.sub hprod
  rw [sub_self] at this
  refine this.congr_fun fun n => ?_
  rw [smul_sub, smul_sum]
  refine congrArg _ (sum_congr rfl fun p hp => ?_)
  rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hp))]

/-- `exp (2πiu) ^ n = exp (2πinu)`. -/
theorem cycExp_natCast_mul (n : ℕ) (u : ℂ) : cycExp (n * u) = cycExp u ^ n := by
  rw [cycExp, cycExp, ← Complex.exp_nat_mul]
  ring_nf

/-- Far up and far down no point is congruent to an element of a finite set. -/
theorem exists_forall_mem_perSet (S : Finset ℂ) :
    ∃ T : ℝ, ∀ u : ℂ, T < |u.im| → u ∈ perSet S := by
  refine ⟨∑ p ∈ S, ‖p‖, fun u hu p hp n e => hu.not_ge ?_⟩
  have e' := congrArg Complex.im e
  simp only [Complex.add_im, Complex.intCast_im, add_zero] at e'
  exact e' ▸ (Complex.abs_im_le_norm p).trans
    (single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp)

/-- Both parts of a non-congruent union are non-congruent, the first translated back. -/
theorem isNonCongruent_of_union {P Q : Finset ℂ} {s : ℂ}
    (h : Complex.IsNonCongruent ((P.image (· + s) ∪ Q : Finset ℂ) : Set ℂ)) :
    Complex.IsNonCongruent (P : Set ℂ) ∧ Complex.IsNonCongruent (Q : Set ℂ) :=
  ⟨fun a ha b hb n e => h (a + s) (mem_union_left _ (mem_image_of_mem _ ha)) (b + s)
      (mem_union_left _ (mem_image_of_mem _ hb)) n (by rw [← e]; ring),
    fun a ha b hb n e => h a (mem_union_right _ ha) b (mem_union_right _ hb) n e⟩

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [FiniteDimensional ℂ R] (π : RepPair C ħ R) {P : Bool → I → Finset ℂ} {K : ℕ} {s : ℂ}
  (hħ : ħ ≠ 0) (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
  (hs : IsGenericShift (P true) (P false) s)

include hħ h hs

/-- **The monodromy of the tensor product.** -/
theorem RepPair.tensorIncl_sCartan (i : I) {u : ℂ}
    (hu : u ∈ perSet ((P true i).image (· + s) ∪ P false i)) :
    π.tensorIncl hħ h hs (sCartan (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K i u) =
      π.incl true (sCartan (π.rep true) (P true) K i (u - s)) *
        π.incl false (sCartan (π.rep false) (P false) K i u) := by
  obtain ⟨hu₁, hu₂⟩ := mem_perSet_of_union hu
  rw [sCartan, ← ((isPoleBound_tensorHom hħ (h true) (h false) π.commute hs).isRegular_xiCartan
      i).monodromy_map (π.tensorIncl hħ h hs) hu,
    monodromy_congr hu fun z hz => π.tensorIncl_xiCartan hħ h hs i hz,
    ((π.isRegular_xiPair (h true) i).comp_sub_const s).monodromy_mul
      (π.isRegular_xiPair (h false) i) (fun p hp => hu p (mem_union_left _ hp)) hu₂]
  congr 1
  · rw [sCartan, ← ((h true).isRegular_xiCartan i).monodromy_map (π.incl true) hu₁]
    simp only [monodromy, window_comp_sub_const]
    rfl
  · exact ((h false).isRegular_xiCartan i).monodromy_map (π.incl false) hu₂

/-- **The loop Cartan elements of the tensor product.** -/
theorem RepPair.loopPsi_tensorHom {i : I}
    (hP : Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ))
    (b : Bool) (m : ℕ) :
    π.tensorIncl hħ h hs (loopPsi (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K b i m) =
      ∑ p ∈ range (m + 1), cycExp (sgn b * p * s) •
        (π.incl true (loopPsi (π.rep true) (P true) K b i p) *
          π.incl false (loopPsi (π.rep false) (P false) K b i (m - p))) := by
  obtain ⟨hP₁, hP₂⟩ := isNonCongruent_of_union hP
  obtain ⟨T₁, h₁⟩ := (h true).hasSum_loopPsi hP₁
  obtain ⟨T₂, h₂⟩ := (h false).hasSum_loopPsi hP₂
  obtain ⟨T₃, h₃⟩ :=
    (isPoleBound_tensorHom hħ (h true) (h false) π.commute hs).hasSum_loopPsi (i := i) hP
  obtain ⟨T₄, h₄⟩ := exists_forall_mem_perSet ((P true i).image (· + s) ∪ P false i)
  set L : ∀ b, GTL.cartan (π.rep b) →L[ℂ] π.cartan :=
    fun b => LinearMap.toContinuousLinearMap (π.incl b).toLinearMap
  set LT : GTL.cartan (tensorHom hħ (h true) (h false) π.commute hs) →L[ℂ] π.cartan :=
    LinearMap.toContinuousLinearMap (π.tensorIncl hħ h hs).toLinearMap
  simp only [← smul_mul_assoc, ← map_smul]
  refine eq_sum_mul_of_hasSum
    (a := fun n : ℕ => π.incl true (cycExp (sgn b * n * s) • loopPsi (π.rep true) (P true) K b i n))
    (b := fun n => π.incl false (loopPsi (π.rep false) (P false) K b i n))
    (c := fun n => π.tensorIncl hħ h hs (loopPsi (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K b i n)) ?_ m
  filter_upwards [eventually_exists_cycExp_eq (max (max T₁ T₂) (max T₃ T₄) + |s.im|)]
    with w ⟨u, huw, hu⟩
  have := abs_nonneg s.im
  have := neg_abs_le s.im
  have := le_abs_self s.im
  have := le_max_left T₁ T₂
  have := le_max_right T₁ T₂
  have := le_max_left T₃ T₄
  have := le_max_right T₃ T₄
  have := le_max_left (max T₁ T₂) (max T₃ T₄)
  have := le_max_right (max T₁ T₂) (max T₃ T₄)
  cases b with
  | true =>
    have h₁' := ((h₁ (-u - s)).1 (by simp only [Complex.sub_im, Complex.neg_im]; linarith)).mapL
      (L true)
    have h₂' := ((h₂ (-u)).1 (by simp only [Complex.neg_im]; linarith)).mapL (L false)
    have h₃' := ((h₃ (-u)).1 (by simp only [Complex.neg_im]; linarith)).mapL LT
    simp only [L, LT, LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply,
      map_smul] at h₁' h₂' h₃'
    rw [π.tensorIncl_sCartan hħ h hs i (h₄ _ (lt_abs.2 (.inr (by
      simp only [Complex.neg_im]; linarith))))] at h₃'
    simp only [cycExp_neg, inv_inv, huw] at h₂' h₃'
    refine ⟨_, _, h₁'.congr_fun fun n => ?_, h₂', h₃'⟩
    rw [map_smul, smul_smul, show -u - s = -(u + s) by ring, cycExp_neg, inv_inv, cycExp_add, huw,
      mul_pow, sgn, if_pos rfl, one_mul, cycExp_natCast_mul]
  | false =>
    have h₁' := ((h₁ (u - s)).2 (by simp only [Complex.sub_im]; linarith)).mapL (L true)
    have h₂' := ((h₂ u).2 (by linarith)).mapL (L false)
    have h₃' := ((h₃ u).2 (by linarith)).mapL LT
    simp only [L, LT, LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply,
      map_smul] at h₁' h₂' h₃'
    rw [π.tensorIncl_sCartan hħ h hs i (h₄ _ (lt_abs.2 (.inl (by linarith))))] at h₃'
    simp only [huw] at h₂' h₃'
    refine ⟨_, _, h₁'.congr_fun fun n => ?_, h₂', h₃'⟩
    rw [map_smul, smul_smul, sub_eq_add_neg u s, cycExp_add, huw, mul_pow, sgn,
      if_neg Bool.false_ne_true, neg_one_mul, neg_mul, ← mul_neg, cycExp_natCast_mul]

end QuantumGroup.GTL
