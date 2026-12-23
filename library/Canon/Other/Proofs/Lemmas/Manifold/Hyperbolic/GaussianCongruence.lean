import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Mathlib.Algebra.Order.Round

/-!
# A hyperbolic manifold of finite volume

The quotient of hyperbolic three-space by the congruence subgroup of `SL(2, ℤ[i])` at the prime
`2 - i` has finite volume: the orbits of `SL(2, ℤ[i])` meet a cusp box of finite volume, and the
subgroup has finite index.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.Gaussian

/-- Every orbit of `SL(2, ℤ[i])` meets the box over the central square at height at least `1/2`. -/
theorem exists_smul_mem_cuspBox (p : UpperHalfSpace3) :
    ∃ g : SL(2, GaussianInt), toSL g • p ∈ cuspBox (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) (1 / 2) := by
  set A := {g : SL(2, GaussianInt) | p.heightFactor (toSL g) ≤ p.heightFactor (toSL 1)}
  set B := p.heightFactor (toSL 1)
  set r : SL(2, GaussianInt) → GaussianInt × GaussianInt := fun g => (g 1 0, g 1 1)
  have hfin : (r '' A).Finite := by
    refine ((finite_norm_le (B / p.height ^ 2)).prod
      (finite_norm_le (2 * B + 2 * (B / p.height ^ 2) * Complex.normSq p.base))).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact exists_bound_normSq_of_heightFactor p.height_pos le_rfl hg
  set F : GaussianInt × GaussianInt → ℝ := fun x =>
    Complex.normSq (x.1.toComplex * p.base + x.2.toComplex) +
      Complex.normSq x.1.toComplex * p.height ^ 2
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmin⟩ := Set.exists_min_image (r '' A) F hfin
    ⟨r 1, 1, (le_refl B : (1 : SL(2, GaussianInt)) ∈ A), rfl⟩
  have hF : ∀ g, F (r g) = p.heightFactor (toSL g) := fun g => by
    simp only [F, r, heightFactor, toSL_apply]
  clear_value F
  have hmin' : ∀ g, p.heightFactor (toSL g₀) ≤ p.heightFactor (toSL g) := fun g => by
    by_cases hg : g ∈ A
    · rw [← hF, ← hF]
      exact hmin _ ⟨g, hg, rfl⟩
    · exact hg₀.trans (not_le.1 hg).le
  set q₀ := toSL g₀ • p
  set w : GaussianInt := ⟨round q₀.base.re, round q₀.base.im⟩ with hw
  set T : SL(2, GaussianInt) := ⟨!![1, -w; 0, 1], by simp [Matrix.det_fin_two]⟩ with hT
  have hTT : toSL T = translationMatrix (-w.toComplex) := by
    ext i j
    rw [toSL_apply]
    fin_cases i <;> fin_cases j <;> simp [hT, translationMatrix]
  set q := toSL (T * g₀) • p with hq
  have hq' : q = translationMatrix (-w.toComplex) • q₀ := by rw [hq, map_mul, mul_smul, hTT]
  have hre : |q.base.re| ≤ 1 / 2 := by
    have h : q.base.re = q₀.base.re - round q₀.base.re := by
      simp [hq', ← GaussianInt.intCast_re, hw, sub_eq_add_neg]
    rw [h]; exact abs_sub_round _
  have him : |q.base.im| ≤ 1 / 2 := by
    have h : q.base.im = q₀.base.im - round q₀.base.im := by
      simp [hq', ← GaussianInt.intCast_im, hw, sub_eq_add_neg]
    rw [h]; exact abs_sub_round _
  set S : SL(2, GaussianInt) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ with hS
  have hSS : toSL S = inversionMatrix := by
    ext i j
    rw [toSL_apply]
    fin_cases i <;> fin_cases j <;> simp [hS, inversionMatrix]
  have hheight : (inversionMatrix • q).height ≤ q.height := by
    have h1 : (inversionMatrix • q) = toSL (S * (T * g₀)) • p := by
      rw [map_mul, mul_smul, hSS]
    have h2 : q.height = q₀.height := by simp [hq']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left p.height_pos.le (p.heightFactor_pos _) (hmin' _)
  rw [inversionMatrix_smul_height] at hheight
  have hq0 := q.height_pos
  have hd : 1 ≤ Complex.normSq q.base + q.height ^ 2 := by
    have hpos : 0 < Complex.normSq q.base + q.height ^ 2 := by
      have := Complex.normSq_nonneg q.base
      positivity
    rw [div_le_iff₀ hpos] at hheight
    by_contra hlt
    nlinarith
  refine ⟨T * g₀, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 hre).1]
  · exact (abs_le.1 hre).2
  · linarith [(abs_le.1 him).1]
  · exact (abs_le.1 him).2
  · rw [Complex.normSq_apply] at hd
    change 1 / 2 ≤ q.height
    nlinarith [(abs_le.1 hre).1, (abs_le.1 hre).2, (abs_le.1 him).1, (abs_le.1 him).2]

/-- A fundamental domain of a uniformizing group containing a subgroup of finite index of
`SL(2, ℤ[i])` has finite measure. -/
theorem measure_ne_top_of_finite_index {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {X : Type*} [TopologicalSpace X] (h : IsUniformizingGroup Δ X)
    (K : Subgroup SL(2, GaussianInt)) [Finite (SL(2, GaussianInt) ⧸ K)]
    (hK : ∀ k ∈ K, toIsometryEquiv (toSL k) ∈ Δ) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Δ s hyperbolicMeasure) : hyperbolicMeasure s ≠ ⊤ := by
  have := h.countable
  set box := cuspBox (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) (1 / 2)
  set e : SL(2, GaussianInt) ⧸ K → UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
    fun c => toIsometryEquiv (toSL c.out)
  have hle : hyperbolicMeasure s ≤ hyperbolicMeasure (⋃ c, e c ⁻¹' box) := by
    refine h.measure_le hs fun x => ?_
    obtain ⟨g, hg⟩ := exists_smul_mem_cuspBox x
    set c : SL(2, GaussianInt) ⧸ K := QuotientGroup.mk g with hc
    have hk : c.out⁻¹ * g ∈ K :=
      QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq'])
    refine ⟨⟨_, hK _ hk⟩, mem_iUnion.2 ⟨c, ?_⟩⟩
    change toSL c.out • (toSL (c.out⁻¹ * g) • x) ∈ box
    rwa [← mul_smul, ← map_mul, mul_inv_cancel_left]
  have := Fintype.ofFinite (SL(2, GaussianInt) ⧸ K)
  refine ne_top_of_le_ne_top ?_ (hle.trans (measure_iUnion_fintype_le _ _))
  refine ENNReal.sum_ne_top.2 fun c _ => ?_
  rw [(measurePreserving_isometryEquiv _).measure_preimage
    (isClosed_cuspBox _ _ _ _ _).measurableSet.nullMeasurableSet,
    hyperbolicMeasure_cuspBox one_half_pos]
  finiteness

/-- A uniformizing group containing a subgroup of finite index of `SL(2, ℤ[i])` has finite, non-zero
covolume. -/
theorem exists_pos_hasHyperbolicVolume_of_finite_index
    {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (h : IsUniformizingGroup Δ (MulAction.orbitRel.Quotient Δ UpperHalfSpace3))
    (K : Subgroup SL(2, GaussianInt)) [Finite (SL(2, GaussianInt) ⧸ K)]
    (hK : ∀ k ∈ K, toIsometryEquiv (toSL k) ∈ Δ) :
    ∃ v, 0 < v ∧ HasHyperbolicVolume (MulAction.orbitRel.Quotient Δ UpperHalfSpace3) v := by
  have := h.countable
  obtain ⟨s, -, hs⟩ := h.exists_isFundamentalDomain
  set box := cuspBox (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) (1 / 2)
  have hfinite := measure_ne_top_of_finite_index h K hK hs
  have hpos : hyperbolicMeasure s ≠ 0 := fun h0 => by
    have hz := hs.measure_zero_of_invariant Set.univ (fun γ => Set.smul_set_univ)
      (measure_mono_null Set.inter_subset_right h0)
    have hbox : hyperbolicMeasure box = 0 := measure_mono_null (subset_univ _) hz
    rw [hyperbolicMeasure_cuspBox one_half_pos] at hbox
    norm_num at hbox
  exact ⟨(hyperbolicMeasure s).toReal, ENNReal.toReal_pos hpos hfinite, ENNReal.toReal_nonneg,
    Δ, h, s, hs, (ENNReal.ofReal_toReal hfinite).symm⟩

/-- The congruence group has finite, non-zero covolume. -/
theorem exists_pos_hasHyperbolicVolume :
    ∃ v, 0 < v ∧
      HasHyperbolicVolume (MulAction.orbitRel.Quotient congruenceGroup UpperHalfSpace3) v :=
  have : Finite (SL(2, GaussianInt) ⧸ congruenceKernel) :=
    Finite.of_injective _
      (QuotientGroup.kerLift_injective (Matrix.SpecialLinearGroup.map (n := Fin 2) residue₅))
  exists_pos_hasHyperbolicVolume_of_finite_index isUniformizingGroup_congruenceGroup congruenceKernel
    fun k hk => ⟨k, hk, rfl⟩

end Canon.UpperHalfSpace3.Gaussian
