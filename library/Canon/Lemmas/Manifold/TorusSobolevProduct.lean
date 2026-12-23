/-
The product rule for weak derivatives on the flat torus.
-/
import Canon.Lemmas.Manifold.TorusSobolevEmbedding
import Canon.Lemmas.Manifold.WeakFrameDeriv

/-!
# The product rule for weak derivatives on the flat torus

On the flat torus with its coordinate frame, let `r` be a real function and `F` a function with
values in a finite-dimensional space, both square integrable with square integrable weak
derivatives `dr`, `dF` along a coordinate field.  If the product `r • F` and the expression
`r • dF + dr • F` are square integrable, the latter is a weak derivative of the former
(`Manifold.FlatTorus.isWeakFrameDeriv_smul_torusFrame`).  No approximation by smooth functions
enters: the statement is read off the Fourier coefficients.

On the three-torus the integrability hypotheses hold for a bounded function `r` whose derivative
is of class `L²_1` and a function `F` of class `L²_1`, by the Sobolev embedding of `L²_1` in
`L⁴` (`Manifold.FlatTorus.memLp_four_of_isWeakFrameDeriv`) and Hölder's inequality.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- **The product rule for real functions on the flat torus.**  Let `r` and `p` be square
integrable real functions with square integrable weak derivatives `dr` and `dp` along the `j`-th
coordinate field.  If `r * p` and `r * dp + dr * p` are square integrable, the latter is a weak
derivative of the former. -/
theorem isWeakFrameDeriv_mul_real {j : Fin d} {r dr p dp : FlatTorus d → ℝ}
    (hr : MemLp r 2 (haar d)) (hdr : MemLp dr 2 (haar d)) (hp : MemLp p 2 (haar d))
    (hdp : MemLp dp 2 (haar d)) (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j r dr)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j p dp)
    (hprod : MemLp (fun q => r q * p q) 2 (haar d))
    (hder : MemLp (fun q => r q * dp q + dr q * p q) 2 (haar d)) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => r q * p q)
      (fun q => r q * dp q + dr q * p q) := by
  refine isWeakFrameDeriv_ofReal_of_mFourierCoeff hprod hder fun n => ?_
  have key := mFourierCoeff_conj_mul_add_conj_mul (f := fun q => (p q : ℂ))
    (f' := fun q => (r q : ℂ)) (g := fun q => (dp q : ℂ)) (g' := fun q => (dr q : ℂ))
    hp.ofReal hr.ofReal hdp.ofReal hdr.ofReal (h'.clm_comp Complex.ofRealCLM)
    (h.clm_comp Complex.ofRealCLM) n
  simp only [Complex.conj_ofReal] at key
  simpa only [Complex.ofReal_add, Complex.ofReal_mul] using key

/-- **The product rule on the flat torus.**  Let `r` be a real function and `F` a function with
values in a finite-dimensional space, both square integrable with square integrable weak
derivatives `dr` and `dF` along the `j`-th coordinate field.  If `r • F` and `r • dF + dr • F`
are square integrable, the latter is a weak derivative of the former. -/
theorem isWeakFrameDeriv_smul_torusFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {j : Fin d} {r dr : FlatTorus d → ℝ} {F dF : FlatTorus d → V}
    (hr : MemLp r 2 (haar d)) (hdr : MemLp dr 2 (haar d)) (hF : MemLp F 2 (haar d))
    (hdF : MemLp dF 2 (haar d)) (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j r dr)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j F dF)
    (hprod : MemLp (fun q => r q • F q) 2 (haar d))
    (hder : MemLp (fun q => r q • dF q + dr q • F q) 2 (haar d)) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => r q • F q)
      (fun q => r q • dF q + dr q • F q) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set b := Module.finBasis ℝ V with hb
  set c : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun a => LinearMap.toContinuousLinearMap (b.coord a)
    with hc
  have hca : ∀ a v, c a v = b.repr v a := fun a v => rfl
  have hscal : ∀ a, IsWeakFrameDeriv isLocalFrameOn_torusFrame j
      (fun q => r q * c a (F q)) (fun q => r q * c a (dF q) + dr q * c a (F q)) := by
    intro a
    refine isWeakFrameDeriv_mul_real hr hdr ((c a).comp_memLp' hF) ((c a).comp_memLp' hdF) h
      (h'.clm_comp (c a)) ?_ ?_
    · have h1 := (c a).comp_memLp' hprod
      refine h1.ae_eq (ae_of_all _ fun q => ?_)
      simp
    · have h1 := (c a).comp_memLp' hder
      refine h1.ae_eq (ae_of_all _ fun q => ?_)
      simp
  have hsum : ∀ s : Finset (Fin (finrank ℝ V)), IsWeakFrameDeriv isLocalFrameOn_torusFrame j
      (fun q => ∑ a ∈ s, (r q * c a (F q)) • b a)
      (fun q => ∑ a ∈ s, (r q * c a (dF q) + dr q * c a (F q)) • b a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact isWeakFrameDeriv_zero _ j
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hscal a).clm_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b a))).add ih
  refine (hsum Finset.univ).congr (ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
  · simp only [hca, mul_smul, ← Finset.smul_sum, b.sum_repr]
  · simp only [hca, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, b.sum_repr]

/-- The product of a real function of absolute value at most one almost everywhere and a
function of class `Lᵖ` is of class `Lᵖ`. -/
theorem memLp_smul_of_abs_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} {r : X → ℝ} {F : X → V}
    (hr : AEStronglyMeasurable r μ) (hb : ∀ᵐ x ∂μ, |r x| ≤ 1) (hF : MemLp F p μ) :
    MemLp (fun x => r x • F x) p μ := by
  refine MemLp.of_le_mul (c := 1) hF (hr.smul hF.1) ?_
  filter_upwards [hb] with x hx
  rw [norm_smul, one_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

/-- On the flat three-torus a square integrable function with values in a finite-dimensional
space which has square integrable weak derivatives along the coordinate fields is of class
`L⁴`: the Sobolev embedding of `L²_1` in `L⁴`, applied to the components. -/
theorem memLp_four_of_isWeakFrameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : FlatTorus 3 → V} {dF : Fin 3 → FlatTorus 3 → V}
    (hF : MemLp F 2 (haar 3))
    (hdF : ∀ i, MemLp (dF i) 2 (haar 3))
    (h : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i F (dF i)) :
    MemLp F 4 (haar 3) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set b := Module.finBasis ℝ V with hb
  set c : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ :=
    fun a => LinearMap.toContinuousLinearMap (b.coord a) with hc
  have hca : ∀ a v, c a v = b.repr v a := fun a v => rfl
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  have hcomp : ∀ a, MemLp (fun q => c a (F q)) 4 (haar 3) := by
    intro a
    refine memLp_four_of_memFrameL2Sobolev_one_real
      ⟨?_, fun i q => c a (dF i q), fun i => ⟨(h i).clm_comp (c a), ?_⟩⟩
    · rw [hμ]
      exact (c a).comp_memLp' hF
    · show MemLp _ 2 (frameVolume (torusFrame (d := 3)))
      rw [hμ]
      exact (c a).comp_memLp' (hdF i)
  have hsum : MemLp (fun q => ∑ a, ((1 : ℝ →L[ℝ] ℝ).smulRight (b a)) (c a (F q))) 4 (haar 3) :=
    memLp_finsetSum _ fun a _ => ((1 : ℝ →L[ℝ] ℝ).smulRight (b a)).comp_memLp' (hcomp a)
  refine hsum.ae_eq (ae_of_all _ fun q => ?_)
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hca, b.sum_repr]

end FlatTorus

end Manifold
