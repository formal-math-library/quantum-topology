/-
Weak derivatives of pairs and families, commuting second derivatives, and product rules on the
flat torus: a continuously differentiable factor, and a function of class `L²_2` and modulus one.
-/
import Canon.Lemmas.Manifold.TorusProductRule
import Canon.Lemmas.Manifold.TorusSobolevProduct

/-!
# Products with a function of class `L²_2` and modulus one on the flat three-torus

Weak derivatives along a frame (`Manifold.IsWeakFrameDeriv`) of pairs and of finite families of
functions are taken componentwise.  On the flat torus weak derivatives of the second order along
two coordinate fields commute, and the product of a continuously differentiable function and a
square integrable function with a square integrable weak derivative has the weak derivative
given by the product rule.  On the flat three-torus the same holds for the products of the real
and the imaginary part of a function of Sobolev class `L²_2` and modulus one with functions of
class `L²_1`.

## Main results

* `Manifold.IsWeakFrameDeriv.prodMk`, `Manifold.isWeakFrameDeriv_pi`: weak derivatives of pairs
  and of finite families.
* `Manifold.FlatTorus.ae_eq_of_isWeakFrameDeriv_comm`: weak derivatives of the second order
  along two coordinate fields of the flat torus agree almost everywhere.
* `Manifold.FlatTorus.isWeakFrameDeriv_smul_of_contDiff`,
  `Manifold.FlatTorus.isWeakFrameDeriv_bilin_of_contDiff`: the product rule for a continuously
  differentiable factor, in a product with a scalar and in a bilinear product.
* `Manifold.FlatTorus.isWeakFrameDeriv_re_smul_add_im_smul`: the product rule for
  `Re z • F + Im z • G`, with `z` of class `L²_2` and modulus one and `F`, `G` of class `L²_1`.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']

variable {he : IsLocalFrameOn I E ∞ e univ} {i : ι}

/-- A pair of weak derivatives is a weak derivative of the pair of functions. -/
theorem IsWeakFrameDeriv.prodMk {f g : M → V} {f' g' : M → V'} (h : IsWeakFrameDeriv he i f g)
    (h' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => (f x, f' x)) (fun x => (g x, g' x)) := by
  refine ((h.clm_comp (ContinuousLinearMap.inl ℝ V V')).add
    (h'.clm_comp (ContinuousLinearMap.inr ℝ V V'))).congr (ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · simp
  · simp

/-- A finite family of weak derivatives is a weak derivative of the family of functions. -/
theorem isWeakFrameDeriv_pi {κ : Type*} [Fintype κ] [DecidableEq κ] {f g : κ → M → V}
    (h : ∀ a, IsWeakFrameDeriv he i (f a) (g a)) :
    IsWeakFrameDeriv he i (fun x a => f a x) (fun x a => g a x) := by
  have hsum : ∀ s : Finset κ, IsWeakFrameDeriv he i
      (fun x => ∑ a ∈ s, ContinuousLinearMap.single ℝ (fun _ : κ => V) a (f a x))
      (fun x => ∑ a ∈ s, ContinuousLinearMap.single ℝ (fun _ : κ => V) a (g a x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact isWeakFrameDeriv_zero he i
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((h a).clm_comp (ContinuousLinearMap.single ℝ (fun _ : κ => V) a)).add ih
  refine (hsum Finset.univ).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · funext a
    simp [Finset.sum_apply, Pi.single_apply]
  · funext a
    simp [Finset.sum_apply, Pi.single_apply]

end General

namespace FlatTorus

variable {d : ℕ}

/-- **Weak derivatives commute** on the flat torus: if a complex function `f` has weak
derivatives `fi`, `fj` along the `i`-th and `j`-th coordinate fields, and these have square
integrable weak derivatives `fij` along the `j`-th and `fji` along the `i`-th field, then
`fij = fji` almost everywhere.  Both have the Fourier coefficients `(2 π i)² nᵢ nⱼ` times those
of `f`. -/
theorem ae_eq_of_isWeakFrameDeriv_comm {i j : Fin d} {f fi fj fij fji : FlatTorus d → ℂ}
    (hi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f fi)
    (hj : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f fj)
    (hij : IsWeakFrameDeriv isLocalFrameOn_torusFrame j fi fij)
    (hji : IsWeakFrameDeriv isLocalFrameOn_torusFrame i fj fji)
    (h2 : MemLp fij 2 (haar d)) (h2' : MemLp fji 2 (haar d)) :
    fij =ᵐ[haar d] fji := by
  have hcoef : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff fij n = UnitAddTorus.mFourierCoeff fji n := by
    intro n
    rw [mFourierCoeff_of_isWeakFrameDeriv hij n, mFourierCoeff_of_isWeakFrameDeriv hi n,
      mFourierCoeff_of_isWeakFrameDeriv hji n, mFourierCoeff_of_isWeakFrameDeriv hj n]
    ring
  have hm : MemLp (fun q => fij q - fji q) 2 (haar d) := h2.sub h2'
  have hzero := ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero hm fun n => by
    have h1 := hcoef n
    rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar] at h1
    simp only [conj_torusPhase, mul_sub]
    rw [integral_sub (integrable_torusPhase_mul (h2.integrable one_le_two) (-n))
      (integrable_torusPhase_mul (h2'.integrable one_le_two) (-n)), h1, sub_self]
  filter_upwards [hzero] with q hq
  exact sub_eq_zero.mp hq

/-- **The product rule for a continuously differentiable factor** on the flat torus.  Let `a` be
a real function on the torus whose pull-back to `ℝᵈ` is continuously differentiable, and let `F`
be a square integrable function with values in a finite-dimensional space, with a square
integrable weak derivative `dF` along the `j`-th coordinate field.  Then `a • F` and
`a • dF + (∂ⱼ a) • F` are square integrable and the latter is a weak derivative of the
former. -/
theorem isWeakFrameDeriv_smul_of_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {a : FlatTorus d → ℝ} (ha : ContDiff ℝ 1 (a ∘ proj))
    {F dF : FlatTorus d → V} {j : Fin d} (hF : MemLp F 2 (haar d)) (hdF : MemLp dF 2 (haar d))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j F dF) :
    MemLp (fun q => a q • F q) 2 (haar d) ∧
      MemLp (fun q => a q • dF q + frameDeriv torusFrame j a q • F q) 2 (haar d) ∧
      IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => a q • F q)
        (fun q => a q • dF q + frameDeriv torusFrame j a q • F q) := by
  have hca : Continuous a := isQuotientMap_proj.continuous_iff.2 ha.continuous
  have hcd : Continuous (frameDeriv torusFrame j a) := continuous_frameDeriv_torusFrame ha j
  have m1 : MemLp (fun q => a q • F q) 2 (haar d) :=
    hF.smul (memLp_haar_of_continuous hca ⊤)
  have m2 : MemLp (fun q => a q • dF q + frameDeriv torusFrame j a q • F q) 2 (haar d) :=
    (hdF.smul (memLp_haar_of_continuous hca ⊤)).add (hF.smul (memLp_haar_of_continuous hcd ⊤))
  exact ⟨m1, m2, isWeakFrameDeriv_smul_torusFrame (memLp_haar_of_continuous hca 2)
    (memLp_haar_of_continuous hcd 2) hF hdF (isWeakFrameDeriv_torusFrame ha j) h m1 m2⟩

/-- **The product rule for a bilinear product with a continuously differentiable factor** on the
flat torus.  Let `B` be a continuous bilinear map between finite-dimensional spaces, `A` a
function on the torus whose pull-back to `ℝᵈ` is continuously differentiable, and `F` a square
integrable function with a square integrable weak derivative `dF` along the `j`-th coordinate
field.  Then `B A F` and `B A dF + B (∂ⱼ A) F` are square integrable and the latter is a weak
derivative of the former. -/
theorem isWeakFrameDeriv_bilin_of_contDiff {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {A : FlatTorus d → V₁} (hA : ContDiff ℝ 1 (A ∘ proj))
    {F dF : FlatTorus d → V₂} {j : Fin d} (hF : MemLp F 2 (haar d)) (hdF : MemLp dF 2 (haar d))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j F dF) :
    MemLp (fun q => B (A q) (F q)) 2 (haar d) ∧
      MemLp (fun q => B (A q) (dF q) + B (frameDeriv torusFrame j A q) (F q)) 2 (haar d) ∧
      IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => B (A q) (F q))
        (fun q => B (A q) (dF q) + B (frameDeriv torusFrame j A q) (F q)) := by
  have : CompleteSpace V₁ := FiniteDimensional.complete ℝ V₁
  have : CompleteSpace V₂ := FiniteDimensional.complete ℝ V₂
  have : CompleteSpace V₃ := FiniteDimensional.complete ℝ V₃
  set b := Module.finBasis ℝ V₁ with hb
  set c : Fin (Module.finrank ℝ V₁) → V₁ →L[ℝ] ℝ :=
    fun m => LinearMap.toContinuousLinearMap (b.coord m) with hc
  have hca : ∀ m v, c m v = b.repr v m := fun m v => rfl
  have hterm : ∀ m, MemLp (fun q => c m (A q) • B (b m) (F q)) 2 (haar d) ∧
      MemLp (fun q => c m (A q) • B (b m) (dF q)
        + frameDeriv torusFrame j (fun q => c m (A q)) q • B (b m) (F q)) 2 (haar d) ∧
      IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => c m (A q) • B (b m) (F q))
        (fun q => c m (A q) • B (b m) (dF q)
          + frameDeriv torusFrame j (fun q => c m (A q)) q • B (b m) (F q)) := fun m =>
    isWeakFrameDeriv_smul_of_contDiff (a := fun q => c m (A q))
      ((c m).contDiff.comp hA) ((B (b m)).comp_memLp' hF) ((B (b m)).comp_memLp' hdF)
      (h.clm_comp (B (b m)))
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ V₁)),
      MemLp (fun q => ∑ m ∈ s, c m (A q) • B (b m) (F q)) 2 (haar d) ∧
      MemLp (fun q => ∑ m ∈ s, (c m (A q) • B (b m) (dF q)
        + frameDeriv torusFrame j (fun q => c m (A q)) q • B (b m) (F q))) 2 (haar d) ∧
      IsWeakFrameDeriv isLocalFrameOn_torusFrame j
        (fun q => ∑ m ∈ s, c m (A q) • B (b m) (F q))
        (fun q => ∑ m ∈ s, (c m (A q) • B (b m) (dF q)
          + frameDeriv torusFrame j (fun q => c m (A q)) q • B (b m) (F q))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MemLp.zero, MemLp.zero, isWeakFrameDeriv_zero _ j⟩
    | insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      exact ⟨(hterm m).1.add ih.1, (hterm m).2.1.add ih.2.1, (hterm m).2.2.add ih.2.2⟩
  have e0 : ∀ q, ∑ m, c m (A q) • B (b m) (F q) = B (A q) (F q) := by
    intro q
    conv_rhs => rw [← b.sum_repr (A q)]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      hca]
  have e1 : ∀ q, ∑ m, (c m (A q) • B (b m) (dF q)
      + frameDeriv torusFrame j (fun q => c m (A q)) q • B (b m) (F q)) =
      B (A q) (dF q) + B (frameDeriv torusFrame j A q) (F q) := by
    intro q
    rw [Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [← b.sum_repr (A q)]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, hca]
    · conv_rhs => rw [← b.sum_repr (frameDeriv torusFrame j A q)]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [frameDeriv_torusFrame_clm_comp (c m) hA j q, hca]
  obtain ⟨s1, s2, s3⟩ := hsum Finset.univ
  exact ⟨s1.ae_eq (ae_of_all _ e0), s2.ae_eq (ae_of_all _ e1),
    s3.congr (ae_of_all _ e0) (ae_of_all _ e1)⟩

/-- **The product rule for a function of class `L²_2` and modulus one** on the flat
three-torus.  Let `z` be a complex function of Sobolev class `L²_2`, of modulus one almost
everywhere, with weak derivatives `dz i`, and let `F` and `G` be square integrable functions
with values in a finite-dimensional space, with square integrable weak derivatives `dF i` and
`dG i`.  Then the function `Re z • F + Im z • G` and the product rule expression for its
derivative along the `i`-th coordinate field are square integrable, and the latter is a weak
derivative of the former.  The products of derivatives are square integrable because functions
of class `L²_1` on the three-torus are of class `L⁴`. -/
theorem isWeakFrameDeriv_re_smul_add_im_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {z : FlatTorus 3 → ℂ}
    {dz : Fin 3 → FlatTorus 3 → ℂ}
    (hz2 : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 2 z)
    (hz1 : ∀ᵐ x ∂haar 3, ‖z x‖ = 1)
    (hdz : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i z (dz i))
    {F G : FlatTorus 3 → V} {dF dG : Fin 3 → FlatTorus 3 → V} (hF : MemLp F 2 (haar 3))
    (hdF : ∀ i, MemLp (dF i) 2 (haar 3))
    (hwF : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i F (dF i))
    (hG : MemLp G 2 (haar 3)) (hdG : ∀ i, MemLp (dG i) 2 (haar 3))
    (hwG : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i G (dG i)) (i : Fin 3) :
    MemLp (fun x => (z x).re • F x + (z x).im • G x) 2 (haar 3) ∧
      MemLp (fun x => ((z x).re • dF i x + (z x).im • dG i x)
        + ((dz i x).re • F x + (dz i x).im • G x)) 2 (haar 3) ∧
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
        (fun x => (z x).re • F x + (z x).im • G x)
        (fun x => ((z x).re • dF i x + (z x).im • dG i x)
          + ((dz i x).re • F x + (dz i x).im • G x)) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hμ : frameVolume (torusFrame (d := 3)) = haar 3 := frameVolume_torusFrame_eq_haar
  have hzL : MemLp z 2 (haar 3) := by
    have := hz2.memLp
    rwa [hμ] at this
  have hdz1 : ∀ i, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (dz i) := fun i =>
    hz2.of_isWeakFrameDeriv (hdz i)
  have hdzL : ∀ i, MemLp (dz i) 2 (haar 3) := fun i => by
    have := (hdz1 i).memLp
    rwa [hμ] at this
  have hH := holderTriple_four_four_two
  -- the product rule for a bounded real factor
  have key : ∀ (r : FlatTorus 3 → ℝ) (dr : FlatTorus 3 → ℝ) (K dK : FlatTorus 3 → V),
      MemLp r 2 (haar 3) → MemLp dr 2 (haar 3) → MemLp dr 4 (haar 3) →
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i r dr →
      (∀ᵐ x ∂haar 3, |r x| ≤ 1) → MemLp K 2 (haar 3) → MemLp K 4 (haar 3) →
      MemLp dK 2 (haar 3) → IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i K dK →
      MemLp (fun x => r x • K x) 2 (haar 3) ∧
      MemLp (fun x => r x • dK x + dr x • K x) 2 (haar 3) ∧
      IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
        (fun x => r x • K x) (fun x => r x • dK x + dr x • K x) := by
    intro r dr K dK hr hdr hdr4 hw hb hK hK4 hdK hwK
    have m1 : MemLp (fun x => r x • K x) 2 (haar 3) := memLp_smul_of_abs_le_one hr.1 hb hK
    have m2 : MemLp (fun x => r x • dK x + dr x • K x) 2 (haar 3) :=
      (memLp_smul_of_abs_le_one hr.1 hb hdK).add (hK4.smul hdr4)
    exact ⟨m1, m2, isWeakFrameDeriv_smul_torusFrame hr hdr hK hdK hw hwK m1 m2⟩
  have k1 := key (fun x => (z x).re) (fun x => (dz i x).re) F (dF i)
    (Complex.reCLM.comp_memLp' hzL) (Complex.reCLM.comp_memLp' (hdzL i))
    (memLp_four_of_memFrameL2Sobolev_one_real ((hdz1 i).clm_comp Complex.reCLM))
    ((hdz i).clm_comp Complex.reCLM)
    (hz1.mono fun x hx => (Complex.abs_re_le_norm (z x)).trans hx.le) hF
    (memLp_four_of_isWeakFrameDeriv hF hdF hwF) (hdF i) (hwF i)
  have k2 := key (fun x => (z x).im) (fun x => (dz i x).im) G (dG i)
    (Complex.imCLM.comp_memLp' hzL) (Complex.imCLM.comp_memLp' (hdzL i))
    (memLp_four_of_memFrameL2Sobolev_one_real ((hdz1 i).clm_comp Complex.imCLM))
    ((hdz i).clm_comp Complex.imCLM)
    (hz1.mono fun x hx => (Complex.abs_im_le_norm (z x)).trans hx.le) hG
    (memLp_four_of_isWeakFrameDeriv hG hdG hwG) (hdG i) (hwG i)
  have e1 : ∀ x, ((z x).re • dF i x + (dz i x).re • F x)
      + ((z x).im • dG i x + (dz i x).im • G x) =
      ((z x).re • dF i x + (z x).im • dG i x)
        + ((dz i x).re • F x + (dz i x).im • G x) := fun x => by abel
  refine ⟨k1.1.add k2.1, (k1.2.1.add k2.2.1).ae_eq (ae_of_all _ e1), ?_⟩
  exact (k1.2.2.add k2.2.2).congr (ae_eq_refl _) (ae_of_all _ e1)

end FlatTorus

end Manifold
