/-
Integral identities for weak derivatives on the flat torus.
-/
import Canon.Lemmas.Manifold.TorusSobolevEmbedding

/-!
# Integral identities for weak derivatives on the flat torus

Tools for integral formulas of Weitzenböck type on the flat torus, for functions of Sobolev
class `L²_1` only.

* `Manifold.FlatTorus.integral_isWeakFrameDeriv_mul_comm`: weak derivatives commute, in
  integrated form, `∫ ∂ᵢ f * ∂ⱼ g = ∫ ∂ⱼ f * ∂ᵢ g`.
* `Manifold.FlatTorus.memLp_two_mul_of_memLp_four_real`,
  `Manifold.FlatTorus.integrable_mul_mul_of_memLp_real`: Hölder's inequality with the exponents
  `4, 4, 2` of the Sobolev multiplication in dimension three, for real functions.
* `Manifold.FlatTorus.IntegralZero`: integrable functions with integral zero, closed under linear
  combinations; the weak derivatives are the first examples
  (`Manifold.FlatTorus.IntegralZero.of_isWeakFrameDeriv`).
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The product of two real functions of class `L⁴` is square integrable. -/
theorem memLp_two_mul_of_memLp_four_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x => f x * g x) 2 μ := by
  have := holderTriple_four_four_two
  exact hg.mul' hf

/-- Hölder's inequality with the exponents `4, 2, 4`, for real functions: the product of a
square integrable function and two functions of class `L⁴` is integrable. -/
theorem integrable_mul_mul_of_memLp_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 2 μ) (hh : MemLp h 4 μ) :
    Integrable (fun x => f x * (g x * h x)) μ := by
  refine ((memLp_two_mul_of_memLp_four_real hf hh).integrable_mul hg).congr
    (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  ring

/-- Almost everywhere for the volume of the coordinate frame of the flat torus means almost
everywhere for its Haar measure. -/
theorem ae_frameVolume_torusFrame_eq_ae_haar :
    ae (frameVolume (torusFrame (d := d))) = ae (haar d) := by
  rw [frameVolume_torusFrame_eq_haar]

/-- **Weak derivatives commute** on the flat torus, in integrated form: for real functions `f`
and `g` with square integrable weak derivatives along the `i`-th and `j`-th coordinate fields,
the integral of `∂ᵢ f * ∂ⱼ g` equals that of `∂ⱼ f * ∂ᵢ g`.  Both are the sum over the
frequencies `n` of `4 π² nᵢ nⱼ` times the product of the Fourier coefficients. -/
theorem integral_isWeakFrameDeriv_mul_comm {i j : Fin d} {f g fi fj gi gj : FlatTorus d → ℝ}
    (hfi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f fi)
    (hfj : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f fj)
    (hgi : IsWeakFrameDeriv isLocalFrameOn_torusFrame i g gi)
    (hgj : IsWeakFrameDeriv isLocalFrameOn_torusFrame j g gj)
    (hfi2 : MemLp fi 2 (haar d)) (hfj2 : MemLp fj 2 (haar d))
    (hgi2 : MemLp gi 2 (haar d)) (hgj2 : MemLp gj 2 (haar d)) :
    ∫ q, fi q * gj q ∂haar d = ∫ q, fj q * gi q ∂haar d := by
  have cfi := mFourierCoeff_of_isWeakFrameDeriv (hfi.clm_comp Complex.ofRealCLM)
  have cfj := mFourierCoeff_of_isWeakFrameDeriv (hfj.clm_comp Complex.ofRealCLM)
  have cgi := mFourierCoeff_of_isWeakFrameDeriv (hgi.clm_comp Complex.ofRealCLM)
  have cgj := mFourierCoeff_of_isWeakFrameDeriv (hgj.clm_comp Complex.ofRealCLM)
  have p1 := hasSum_conj_mFourierCoeff_mul hfi2.ofReal hgj2.ofReal
  have p2 := hasSum_conj_mFourierCoeff_mul hfj2.ofReal hgi2.ofReal
  have hterm : (fun n : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (fi q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gj q : ℂ)) n) =
      fun n : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (fj q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n := by
    funext n
    have e1 := cfi n
    have e2 := cfj n
    have e3 := cgi n
    have e4 := cgj n
    simp only [Complex.ofRealCLM_apply] at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have p1' : HasSum (fun n : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (fj q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n)
      (∫ q, conj (fi q : ℂ) * (gj q : ℂ) ∂haar d) := by
    rw [← hterm]
    exact p1
  have p2' : HasSum (fun n : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (fj q : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (gi q : ℂ)) n)
      (∫ q, conj (fj q : ℂ) * (gi q : ℂ) ∂haar d) := p2
  have huniq := p1'.unique p2'
  simp only [Complex.conj_ofReal] at huniq
  have h1 : ∫ q, (fi q : ℂ) * (gj q : ℂ) ∂haar d = ((∫ q, fi q * gj q ∂haar d : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal
  have h2 : ∫ q, (fj q : ℂ) * (gi q : ℂ) ∂haar d = ((∫ q, fj q * gi q ∂haar d : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal
  rw [h1, h2] at huniq
  exact_mod_cast huniq

/-- A real function on the flat torus is integrable with integral zero. -/
def IntegralZero (f : FlatTorus d → ℝ) : Prop :=
  Integrable f (haar d) ∧ ∫ q, f q ∂haar d = 0

theorem IntegralZero.add {f g : FlatTorus d → ℝ} (hf : IntegralZero f) (hg : IntegralZero g) :
    IntegralZero fun q => f q + g q :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

theorem IntegralZero.sub {f g : FlatTorus d → ℝ} (hf : IntegralZero f) (hg : IntegralZero g) :
    IntegralZero fun q => f q - g q :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

theorem IntegralZero.const_mul {f : FlatTorus d → ℝ} (hf : IntegralZero f) (c : ℝ) :
    IntegralZero fun q => c * f q :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2, mul_zero]⟩

/-- A weak derivative along a coordinate field of the flat torus has integral zero. -/
theorem IntegralZero.of_isWeakFrameDeriv {i : Fin d} {f g : FlatTorus d → ℝ}
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame i f g) : IntegralZero g :=
  ⟨integrable_of_isWeakFrameDeriv h, integral_eq_zero_of_isWeakFrameDeriv h⟩

/-- A nonnegative function with integral zero vanishes almost everywhere. -/
theorem IntegralZero.ae_eq_zero {f : FlatTorus d → ℝ} (hf : IntegralZero f) (h0 : ∀ q, 0 ≤ f q) :
    ∀ᵐ q ∂haar d, f q = 0 :=
  (integral_eq_zero_iff_of_nonneg (fun q => h0 q) hf.1).mp hf.2

/-- A function equal almost everywhere to a function with integral zero has integral zero. -/
theorem IntegralZero.congr {f g : FlatTorus d → ℝ} (hf : IntegralZero f)
    (h : ∀ᵐ q ∂haar d, g q = f q) : IntegralZero g :=
  ⟨hf.1.congr (h.mono fun _ hq => hq.symm), (integral_congr_ae h).trans hf.2⟩

end FlatTorus

end Manifold
