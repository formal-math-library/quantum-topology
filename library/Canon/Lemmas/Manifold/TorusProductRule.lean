/-
The product rule for weak derivatives on the flat torus, in Fourier coefficients, and functions
of modulus one.
-/
import Canon.Lemmas.Manifold.TorusFourierWeak

/-!
# The product rule on the flat torus and functions of modulus one

For square integrable functions `f`, `f'` on the flat torus with square integrable weak
derivatives `g`, `g'` along a coordinate field, the function `conj f' * g + conj g' * f` has the
Fourier coefficients of a derivative of `conj f' * f`
(`Manifold.FlatTorus.mFourierCoeff_conj_mul_add_conj_mul`); the proof is Parseval's identity,
no approximation by smooth functions is needed.  So the product rule holds whenever the product
and the candidate derivative are square integrable (`Manifold.FlatTorus.isWeakFrameDeriv_mul`).

Consequences for a function `γ` of modulus one almost everywhere, of Sobolev class `L²_1`:

* `conj γ * g` is purely imaginary almost everywhere (`Manifold.FlatTorus.ae_re_conj_mul_eq_zero`);
* if the imaginary parts of `γ⁻¹ g` and `γ'⁻¹ g'` differ by a constant `b`, then `b` is an
  integral multiple of `2 π`
  (`Manifold.FlatTorus.exists_int_of_memFrameL2Sobolev_of_im_inv_mul_sub_eq_const`): the periods
  of the closed form `γ⁻¹ dγ / i` are integral multiples of `2 π`;
* if the imaginary parts of all the `γ⁻¹ gᵢ` vanish, then `γ` is constant almost everywhere
  (`Manifold.FlatTorus.exists_ae_eq_const_of_im_inv_mul_eq_zero`).
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The product of a function of modulus at most one almost everywhere and a function of class
`Lᵖ` is of class `Lᵖ`. -/
theorem memLp_mul_of_norm_le_one {p : ℝ≥0∞} {φ u : FlatTorus d → ℂ}
    (hφ : AEStronglyMeasurable φ (haar d)) (hb : ∀ᵐ q ∂haar d, ‖φ q‖ ≤ 1)
    (hu : MemLp u p (haar d)) : MemLp (fun q : FlatTorus d => φ q * u q) p (haar d) := by
  refine MemLp.of_le_mul (c := 1) hu (hφ.mul hu.1) ?_
  filter_upwards [hb] with q hq
  rw [norm_mul, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hq

/-- Multiplying by a character shifts the Fourier coefficients. -/
theorem mFourierCoeff_torusPhase_mul (m n : Fin d → ℤ) (u : FlatTorus d → ℂ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => torusPhase m q * u q) n =
      UnitAddTorus.mFourierCoeff u (n - m) := by
  rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h : torusPhase (-(n - m)) q = torusPhase (-n) q * torusPhase m q := by
    have h1 : -(n - m) = -n + m := by abel
    rw [h1]
    exact UnitAddTorus.mFourier_add
  simp only [h]
  ring

/-- The conjugate of a character is the character of the opposite frequency. -/
theorem conj_torusPhase (n : Fin d → ℤ) (q : FlatTorus d) :
    conj (torusPhase n q) = torusPhase (-n) q :=
  (UnitAddTorus.mFourier_neg (n := n) (x := q)).symm

/-- The Fourier coefficient of index `n` of `conj u * v` is the integral of
`conj (torusPhase n * u) * v`. -/
theorem mFourierCoeff_conj_mul (u v : FlatTorus d → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => conj (u q) * v q) n =
      ∫ q, conj (torusPhase n q * u q) * v q ∂haar d := by
  rw [mFourierCoeff_eq_integral_haar]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [map_mul, conj_torusPhase]
  ring

/-- **The product rule in Fourier coefficients.**  Let `f` and `f'` be square integrable
functions on the flat torus with square integrable weak derivatives `g` and `g'` along the
`j`-th coordinate field.  Then the Fourier coefficient of index `n` of
`conj f' * g + conj g' * f` is `2 π i n j` times that of `conj f' * f`: the former function is
the weak derivative of the latter. -/
theorem mFourierCoeff_conj_mul_add_conj_mul {j : Fin d} {f f' g g' : FlatTorus d → ℂ}
    (hf : MemLp f 2 (haar d)) (hf' : MemLp f' 2 (haar d)) (hg : MemLp g 2 (haar d))
    (hg' : MemLp g' 2 (haar d)) (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f g)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f' g') (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun q : FlatTorus d => conj (f' q) * g q + conj (g' q) * f q) n =
      (2 * π * Complex.I * n j) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => conj (f' q) * f q) n := by
  have hφ : AEStronglyMeasurable (torusPhase (d := d) n) (haar d) :=
    (continuous_torusPhase n).aestronglyMeasurable
  have hb : ∀ᵐ q ∂haar d, ‖torusPhase n q‖ ≤ 1 := ae_of_all _ fun q => (norm_torusPhase n q).le
  have hu : MemLp (fun q : FlatTorus d => torusPhase n q * f' q) 2 (haar d) :=
    memLp_mul_of_norm_le_one hφ hb hf'
  have hw : MemLp (fun q : FlatTorus d => torusPhase n q * g' q) 2 (haar d) :=
    memLp_mul_of_norm_le_one hφ hb hg'
  have p1 := hasSum_conj_mFourierCoeff_mul hu hg
  have p2 := hasSum_conj_mFourierCoeff_mul hw hf
  have p3 := hasSum_conj_mFourierCoeff_mul hu hf
  have hterm : (fun m : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => torusPhase n q * f' q) m) *
          UnitAddTorus.mFourierCoeff g m +
        conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => torusPhase n q * g' q) m) *
          UnitAddTorus.mFourierCoeff f m) = fun m : Fin d → ℤ =>
      (2 * π * Complex.I * n j) *
        (conj (UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => torusPhase n q * f' q) m) *
          UnitAddTorus.mFourierCoeff f m) := by
    funext m
    rw [mFourierCoeff_torusPhase_mul, mFourierCoeff_torusPhase_mul,
      mFourierCoeff_of_isWeakFrameDeriv h m, mFourierCoeff_of_isWeakFrameDeriv h' (m - n)]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Pi.sub_apply,
      Int.cast_sub, map_sub, map_intCast]
    ring
  have hsum := p1.add p2
  rw [hterm] at hsum
  have huniq := hsum.unique (p3.mul_left (2 * π * Complex.I * n j))
  have hcf' : MemLp (fun q : FlatTorus d => conj (f' q)) 2 (haar d) := hf'.star
  have hcg' : MemLp (fun q : FlatTorus d => conj (g' q)) 2 (haar d) := hg'.star
  have hi1 : Integrable (fun q : FlatTorus d => conj (f' q) * g q) (haar d) :=
    hcf'.integrable_mul hg
  have hi2 : Integrable (fun q : FlatTorus d => conj (g' q) * f q) (haar d) :=
    hcg'.integrable_mul hf
  rw [mFourierCoeff_add_haar hi1 hi2, mFourierCoeff_conj_mul, mFourierCoeff_conj_mul,
    mFourierCoeff_conj_mul]
  exact huniq

/-- **Functions of modulus one.**  Let `γ` be a function of modulus one almost everywhere on the
flat torus with a square integrable weak derivative `g` along a coordinate field.  Then
`conj γ * g` is purely imaginary almost everywhere: `|γ|² = 1` has derivative zero. -/
theorem ae_re_conj_mul_eq_zero {j : Fin d} {γ g : FlatTorus d → ℂ}
    (hγ2 : MemLp γ 2 (haar d)) (hγ : ∀ᵐ q ∂haar d, ‖γ q‖ = 1) (hg : MemLp g 2 (haar d))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ g) :
    ∀ᵐ q ∂haar d, (conj (γ q) * g q).re = 0 := by
  have hm1 : MemLp (fun q : FlatTorus d => conj (γ q) * g q) 2 (haar d) :=
    memLp_mul_of_norm_le_one hγ2.star.1
      (hγ.mono fun q hq => by rw [RCLike.norm_conj, hq]) hg
  have hm2 : MemLp (fun q : FlatTorus d => conj (g q) * γ q) 2 (haar d) := by
    have h1 : MemLp (fun q : FlatTorus d => γ q * conj (g q)) 2 (haar d) :=
      memLp_mul_of_norm_le_one hγ2.1 (hγ.mono fun q hq => hq.le) hg.star
    exact h1.congr_norm (hg.star.1.mul hγ2.1) (ae_of_all _ fun q => by rw [mul_comm])
  have hcoef : ∀ n : Fin d → ℤ, UnitAddTorus.mFourierCoeff
      (fun q : FlatTorus d => conj (γ q) * g q + conj (g q) * γ q) n = 0 := by
    intro n
    rw [mFourierCoeff_conj_mul_add_conj_mul hγ2 hγ2 hg hg h h n]
    have h1 : UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => conj (γ q) * γ q) n =
        UnitAddTorus.mFourierCoeff (fun _ : FlatTorus d => (1 : ℂ)) n := by
      rw [mFourierCoeff_eq_integral_haar, mFourierCoeff_eq_integral_haar]
      refine integral_congr_ae ?_
      filter_upwards [hγ] with q hq
      rw [Complex.conj_mul', hq]
      norm_num
    have hone : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) j
        (fun _ : FlatTorus d => (1 : ℂ)) (fun _ : FlatTorus d => (0 : ℂ)) := by
      have h2 := isWeakFrameDeriv_torusFrame (d := d) (f := fun _ : FlatTorus d => (1 : ℂ))
        contDiff_const j
      refine h2.congr (ae_eq_refl _) (ae_of_all _ fun q => ?_)
      exact frameDeriv_torusFrame_const j (1 : ℂ) q
    have h3 := mFourierCoeff_of_isWeakFrameDeriv hone n
    rw [h1, ← h3, mFourierCoeff_eq_integral_haar]
    simp
  have hm : MemLp (fun q : FlatTorus d => conj (γ q) * g q + conj (g q) * γ q) 2 (haar d) :=
    hm1.add hm2
  have hzero := ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero hm fun n => by
    have h4 := hcoef n
    rw [mFourierCoeff_eq_integral_haar] at h4
    simpa only [conj_torusPhase] using h4
  filter_upwards [hzero] with q hq
  have h5 : conj (g q) * γ q = conj (conj (γ q) * g q) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  have h6 : conj (γ q) * g q + conj (conj (γ q) * g q) = 0 := by
    rw [← h5]
    exact hq
  rw [Complex.add_conj] at h6
  have h7 : (2 * (conj (γ q) * g q).re : ℝ) = 0 := by
    exact_mod_cast h6
  linarith

/-- The weak derivative of a function `γ` of modulus one on the flat torus is
`i Im (conj γ * g) * γ` almost everywhere. -/
theorem ae_eq_I_mul_im_mul {j : Fin d} {γ g : FlatTorus d → ℂ}
    (hγ2 : MemLp γ 2 (haar d)) (hγ : ∀ᵐ q ∂haar d, ‖γ q‖ = 1) (hg : MemLp g 2 (haar d))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ g) :
    ∀ᵐ q ∂haar d, g q = Complex.I * ((conj (γ q) * g q).im : ℂ) * γ q := by
  filter_upwards [hγ, ae_re_conj_mul_eq_zero hγ2 hγ hg h] with q hq hre
  have h1 : γ q * conj (γ q) = 1 := by
    rw [Complex.mul_conj', hq]
    norm_num
  have h2 : conj (γ q) * g q = Complex.I * ((conj (γ q) * g q).im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (conj (γ q) * g q), hre]
    push_cast
    ring
  calc g q = γ q * conj (γ q) * g q := by rw [h1, one_mul]
    _ = γ q * (conj (γ q) * g q) := by ring
    _ = γ q * (Complex.I * ((conj (γ q) * g q).im : ℂ)) := by rw [← h2]
    _ = Complex.I * ((conj (γ q) * g q).im : ℂ) * γ q := by ring

/-- A square integrable function `δ` on the flat torus with `∂ⱼ δ = i b δ`, in Fourier
coefficients, vanishes almost everywhere unless `b` is an integral multiple of `2 π`. -/
theorem ae_eq_zero_of_mFourierCoeff_twist {j : Fin d} {δ : FlatTorus d → ℂ}
    (hδ : MemLp δ 2 (haar d)) {b : ℝ} (hb : ∀ m : ℤ, b ≠ 2 * π * m)
    (h : ∀ n : Fin d → ℤ, (Complex.I * b) * UnitAddTorus.mFourierCoeff δ n =
      (2 * π * Complex.I * n j) * UnitAddTorus.mFourierCoeff δ n) :
    δ =ᵐ[haar d] 0 := by
  refine ae_eq_zero_of_integral_conj_torusPhase_mul_eq_zero hδ fun n => ?_
  have h1 : UnitAddTorus.mFourierCoeff δ n = 0 := by
    have h2 : (Complex.I * ((b - 2 * π * n j : ℝ) : ℂ)) * UnitAddTorus.mFourierCoeff δ n = 0 := by
      push_cast
      linear_combination h n
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact (Complex.I_ne_zero h4).elim
      · have h5 : b - 2 * π * n j = 0 := by exact_mod_cast h4
        exact (hb (n j) (by linarith)).elim
    · exact h3
  rw [mFourierCoeff_eq_integral_haar] at h1
  simpa only [conj_torusPhase] using h1

/-- **Logarithmic derivatives of functions of modulus one on the torus.**  Let `γ` and `γ'` be
functions of modulus one almost everywhere on the flat torus, with square integrable weak
derivatives `g` and `g'` along the `j`-th coordinate field.  If the imaginary parts of
`γ⁻¹ g` and `γ'⁻¹ g'` differ by a constant `b` almost everywhere, then `b` is an integral
multiple of `2 π`: the function `conj γ' * γ` has derivative `i b` times itself, and is not
zero. -/
theorem exists_int_of_im_inv_mul_sub_eq_const {j : Fin d} {γ γ' g g' : FlatTorus d → ℂ}
    (hγ2 : MemLp γ 2 (haar d)) (hγ'2 : MemLp γ' 2 (haar d))
    (hγ : ∀ᵐ q ∂haar d, ‖γ q‖ = 1) (hγ' : ∀ᵐ q ∂haar d, ‖γ' q‖ = 1)
    (hg : MemLp g 2 (haar d)) (hg' : MemLp g' 2 (haar d))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ g)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ' g') {b : ℝ}
    (hb : ∀ᵐ q ∂haar d, ((γ q)⁻¹ * g q).im - ((γ' q)⁻¹ * g' q).im = b) :
    ∃ m : ℤ, b = 2 * π * m := by
  by_contra hex
  have hne : ∀ m : ℤ, b ≠ 2 * π * m := fun m hm => hex ⟨m, hm⟩
  have hδ : MemLp (fun q : FlatTorus d => conj (γ' q) * γ q) 2 (haar d) :=
    memLp_mul_of_norm_le_one hγ'2.star.1
      (hγ'.mono fun q hq => by rw [RCLike.norm_conj, hq]) hγ2
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = conj z := by
    intro z hz
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Complex.mul_conj', hz]
    norm_num
  have hae : ∀ᵐ q ∂haar d, conj (γ' q) * g q + conj (g' q) * γ q =
      (Complex.I * b) * (conj (γ' q) * γ q) := by
    filter_upwards [hγ, hγ', hb, ae_eq_I_mul_im_mul hγ2 hγ hg h,
      ae_eq_I_mul_im_mul hγ'2 hγ' hg' h'] with q hq hq' hbq e1 e2
    rw [hinv _ hq, hinv _ hq'] at hbq
    rw [← hbq]
    conv_lhs => rw [e1, e2]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hcoef : ∀ n : Fin d → ℤ, (Complex.I * b) *
      UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => conj (γ' q) * γ q) n =
      (2 * π * Complex.I * n j) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => conj (γ' q) * γ q) n := by
    intro n
    rw [← mFourierCoeff_conj_mul_add_conj_mul hγ2 hγ'2 hg hg' h h' n,
      ← mFourierCoeff_const_mul_haar, mFourierCoeff_eq_integral_haar,
      mFourierCoeff_eq_integral_haar]
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq]
  have hzero := ae_eq_zero_of_mFourierCoeff_twist hδ hne hcoef
  have hfalse : ∀ᵐ q ∂haar d, False := by
    filter_upwards [hzero, hγ, hγ'] with q h0 hq hq'
    have h1 : ‖conj (γ' q) * γ q‖ = 1 := by
      rw [norm_mul, RCLike.norm_conj, hq, hq', one_mul]
    rw [h0] at h1
    simp at h1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero (haar d) hfalse

/-- **Periods of functions of modulus one.**  Let `γ` and `γ'` be functions of Sobolev class
`L²_1` and of modulus one almost everywhere on the flat torus, with weak derivatives `g` and `g'`
along the `j`-th coordinate field.  If the imaginary parts of `γ⁻¹ g` and `γ'⁻¹ g'` differ by a
constant `b` almost everywhere, then `b` is an integral multiple of `2 π`. -/
theorem exists_int_of_memFrameL2Sobolev_of_im_inv_mul_sub_eq_const {j : Fin d}
    {γ γ' g g' : FlatTorus d → ℂ}
    (hγS : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 1 γ)
    (hγ'S : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 1 γ')
    (hγ : ∀ᵐ q ∂haar d, ‖γ q‖ = 1) (hγ' : ∀ᵐ q ∂haar d, ‖γ' q‖ = 1)
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ g)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j γ' g') {b : ℝ}
    (hb : ∀ᵐ q ∂haar d, ((γ q)⁻¹ * g q).im - ((γ' q)⁻¹ * g' q).im = b) :
    ∃ m : ℤ, b = 2 * π * m := by
  have e1 := hγS.memLp
  have e2 := hγ'S.memLp
  have e3 := (hγS.of_isWeakFrameDeriv h).memLp
  have e4 := (hγ'S.of_isWeakFrameDeriv h').memLp
  rw [frameVolume_torusFrame_eq_haar] at e1 e2 e3 e4
  exact exists_int_of_im_inv_mul_sub_eq_const e1 e2 hγ hγ' e3 e4 h h' hb

/-- **Functions of modulus one with vanishing logarithmic derivative.**  On the flat torus a
function `γ` of Sobolev class `L²_1` and of modulus one almost everywhere, such that the
imaginary parts of the `γ⁻¹ gᵢ` vanish almost everywhere, `gᵢ` being weak derivatives of `γ`
along the coordinate fields, is almost everywhere equal to a constant of modulus one. -/
theorem exists_ae_eq_const_of_im_inv_mul_eq_zero {γ : FlatTorus d → ℂ}
    {g : Fin d → FlatTorus d → ℂ}
    (hγS : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) 1 γ)
    (hγ : ∀ᵐ q ∂haar d, ‖γ q‖ = 1)
    (h : ∀ i, IsWeakFrameDeriv isLocalFrameOn_torusFrame i γ (g i))
    (h0 : ∀ᵐ q ∂haar d, ∀ i, ((γ q)⁻¹ * g i q).im = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ γ =ᵐ[haar d] fun _ => z := by
  have e1 := hγS.memLp
  rw [frameVolume_torusFrame_eq_haar] at e1
  have hz : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i γ fun _ => 0 := by
    intro i
    have e3 := (hγS.of_isWeakFrameDeriv (h i)).memLp
    rw [frameVolume_torusFrame_eq_haar] at e3
    refine (h i).congr (ae_eq_refl _) ?_
    rw [frameVolume_torusFrame_eq_haar]
    filter_upwards [hγ, h0, ae_eq_I_mul_im_mul e1 hγ e3 (h i)] with q hq h0q hgq
    have hinv : (γ q)⁻¹ = conj (γ q) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [Complex.mul_conj', hq]
      norm_num
    have h1 := h0q i
    rw [hinv] at h1
    rw [hgq, h1]
    simp
  have hconst := ae_eq_const_of_isWeakFrameDeriv_zero e1 hz
  refine ⟨∫ q, γ q ∂haar d, ?_, hconst⟩
  have hne : (ae (haar d)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨q, hq1, hq2⟩ := (hγ.and hconst).exists
  have hq3 : γ q = ∫ q, γ q ∂haar d := hq2
  rw [← hq3]
  exact hq1

/-- **The product rule for weak derivatives** on the flat torus.  Let `f` and `g` be square
integrable functions with square integrable weak derivatives `df` and `dg` along the `j`-th
coordinate field.  If `f * g` and `df * g + f * dg` are square integrable, then the latter is the
weak derivative of the former. -/
theorem isWeakFrameDeriv_mul {j : Fin d} {f g df dg : FlatTorus d → ℂ}
    (hf : MemLp f 2 (haar d)) (hg : MemLp g 2 (haar d)) (hdf : MemLp df 2 (haar d))
    (hdg : MemLp dg 2 (haar d)) (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j f df)
    (h' : IsWeakFrameDeriv isLocalFrameOn_torusFrame j g dg)
    (hfg : MemLp (fun q => f q * g q) 2 (haar d))
    (hd : MemLp (fun q => df q * g q + f q * dg q) 2 (haar d)) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => f q * g q)
      (fun q => df q * g q + f q * dg q) := by
  refine isWeakFrameDeriv_of_mFourierCoeff hfg hd fun n => ?_
  have hc : IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) j (fun q => conj (f q))
      (fun q => conj (df q)) := h.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfs : MemLp (fun q => conj (f q)) 2 (haar d) := hf.star
  have hdfs : MemLp (fun q => conj (df q)) 2 (haar d) := hdf.star
  have key := mFourierCoeff_conj_mul_add_conj_mul hg hfs hdg hdfs h' hc n
  simp only [Complex.conj_conj] at key
  have e1 : (fun q : FlatTorus d => df q * g q + f q * dg q) =
      fun q : FlatTorus d => f q * dg q + df q * g q := funext fun q => add_comm _ _
  rw [e1]
  exact key

end FlatTorus

end Manifold
