import Canon.NumberTheory.Automorphic.JacquetLanglands.Quaternion
import Canon.NumberTheory.Automorphic.JacquetLanglands.LocalZeta
import Canon.NumberTheory.ClassFieldTheory.WeilGroup.Representation

open MeasureTheory
open scoped NNReal

noncomputable section

namespace QuaternionAlgebra

variable (F M L : Type*) [Field F] [Ring M] [Algebra F M] [Field L] [Algebra F L]

open Classical in
/-- The local sign `h_v`: `1` when `M'_v = F_v ⊗ M'` is split (`G'_v ≅ GL(2, F_v)`), `-1` when
it is a division algebra.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 241, prose.
Catalogue: nt-not-local-sign-hv-distinguishing-split-and-ramified-places-of-a. -/
def localSign : ℤˣ :=
  if IsSplitAt F M L then 1 else -1

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring M]

section Zeta

variable [MeasurableSpace Aˣ] (μ : Measure Aˣ) (normν : Aˣ →* ℝ≥0) (Φ : A → ℂ)

/-- The zeta integral `Z(α^{s+1/2}, Φ, F) = ∫_{G'_A} Φ(g) F(g) |ν(g)|^{s+1/2} d×g` (`A = M'_A`,
`d×g = μ`); with `A = M'_v` and `F = ⟨π_v(·)u_v, ũ_v⟩` it is the local
`Z(α^{s+1/2}⊗π_v, Φ_v, u_v, ũ_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 242.
Catalogue: nt-con-global-zeta-integral-z-f-s-1-2-f-for-a-matrix-coefficient-fu. -/
def zetaIntegral (f : Aˣ → ℂ) (s : ℂ) : ℂ :=
  ∫ g, Φ g * f g * ((normν g : ℝ) : ℂ) ^ (s + 1 / 2) ∂μ

/-- `Z(α^{s+1/2}, Φ, F̃)`, `F̃(g) = F(g⁻¹)` (a matrix coefficient of `π̃` when `F` is one of `π`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §14, unnumbered, p. 242.
Catalogue: nt-con-global-zeta-integral-z-f-s-1-2-f-for-a-matrix-coefficient-fu. -/
def zetaIntegralInv (f : Aˣ → ℂ) (s : ℂ) : ℂ :=
  zetaIntegral μ normν Φ (fun g => f g⁻¹) s

/-- `Ξ(s, Φ_v, u_v, ũ_v) = Z(α^{s+1/2}⊗π_v, Φ_v, u_v, ũ_v) / L(s, π_v)` (`A = M'_v`, `L` an input).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 243, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-not-normalised-local-zeta-factor-s-v-uv-v. -/
def normalisedLocalZeta {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Representation ℂ Aˣ V → ℂ → ℂ) (π : Representation ℂ Aˣ V) (u : V)
    (ũ : Module.Dual ℂ V) (s : ℂ) : ℂ :=
  zetaIntegral μ normν Φ (fun g => ũ (π g u)) s / L π s

end Zeta

section Theta

variable (C : Subgroup Rˣ) [MeasurableSpace (Rˣ ⧸ C)] (da : Measure (Rˣ ⧸ C))
  (content : Rˣ →* ℝ≥0) (j : M →+* A) (η : Rˣ →* ℂˣ) (Φ : A → ℂ)

/-- The cut-off theta series
`θ_w(s, Φ) = ∫_{F^×\I} Σ_{ξ ∈ M', ξ ≠ 0} Φ(ξa) η(a)|a|^{2s+1} w(|a|) d×a`;
`θ_i = θ_{F_i}` for the partition of unity `F₀ + F₁ = 1` on the positive reals.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 244, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
def thetaSeriesWeighted (w : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t, (∑' ξ : {ξ : M // ξ ≠ 0}, Φ (j ξ * algebraMap R A (Quotient.out t : Rˣ))) *
    η (Quotient.out t) * ((content (Quotient.out t) : ℝ) : ℂ) ^ (2 * s + 1) *
    (w (content (Quotient.out t)) : ℂ) ∂da

/-- The theta series `θ(s, Φ) = ∫_{F^×\I} Σ_{ξ ∈ M', ξ ≠ 0} Φ(ξa) η(a)|a|^{2s+1} d×a`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 244, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
def thetaSeries (s : ℂ) : ℂ :=
  thetaSeriesWeighted C da content j η Φ (fun _ => 1) s

/-- `θ̃(s, Φ)`: the theta series with `η⁻¹` in place of `η`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 244, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-con-theta-series-tate-hecke-zeta-function-proof-via-poisson-summ. -/
def thetaSeriesInv (s : ℂ) : ℂ :=
  thetaSeries C da content j η⁻¹ Φ s

variable (normν : Aˣ →* ℝ≥0)

/-- The kernel `K_Φ(h₁, h₂, s) = |ν(h₁)|^{-s-1/2}|ν(h₂)|^{s+1/2}
∫_{F^×\I} Σ_{ξ ∈ G'_F} Φ(h₁⁻¹ξah₂) η(a)|a|^{2s+1} d×a` (`G'_F = M'^×`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 244, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-con-automorphic-kernels-k-h1-h2-s-and-k-h1-h2-s-unfolding-the-qu. -/
def automorphicKernel (h₁ h₂ : Aˣ) (s : ℂ) : ℂ :=
  ((normν h₁ : ℝ) : ℂ) ^ (-s - 1 / 2) * ((normν h₂ : ℝ) : ℂ) ^ (s + 1 / 2) *
    ∫ t, (∑' ξ : Mˣ, Φ (↑h₁⁻¹ * j ξ * algebraMap R A (Quotient.out t : Rˣ) * ↑h₂)) *
      η (Quotient.out t) * ((content (Quotient.out t) : ℝ) : ℂ) ^ (2 * s + 1) ∂da

/-- `K̃_Φ(h₁, h₂, s)`: the kernel `K_Φ` with `η⁻¹` in place of `η`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 244, prose, within the proof of
Lemma 14.2.1.
Catalogue: nt-con-automorphic-kernels-k-h1-h2-s-and-k-h1-h2-s-unfolding-the-qu. -/
def automorphicKernelInv (h₁ h₂ : Aˣ) (s : ℂ) : ℂ :=
  automorphicKernel C da content j η⁻¹ Φ normν h₁ h₂ s

end Theta

end QuaternionAlgebra

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The translate `hΦg : x ↦ Φ(g x h)` of `Φ` on `M(n, R)` by `g, h ∈ GL(n, R)` (source: `n = 2`,
`R = F` local).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-not-notation-h-g-for-the-translate-x-gxh. -/
def translate (Φ : Matrix n n R → ℂ) (h g : GL n R) : Matrix n n R → ℂ :=
  fun x => Φ ((g : Matrix n n R) * x * (h : Matrix n n R))

variable {F : Type*} [Field F] [MeasurableSpace F]

/-- Godement's partial integral `φ_Φ(a₁, a₂) = ∫_F Φ((a₁ x; 0 a₂)) dx` (`dx` self-dual for `ψ` in
the source); `Φ ↦ φ_Φ` is Godement's map `S(M(2, F)) → S(F²)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-con-the-partial-integral-a1-a2-attached-to-in-s-a-and-the-godeme. -/
def godementPartialIntegral (dx : Measure F) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (a : F × F) :
    ℂ :=
  ∫ x, Φ !![a.1, x; 0, a.2] ∂dx

variable [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F] [MeasurableSpace Fˣ]
  (dx : Measure F) (da : Measure Fˣ) (K : Subgroup (GL (Fin 2) F))

/-- The kernel `K_Φ(h, g, s) = K_{gΦh⁻¹}(e, e, s)` on `K × K`, where
`K_Φ(e, e, s) = Z(μ₁α^s, μ₂α^s, φ_Φ) = ∬ φ_Φ(a₁, a₂) μ₁(a₁)|a₁|^s μ₂(a₂)|a₂|^s d×a₁ d×a₂`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-con-the-kernels-k-h-g-s-and-k-h-g-s-on-k-k. -/
def principalSeriesKernel (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (h g : K)
    (s : ℂ) : ℂ :=
  ∫ a₁, ∫ a₂, godementPartialIntegral dx (translate Φ (g : GL (Fin 2) F) (h : GL (Fin 2) F)⁻¹)
    ((a₁ : F), (a₂ : F)) * μ₁ a₁ * ((distribHaarChar F a₁ : ℝ) : ℂ) ^ s * μ₂ a₂ *
      ((distribHaarChar F a₂ : ℝ) : ℂ) ^ s ∂da ∂da

/-- `K̃_Φ(h, g, s) = K̃_{gΦh⁻¹}(e, e, s)`, with `K̃_Φ(e, e, s) = Z(μ₁⁻¹α^s, μ₂⁻¹α^s, φ_Φ)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 227, prose.
Catalogue: nt-con-the-kernels-k-h-g-s-and-k-h-g-s-on-k-k. -/
def principalSeriesKernelInv (μ₁ μ₂ : Fˣ →* ℂˣ) (Φ : Matrix (Fin 2) (Fin 2) F → ℂ) (h g : K)
    (s : ℂ) : ℂ :=
  principalSeriesKernel dx da K μ₁⁻¹ μ₂⁻¹ Φ h g s

end Matrix.GeneralLinearGroup
