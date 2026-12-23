/-
The Chebyshev polynomial of a simple closed curve passes through every simple closed curve up to
a sign, at every root of unity.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CentralityGeneral

/-!
# Transparency up to a scalar

The chain of `Canon/Lemmas/Skein/ChebyshevFrobenius/CentralityGeneral.lean` moves a band threaded
by a polynomial `P₀` through another band, one crossing at a time, when `P₀(x₁₀)` commutes with
`x₀₁` in the skein algebra of the once-punctured torus.  Here the chain is run when `P₀(x₁₀)`
commutes with `x₀₁` up to a scalar `s`: `P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)`.  Every crossing change then
multiplies the threading by `s`, and for two simple closed curves `γ` and `c` of an oriented
surface, `P₀(γ) c = s ^ n c P₀(γ)` for some `n` (a number of crossings of `γ` and `c`).

For a complex number `A` with `A⁴` a primitive `N`-th root of unity, the Chebyshev polynomial
`T_N` has the property with `s = A ^ (2N)`, a square root of `1`; so `T_N(γ) c = ± c T_N(γ)`.

## Main results

* `Skein.KCF.thread_update_eq_smul_of_isCrossingChange`: the scalar at a crossing change.
* `Skein.KCF.thread_verticalBand_eq_smul_of_isCrossingChart`: the scalar at a crossing of two
  vertical bands.
* `Skein.KCF.exists_aeval_curveClass_mul_eq_smul_of_isLoop`: `P₀(γ) c = s ^ n c P₀(γ)`.
* `QuantumRep.exists_sq_eq_one_aeval_chebyshev_mul`: `T_N(γ) c = ± c T_N(γ)`.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The scalar at a crossing change.**  Let `P₀` be a polynomial such that `P₀(x₁₀)` commutes
with `x₀₁` up to the scalar `s` in the skein algebra of the once-punctured torus:
`P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)`.  Thread `P₀` along the band `i₁`, the polynomial `X` along another
band `i₂`, and arbitrary polynomials along the other bands.  The change of a crossing of the band
`i₁` over the band `i₂` divides the element of the skein module by `s`. -/
theorem thread_update_eq_smul_of_isCrossingChange [T2Space M] (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R] (A : Rˣ) {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass torusOr R A (0, 1) =
      s • (Punctured.slopeClass torusOr R A (0, 1) *
        aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀))
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (h' : IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {P : Fin n → R[X]}
    (hP : P i₂ = X) :
    threadFamily o A (Function.update P i₁ P₀) b = s • threadFamily o A (Function.update P i₁ P₀) b' := by
  obtain ⟨Λ, hΛ, hΛ', -, -⟩ := exists_crossLambda o R A h hne P
  have hupd : Function.update (Function.update P i₁ P₀) i₂ X = Function.update P i₁ P₀ :=
    Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hne), hP])
  have h1 := hΛ P₀ X
  have h2 := hΛ' b' h' P₀ X
  rw [hupd, aeval_X] at h1 h2
  rw [← h1, ← h2, hP₀, map_smul]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The scalar at a crossing of two vertical bands.**  Let `P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the
skein algebra of the once-punctured torus.  Moving the band of `γ`, threaded by `P₀`, from above
the band of `c`, threaded by `X`, to below it at one crossing divides the element of the skein
algebra by `s`. -/
theorem thread_verticalBand_eq_smul_of_isCrossingChart [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    (A : Rˣ) {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass torusOr R A (0, 1) =
      s • (Punctured.slopeClass torusOr R A (0, 1) *
        aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {h h' g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hhp' : Function.Periodic h' 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|)
    (hsep' : ∀ t t', γ t = c t' → 2 * r < |h' t - g t'|)
    (hoff : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → h' t = h t)
    (hover : g t₁ < h t₀) (hunder : h' t₀ < g t₁) :
    threadFamily (thickenedOrientation o) A ![P₀, X] ![verticalBand γ h r, verticalBand c g r] =
      s • threadFamily (thickenedOrientation o) A ![P₀, X]
        ![verticalBand γ h' r, verticalBand c g r] := by
  obtain ⟨b, b', φ, s₁, c₁, e₁, s₂, c₂, e₂, hcr, hch, e, e'⟩ :=
    exists_isCrossingChange_of_isCrossingChart (R := R) hE o A hγ hc hψ hr hh hh' hg hhp hhp' hgp
      hsep hsep' hoff hover hunder
  rw [← e, ← e']
  have key := thread_update_eq_smul_of_isCrossingChange (thickenedOrientation o) A hP₀
    hcr (by decide) hch (P := ![P₀, X]) rfl
  have hupd : Function.update ![P₀, X] 0 P₀ = ![P₀, X] := Function.update_eq_self_iff.2 rfl
  rwa [hupd] at key

variable (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (A : Rˣ)

/-- **Transparency up to a scalar for parametrised simple closed curves.**  Let
`P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the skein algebra of the once-punctured torus.  For two
parametrised simple closed curves `γ` and `c` of an oriented surface, there is a natural number
`n` such that `P₀(γ) c = s ^ n c P₀(γ)` in the skein algebra of the surface. -/
theorem exists_aeval_curveClass_mul_eq_smul_of_isLoop [T2Space S] (hE : Module.finrank ℝ E = 2)
    {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass torusOr R A (0, 1) =
      s • (Punctured.slopeClass torusOr R A (0, 1) *
        aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) :
    ∃ n : ℕ, aeval (curveClass o R A (range γ)) P₀ * curveClass o R A (range c) =
      s ^ n • (curveClass o R A (range c) * aeval (curveClass o R A (range γ)) P₀) := by
  obtain ⟨τ, hτ, hτ0⟩ := exists_isBandFamily_of_isLoop hE o hγ
  obtain ⟨v, hv, htr⟩ := exists_level_isTransverseAt hE hτ hc
  obtain ⟨hl, hcl⟩ := isLoop_level_and_curveClass_eq hτ hv.le o R A
  obtain ⟨n, ψ, t₀, t₁, a, hsys⟩ := exists_isCrossingSystem hE hl hc htr
  have key : aeval (curveClass o R A (range fun t => τ (t, v))) P₀ * curveClass o R A (range c) =
      s ^ n • (curveClass o R A (range c) *
        aeval (curveClass o R A (range fun t => τ (t, v))) P₀) :=
    aeval_curveClass_mul_eq_smul_of_isCrossingSystem o A hl hc hsys P₀ s
      fun j _ _ hh hh' hhp hhp' habs habs' hoff h1 h1' =>
        thread_verticalBand_eq_smul_of_isCrossingChart hE o A hP₀ hl hc (hsys.chart j)
          (by norm_num) hh hh' contDiff_const hhp hhp' (fun _ => rfl)
          (fun t t' e => by rw [sub_zero, habs t t' e]; norm_num)
          (fun t t' e => by rw [sub_zero, habs' t t' e]; norm_num) hoff
          (by rw [h1]; norm_num) (by rw [h1']; norm_num)
  have e : (range fun t => τ (t, 0)) = range γ := congrArg range (funext hτ0)
  refine ⟨n, ?_⟩
  rwa [hcl, e] at key

end Surface

end Skein.KCF

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The Chebyshev polynomial of a simple closed curve passes through every simple closed curve
up to a sign.**  Let `A` be a nonzero complex number with `A⁴` a primitive `N`-th root of unity,
`N ≥ 1`.  For two parametrised simple closed curves `γ` and `c` of an oriented surface there is a
square root `s` of `1` such that `T_N(γ) c = s c T_N(γ)` in the skein algebra of the surface at
`A`, where `T_N` is the Chebyshev polynomial with `T_N(x + x⁻¹) = x ^ N + x⁻¹ ^ N`. -/
theorem exists_sq_eq_one_aeval_chebyshev_mul (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) {γ c : ℝ → S} (hγ : Skein.KCF.IsLoop I γ)
    (hc : Skein.KCF.IsLoop I c) :
    ∃ s : ℂ, s ^ 2 = 1 ∧
      aeval (Skein.curveClass o ℂ A (range γ)) (Chebyshev.C ℂ N) *
          Skein.curveClass o ℂ A (range c) =
        s • (Skein.curveClass o ℂ A (range c) *
          aeval (Skein.curveClass o ℂ A (range γ)) (Chebyshev.C ℂ N)) := by
  have hp := Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
    Surface.puncturedTorus
  have hs := (Skein.Punctured.chebyshev_slopeClass_mul_comm (o' := Skein.KCF.torusOr) hp A hN hξ
    (u := (1, 0)) (v := (0, 1)) (by norm_num)).1
  obtain ⟨n, hn⟩ := Skein.KCF.exists_aeval_curveClass_mul_eq_smul_of_isLoop o A hE hs hγ hc
  refine ⟨((A : ℂ) ^ (2 * N)) ^ n, ?_, hn⟩
  have h1 : ((A : ℂ) ^ 4) ^ N = 1 := hξ.pow_eq_one
  calc (((A : ℂ) ^ (2 * N)) ^ n) ^ 2 = (((A : ℂ) ^ 4) ^ N) ^ n := by ring
    _ = 1 := by rw [h1, one_pow]

end QuantumRep
