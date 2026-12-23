/-
Transparency up to a scalar: a threaded curve passes through a transverse curve up to a power of
the scalar of the once-punctured torus.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CentralityGeneral

/-!
# Transparency up to a scalar

Let `P₀` be a polynomial such that `P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the skein algebra of the
once-punctured torus, `x_w` the class of the curve of slope `w`.  The chain of
`Canon/Lemmas/Skein/ChebyshevFrobenius/CrossingChain.lean` then gives, for two simple closed curves
`γ` and `c` of an oriented surface which are transverse wherever they meet,
`P₀(γ) c = s ^ n c P₀(γ)`, where `n` is the number of their common points.

For a complex number `ξ` with `ξ⁴` a primitive `N`-th root of unity the Chebyshev polynomial `T_N`
has this property with `s = ξ ^ (2N)`, a square root of `1`: the element `T_N(γ)` commutes with
the class of `c` up to the sign `ξ ^ (2N)` taken once for every common point.

## Main results

* `Skein.KCF.thread_update_eq_smul_of_isCrossingChange`: the scalar at a crossing change.
* `Skein.KCF.IsCrossingSystem.ncard_inter`: the crossings of a crossing system are the common
  points of the two curves.
* `Skein.KCF.aeval_curveClass_mul_curveClass_of_isTransverseAt`: `P₀(γ) c = s ^ n c P₀(γ)`.
* `Skein.KCF.aeval_chebyshev_curveClass_mul_curveClass`: `T_N(γ) c = ξ ^ (2N n) c T_N(γ)`.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The scalar at a crossing change.**  Let `P₀` be a polynomial with
`P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the skein algebra of the once-punctured torus.  Thread `P₀` along
the band `i₁`, the variable `X` along another band `i₂` and arbitrary polynomials along the other
bands: the change of a crossing of the band `i₁` over the band `i₂` divides the element of the
skein module by `s`. -/
theorem thread_update_eq_smul_of_isCrossingChange [T2Space M] (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R] (A : Rˣ) {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass torusOr R A (0, 1) =
      s • (Punctured.slopeClass torusOr R A (0, 1) *
        aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀))
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (h' : IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (P : Fin n → R[X])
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

section Crossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The crossings of a crossing system of two simple closed curves are their common points: the
number of crossings is the number of points in which the two curves meet. -/
theorem IsCrossingSystem.ncard_inter {γ c : ℝ → S} (hγ : IsLoop I γ) {n : ℕ}
    {ψ : Fin n → ℝ × ℝ → S} {t₀ t₁ a : Fin n → ℝ} (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) :
    (range γ ∩ range c).ncard = n := by
  have hrange : range γ ∩ range c = (fun j => γ (t₀ j)) '' univ := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, t', ht'⟩
      obtain ⟨j, k, hk⟩ := hψ.exists_eq t t' ht'.symm
      refine ⟨j, mem_univ j, ?_⟩
      rw [hk]
      simpa using (hγ.periodic.int_mul k (t₀ j)).symm
    · rintro ⟨j, -, rfl⟩
      exact ⟨mem_range_self _, t₁ j, ((hψ.chart j).left_eq_right).symm⟩
  have hinj : Function.Injective fun j => γ (t₀ j) := by
    intro i j hij
    obtain ⟨k, hk⟩ := hγ.eq_add_int _ _ hij
    exact (hψ.injective j i k hk).symm
  rw [hrange, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

end Crossings

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The scalar at a crossing of two vertical bands.**  Let `P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the
skein algebra of the once-punctured torus.  Moving the band of `γ`, threaded by `P₀`, from above
the band of `c` to below it at one crossing divides the element of the skein algebra by `s`. -/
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
    hcr (by decide) hch ![P₀, X] rfl
  have hupd : Function.update ![P₀, (X : R[X])] 0 P₀ = ![P₀, X] :=
    Function.update_eq_self_iff.2 rfl
  rwa [hupd] at key

/-- **Transparency up to a scalar.**  Let `P₀` be a polynomial over a commutative ring with
`P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the skein algebra of the once-punctured torus, `x_w` the class of
the curve of slope `w`.  For two parametrised simple closed curves `γ` and `c` of an oriented
surface which are transverse wherever they meet, `P₀(γ) c = s ^ n c P₀(γ)` in the skein algebra,
where `n` is the number of common points of the two curves. -/
theorem aeval_curveClass_mul_curveClass_of_isTransverseAt [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    (A : Rˣ) {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass torusOr R A (0, 1) =
      s • (Punctured.slopeClass torusOr R A (0, 1) *
        aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c)
    (htr : ∀ t t', γ t = c t' → IsTransverseAt I γ c t t') :
    aeval (curveClass o R A (range γ)) P₀ * curveClass o R A (range c) =
      s ^ (range γ ∩ range c).ncard •
        (curveClass o R A (range c) * aeval (curveClass o R A (range γ)) P₀) := by
  obtain ⟨n, ψ, t₀, t₁, a, hsys⟩ := exists_isCrossingSystem hE hγ hc htr
  rw [hsys.ncard_inter hγ]
  exact aeval_curveClass_mul_eq_smul_of_isCrossingSystem o A hγ hc hsys P₀ s
    fun j h h' hh hh' hhp hhp' habs habs' hoff h1 h1' =>
      thread_verticalBand_eq_smul_of_isCrossingChart hE o A hP₀ hγ hc (hsys.chart j)
        (by norm_num) hh hh' contDiff_const hhp hhp' (fun _ => rfl)
        (fun t t' e => by rw [sub_zero, habs t t' e]; norm_num)
        (fun t t' e => by rw [sub_zero, habs' t t' e]; norm_num) hoff
        (by rw [h1]; norm_num) (by rw [h1']; norm_num)

/-- **A Chebyshev-threaded curve passes through a transverse curve up to a sign.**  Let `ξ` be a
nonzero complex number with `ξ⁴` a primitive `N`-th root of unity, `N ≥ 1`.  For two parametrised
simple closed curves `γ` and `c` of an oriented surface which are transverse wherever they meet,
`T_N(γ) c = ξ ^ (2N n) c T_N(γ)` in the skein algebra at `ξ`, where `n` is the number of common
points of the two curves; here `ξ ^ (2N)` is a square root of `1`. -/
theorem aeval_chebyshev_curveClass_mul_curveClass [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {γ c : ℝ → S} (hγ : IsLoop I γ) (hc : IsLoop I c)
    (htr : ∀ t t', γ t = c t' → IsTransverseAt I γ c t t') :
    aeval (curveClass o ℂ ξ (range γ)) (Chebyshev.C ℂ N) * curveClass o ℂ ξ (range c) =
      ((ξ : ℂ) ^ (2 * N)) ^ (range γ ∩ range c).ncard •
        (curveClass o ℂ ξ (range c) * aeval (curveClass o ℂ ξ (range γ)) (Chebyshev.C ℂ N)) :=
  aeval_curveClass_mul_curveClass_of_isTransverseAt hE o ξ
    (Punctured.chebyshev_slopeClass_mul_comm (o' := torusOr)
      (Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
        Surface.puncturedTorus) ξ hN hξ (u := (1, 0)) (v := (0, 1)) (by norm_num)).1 hγ hc htr

end Surface

end Skein.KCF
