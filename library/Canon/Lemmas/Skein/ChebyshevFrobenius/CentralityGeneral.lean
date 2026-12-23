/-
Transparency of a threaded curve at every root of unity.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence

/-!
# Transparency from the once-punctured torus, and central elements at every root of unity

The chain of `Canon/Lemmas/Skein/ChebyshevFrobenius/Centrality.lean` moves a band threaded by the
Chebyshev polynomial `T_N` through another band, one crossing at a time, and at each crossing
the only input is that `T_N(x₁₀)` commutes with `x₀₁` in the skein algebra of the once-punctured
torus.  Here the chain is run for an arbitrary polynomial `P` with that property, over an
arbitrary commutative ring: if `P(x₁₀)` commutes with `x₀₁` in the skein algebra of the
once-punctured torus, then `P` of the class of a simple closed curve of an oriented surface
commutes with the class of every simple closed curve, and so is central when the surface has no
boundary.

For a complex number `ξ` with `ξ⁴` a primitive `N`-th root of unity, `T_N(x₁₀) x₀₁ = ξ^(2N) x₀₁
T_N(x₁₀)` and `ξ^(2N) = ±1`, so that the square of `T_N` has the property: at EVERY complex root
of unity, the element `T_N(γ)²` is central in the skein algebra of a surface without boundary,
for every simple closed curve `γ`.

## Main results

* `Skein.KCF.commute_aeval_curveClass_of_commute_slopeClass`: transparency of a polynomial that
  is transparent in the once-punctured torus.
* `Skein.KCF.aeval_curveClass_mem_center_of_commute_slopeClass`: the resulting central elements.
* `Skein.KCF.commute_chebyshev_sq_slopeClass`: `T_N(x₁₀)²` commutes with `x₀₁`.
* `Skein.KCF.aeval_chebyshev_sq_curveClass_mem_center`: `T_N(γ)²` is central.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Transparency at a crossing change.**  Let `P₀` be a polynomial such that `P₀(x₁₀)` commutes
with `x₀₁` in the skein algebra of the once-punctured torus.  Threading `P₀` along the band `i₁`
and arbitrary polynomials along the other bands gives the same element of the skein module
before and after the change of a crossing of the band `i₁` over another band `i₂`. -/
theorem thread_update_eq_of_isCrossingChange_of_commute [T2Space M] (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R] (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass torusOr R A (0, 1)))
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (h' : IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (P : Fin n → R[X]) :
    threadFamily o A (Function.update P i₁ P₀) b = threadFamily o A (Function.update P i₁ P₀) b' := by
  obtain ⟨Λ, hΛ, hΛ', -, -⟩ := exists_crossLambda o R A h hne P
  have hcomm : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (aeval (Punctured.slopeClass torusOr R A (0, 1)) (P i₂)) := by
    induction P i₂ using Polynomial.induction_on' with
    | add p q hp hq => simpa using hp.add_right hq
    | monomial k r =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right r _).mul_right (hP₀.pow_right k)
  have hupd : Function.update (Function.update P i₁ P₀) i₂ (P i₂) = Function.update P i₁ P₀ :=
    Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hne)])
  have h1 := hΛ P₀ (P i₂)
  have h2 := hΛ' b' h' P₀ (P i₂)
  rw [hupd] at h1 h2
  rw [← h1, ← h2, hcomm.eq]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Transparency at a crossing of two vertical bands.**  Let `P₀(x₁₀)` commute with `x₀₁` in the
skein algebra of the once-punctured torus.  Moving the band of `γ`, threaded by `P₀`, from above
the band of `c` to below it at one crossing does not change the element of the skein algebra. -/
theorem thread_verticalBand_eq_of_isCrossingChart_of_commute [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass torusOr R A (0, 1))) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {h h' g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hhp' : Function.Periodic h' 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|)
    (hsep' : ∀ t t', γ t = c t' → 2 * r < |h' t - g t'|)
    (hoff : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → h' t = h t)
    (hover : g t₁ < h t₀) (hunder : h' t₀ < g t₁) (Q : R[X]) :
    threadFamily (thickenedOrientation o) A ![P₀, Q] ![verticalBand γ h r, verticalBand c g r] =
      threadFamily (thickenedOrientation o) A ![P₀, Q] ![verticalBand γ h' r, verticalBand c g r] := by
  obtain ⟨b, b', φ, s₁, c₁, e₁, s₂, c₂, e₂, hcr, hch, e, e'⟩ :=
    exists_isCrossingChange_of_isCrossingChart (R := R) hE o A hγ hc hψ hr hh hh' hg hhp hhp' hgp
      hsep hsep' hoff hover hunder
  rw [← e, ← e']
  have key := thread_update_eq_of_isCrossingChange_of_commute (thickenedOrientation o) A hP₀
    hcr (by decide) hch ![P₀, Q]
  have hupd : Function.update ![P₀, Q] 0 P₀ = ![P₀, Q] := Function.update_eq_self_iff.2 rfl
  rwa [hupd] at key

/-- **Transparency for parametrised simple closed curves.**  Let `P₀(x₁₀)` commute with `x₀₁` in
the skein algebra of the once-punctured torus.  For two parametrised simple closed curves of an
oriented surface, `P₀` of the class of the first commutes with the class of the second. -/
theorem commute_aeval_curveClass_of_isLoop_of_commute [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass torusOr R A (0, 1))) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) :
    Commute (aeval (curveClass o R A (range γ)) P₀) (curveClass o R A (range c)) := by
  obtain ⟨τ, hτ, hτ0⟩ := exists_isBandFamily_of_isLoop hE o hγ
  obtain ⟨v, hv, htr⟩ := exists_level_isTransverseAt hE hτ hc
  obtain ⟨hl, hcl⟩ := isLoop_level_and_curveClass_eq hτ hv.le o R A
  obtain ⟨n, ψ, t₀, t₁, a, hsys⟩ := exists_isCrossingSystem hE hl hc htr
  have key : Commute (aeval (curveClass o R A (range fun t => τ (t, v))) P₀)
      (curveClass o R A (range c)) :=
    commute_aeval_curveClass_of_isCrossingSystem o A hl hc hsys P₀
      fun j _ _ hh hh' hhp hhp' habs habs' hoff h1 h1' =>
        thread_verticalBand_eq_of_isCrossingChart_of_commute hE o A hP₀ hl hc (hsys.chart j)
          (by norm_num) hh hh' contDiff_const hhp hhp' (fun _ => rfl)
          (fun t t' e => by rw [sub_zero, habs t t' e]; norm_num)
          (fun t t' e => by rw [sub_zero, habs' t t' e]; norm_num) hoff
          (by rw [h1]; norm_num) (by rw [h1']; norm_num) X
  have e : (range fun t => τ (t, 0)) = range γ := congrArg range (funext hτ0)
  rwa [hcl, e] at key

/-- **Transparency from the once-punctured torus.**  Let `P₀` be a polynomial over a commutative
ring such that `P₀(x₁₀)` commutes with `x₀₁` in the skein algebra of the once-punctured torus,
`x_w` the class of the curve of slope `w`.  Then for two smooth embedded circles in the interior
of an oriented surface, `P₀` of the class of the first commutes with the class of the second. -/
theorem commute_aeval_curveClass_of_commute_slopeClass [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass torusOr R A (0, 1)))
    (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    (hint' : ∀ z, I.IsInteriorPoint (γ' z)) :
    Commute (aeval (curveClass o R A (Set.range γ)) P₀) (curveClass o R A (Set.range γ')) := by
  obtain ⟨h1, e1⟩ := isLoop_comp_exp γ hinj hsm himm hint
  obtain ⟨h2, e2⟩ := isLoop_comp_exp γ' hinj' hsm' himm' hint'
  have key := commute_aeval_curveClass_of_isLoop_of_commute hE o A hP₀ h1 h2
  rwa [e1, e2] at key

/-- **Central elements from the once-punctured torus.**  Let `P₀(x₁₀)` commute with `x₀₁` in the
skein algebra of the once-punctured torus.  Then for every simple closed curve `γ` of an oriented
surface without boundary, the element `P₀(γ)` is central in the skein algebra of the surface. -/
theorem aeval_curveClass_mem_center_of_commute_slopeClass [T2Space S] [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    (A : Rˣ) {P₀ : R[X]}
    (hP₀ : Commute (aeval (Punctured.slopeClass torusOr R A (1, 0)) P₀)
      (Punctured.slopeClass torusOr R A (0, 1)))
    (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    aeval (curveClass o R A (Set.range γ)) P₀ ∈
      Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  have hy : y ∈ Algebra.adjoin R {x : SkeinModule (thickenedOrientation o) R A |
      ∃ γ : C(Circle, S), Function.Injective γ ∧
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
        x = curveClass o R A (Set.range γ)} := by
    rw [adjoin_curveClass_eq_top hE o R A]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨γ', hinj', hsm', himm', rfl⟩ := hy
    exact (commute_aeval_curveClass_of_commute_slopeClass hE o A hP₀ γ γ' hinj hsm himm
      (fun z => BoundarylessManifold.isInteriorPoint) hinj' hsm' himm'
      fun z => BoundarylessManifold.isInteriorPoint).symm.eq
  | algebraMap r => exact Algebra.commutes r _
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

/-- **The square of `T_N` is transparent in the once-punctured torus.**  For a nonzero complex
number `ξ` with `ξ⁴` a primitive `N`-th root of unity, the element `T_N(x₁₀)²` commutes with
`x₀₁` in the skein algebra of the once-punctured torus: `T_N(x₁₀)` commutes with `x₀₁` up to the
sign `ξ^(2N)`. -/
theorem commute_chebyshev_sq_slopeClass (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    Commute (aeval (Punctured.slopeClass torusOr ℂ ξ (1, 0)) (Chebyshev.C ℂ N ^ 2))
      (Punctured.slopeClass torusOr ℂ ξ (0, 1)) := by
  have hp := Manifold.Orientation.restrictOpens_preserves Surface.torusOrientation
    Surface.puncturedTorus
  have hc := (Punctured.chebyshev_slopeClass_mul_comm (o' := torusOr) hp ξ hN hξ
    (u := (1, 0)) (v := (0, 1)) (by norm_num)).1
  have hsq : ((ξ : ℂ) ^ (2 * N)) * ((ξ : ℂ) ^ (2 * N)) = 1 := by
    have h1 : ((ξ : ℂ) ^ 4) ^ N = 1 := hξ.pow_eq_one
    calc ((ξ : ℂ) ^ (2 * N)) * ((ξ : ℂ) ^ (2 * N)) = ((ξ : ℂ) ^ 4) ^ N := by ring
      _ = 1 := h1
  set t := aeval (Punctured.slopeClass torusOr ℂ ξ (1, 0)) (Chebyshev.C ℂ N) with ht
  set x := Punctured.slopeClass torusOr ℂ ξ (0, 1) with hx
  change aeval (Punctured.slopeClass torusOr ℂ ξ (1, 0)) (Chebyshev.C ℂ N ^ 2) * x =
    x * aeval (Punctured.slopeClass torusOr ℂ ξ (1, 0)) (Chebyshev.C ℂ N ^ 2)
  rw [map_pow, ← ht, pow_two, mul_assoc, hc, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc,
    smul_smul, hsq, one_smul, mul_assoc]

/-- **Central elements at every root of unity.**  Let `ξ` be a nonzero complex number with `ξ⁴` a
primitive `N`-th root of unity.  For every simple closed curve `γ` of an oriented surface without
boundary, the square `T_N(γ)²` of the Chebyshev polynomial `T_N` of the class of `γ` is central
in the skein algebra of the surface at `ξ`. -/
theorem aeval_chebyshev_sq_curveClass_mem_center [T2Space S] [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    aeval (curveClass o ℂ ξ (Set.range γ)) (Chebyshev.C ℂ N ^ 2) ∈
      Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ξ) :=
  aeval_curveClass_mem_center_of_commute_slopeClass hE o ξ
    (commute_chebyshev_sq_slopeClass ξ hN hξ) γ hinj hsm himm

end Surface

end Skein.KCF
