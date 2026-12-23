import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransparency
import Canon.Lemmas.Skein.ChebyshevFrobenius.LoopAnnulus
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverse
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingChain
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingSystem
import Canon.Lemmas.Skein.ChebyshevFrobenius.FlatCrossingShape
import Canon.Lemmas.Skein.ChebyshevFrobenius.Transparency
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Transparency of the threaded curves

At a root of unity `ξ` with `ξ⁴` of order `N` and `ξ ^ (2 N) = 1`, the Chebyshev polynomial
`T_N` of the class of a simple closed curve of an oriented surface commutes with the class of
every other simple closed curve (`Skein.KCF.commute_aeval_chebyshev_curveClass`).

The proof puts the second curve across a thin band around the first
(`exists_level_isTransverseAt`), so that the two curves meet in finitely many transverse
crossings with product charts (`exists_isCrossingSystem`); the vertical bands over the two
curves are then exchanged one crossing at a time (`commute_aeval_curveClass_of_isCrossingSystem`)
and each exchange is the transparency of `T_N` at one crossing in a ball
(`thread_update_chebyshev_eq_of_isCrossingChange`).
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Transparency at a crossing of two vertical bands.**  Moving the band of `γ`, threaded by
the Chebyshev polynomial `T_N`, from above the band of `c` to below it at one crossing does not
change the element of the skein algebra. -/
theorem thread_verticalBand_eq_of_isCrossingChart [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}
    (hψ : IsCrossingChart I γ c ψ t₀ t₁ a) {h h' g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hhp' : Function.Periodic h' 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|)
    (hsep' : ∀ t t', γ t = c t' → 2 * r < |h' t - g t'|)
    (hoff : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → h' t = h t)
    (hover : g t₁ < h t₀) (hunder : h' t₀ < g t₁) (Q : ℂ[X]) :
    threadFamily (thickenedOrientation o) ξ ![Chebyshev.C ℂ N, Q]
        ![verticalBand γ h r, verticalBand c g r] =
      threadFamily (thickenedOrientation o) ξ ![Chebyshev.C ℂ N, Q]
        ![verticalBand γ h' r, verticalBand c g r] := by
  obtain ⟨b, b', φ, s₁, c₁, e₁, s₂, c₂, e₂, hcr, hch, e, e'⟩ :=
    exists_isCrossingChange_of_isCrossingChart hE o ξ hγ hc hψ hr hh hh' hg hhp hhp' hgp hsep
      hsep' hoff hover hunder
  rw [← e, ← e']
  have key := thread_update_chebyshev_eq_of_isCrossingChange (thickenedOrientation o) ξ hN hξ h2N
    hcr (by decide) hch ![Chebyshev.C ℂ N, Q]
  have hupd : Function.update ![Chebyshev.C ℂ N, Q] 0 (Chebyshev.C ℂ N) =
      ![Chebyshev.C ℂ N, Q] := Function.update_eq_self_iff.2 rfl
  rwa [hupd] at key

/-- **Transparency along a crossing system.**  For two simple closed curves with a crossing
system, the Chebyshev polynomial `T_N` of the class of `γ` commutes with the class of `c`. -/
theorem commute_aeval_chebyshev_of_isCrossingSystem [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) {n : ℕ} {ψ : Fin n → ℝ × ℝ → S} {t₀ t₁ a : Fin n → ℝ}
    (hψ : IsCrossingSystem I γ c ψ t₀ t₁ a) :
    Commute (aeval (curveClass o ℂ ξ (range γ)) (Chebyshev.C ℂ N)) (curveClass o ℂ ξ (range c)) :=
  commute_aeval_curveClass_of_isCrossingSystem o ξ hγ hc hψ _
    fun j _ _ hh hh' hhp hhp' habs habs' hoff h1 h1' =>
      thread_verticalBand_eq_of_isCrossingChart hE o ξ hN hξ h2N hγ hc (hψ.chart j)
        (by norm_num) hh hh' contDiff_const hhp hhp' (fun _ => rfl)
        (fun t t' e => by rw [sub_zero, habs t t' e]; norm_num)
        (fun t t' e => by rw [sub_zero, habs' t t' e]; norm_num) hoff
        (by rw [h1]; norm_num) (by rw [h1']; norm_num) X

/-- **Transparency for simple closed curves.**  For two parametrised simple closed curves of an
oriented surface, the Chebyshev polynomial `T_N` of the class of the first commutes with the
class of the second, at a root of unity `ξ` with `ξ⁴` of order `N` and `ξ ^ (2 N) = 1`. -/
theorem commute_aeval_chebyshev_of_isLoop [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1) {γ c : ℝ → S}
    (hγ : IsLoop I γ) (hc : IsLoop I c) :
    Commute (aeval (curveClass o ℂ ξ (range γ)) (Chebyshev.C ℂ N))
      (curveClass o ℂ ξ (range c)) := by
  obtain ⟨τ, hτ, hτ0⟩ := exists_isBandFamily_of_isLoop hE o hγ
  obtain ⟨v, hv, htr⟩ := exists_level_isTransverseAt hE hτ hc
  obtain ⟨hl, hcl⟩ := isLoop_level_and_curveClass_eq hτ hv.le o ℂ ξ
  obtain ⟨n, ψ, t₀, t₁, a, hsys⟩ := exists_isCrossingSystem hE hl hc htr
  have key := commute_aeval_chebyshev_of_isCrossingSystem hE o ξ hN hξ h2N hl hc hsys
  have e : (range fun t => τ (t, 0)) = range γ := congrArg range (funext hτ0)
  rwa [hcl, e] at key

/-- **Transparency of the threaded curves.**  For two smooth embedded circles in the interior of
an oriented surface, the Chebyshev polynomial `T_N` of the class of the first commutes with the
class of the second, at a root of unity `ξ` with `ξ⁴` of order `N` and `ξ ^ (2 N) = 1`. -/
theorem commute_aeval_chebyshev_curveClass [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1)
    (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    (hint' : ∀ z, I.IsInteriorPoint (γ' z)) :
    Commute (aeval (curveClass o ℂ ξ (Set.range γ)) (Chebyshev.C ℂ N))
      (curveClass o ℂ ξ (Set.range γ')) := by
  obtain ⟨h1, e1⟩ := isLoop_comp_exp γ hinj hsm himm hint
  obtain ⟨h2, e2⟩ := isLoop_comp_exp γ' hinj' hsm' himm' hint'
  have key := commute_aeval_chebyshev_of_isLoop hE o ξ hN hξ h2N h1 h2
  rwa [e1, e2] at key

end Skein.KCF
