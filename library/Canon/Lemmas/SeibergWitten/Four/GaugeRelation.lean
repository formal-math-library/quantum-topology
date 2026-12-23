/-
Gauge equivalence of four-dimensional Seiberg-Witten configurations is an equivalence relation.
-/
import Canon.SeibergWitten.Four.Gauge
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The relation of gauge equivalence

Gauge equivalence of configurations on a four-manifold is reflexive (by the constant one),
symmetric (by the conjugate) and transitive (by the product), and preserves irreducibility.

## Main results

* `Manifold.SpincStructureFour.Configuration.gaugeEquivalent_equivalence`.
* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent.isIrreducible_iff`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour.Configuration

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {c c' c'' : Configuration S}

/-- Every configuration is gauge equivalent to itself. -/
theorem GaugeEquivalent.refl (c : Configuration S) : GaugeEquivalent c c :=
  ⟨fun _ => 1, contMDiff_const, fun _ => norm_one, fun x => by simp, fun i x _ v => by
    simp [mfderiv_const]
    change ((1 : ℂ) * 0).im = 0
    simp⟩

/-- Gauge equivalence is symmetric: the conjugate transformation goes back. -/
theorem GaugeEquivalent.symm (h : GaugeEquivalent c c') : GaugeEquivalent c' c := by
  obtain ⟨u, hu, h1, hψ, hθ⟩ := h
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hne : ∀ x, u x ≠ 0 := fun x h0 => by simpa [h0] using h1 x
  have hinv : ∀ x, (u x)⁻¹ = conj (u x) := fun x =>
    (Complex.inv_def _).trans (by rw [Complex.normSq_eq_norm_sq, h1 x]; simp)
  refine ⟨J ∘ u, J.contMDiff.comp hu, fun x => (RCLike.norm_conj (u x)).trans (h1 x),
    fun x => ?_, fun i x hx v => ?_⟩
  · change c.spinor.1 x = (conj (u x))⁻¹ • c'.spinor.1 x
    rw [← hinv x, inv_inv, hψ x, smul_smul, mul_inv_cancel₀ (hne x), one_smul]
  · have hd : (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (J ∘ u) x v) =
        conj (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v) := by
      rw [mfderiv_comp x J.differentiableAt.mdifferentiableAt
        ((hu x).mdifferentiableAt (by norm_num)), J.hasFDerivAt.hasMFDerivAt.mfderiv]
      rfl
    rw [hθ i x hx v, show (J ∘ u) x = conj (u x) from rfl, ← hinv x, inv_inv]
    have key : ∀ a b : ℂ, b = conj a → (u x * b).im = -((u x)⁻¹ * a).im := fun a b hb => by
      rw [hb, hinv x]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have sum : ∀ p A B : ℝ, B = -A → p = p + 2 * A + 2 * B := fun p A B h => by linarith
    exact sum _ _ _ (key _ _ hd)

/-- Gauge equivalence is transitive: the product transformation composes. -/
theorem GaugeEquivalent.trans (h : GaugeEquivalent c c') (h' : GaugeEquivalent c' c'') :
    GaugeEquivalent c c'' := by
  obtain ⟨u, hu, h1, hψ, hθ⟩ := h
  obtain ⟨w, hw, h1', hψ', hθ'⟩ := h'
  have hs : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  refine ⟨u * w, hs.contMDiff.comp (hu.prodMk_space hw),
    fun x => by simp [h1 x, h1' x], fun x => ?_, fun i x hx v => ?_⟩
  · rw [hψ' x, hψ x, smul_smul, Pi.mul_apply, mul_inv, mul_comm]
  · have hux : u x ≠ 0 := fun h0 => by simpa [h0] using h1 x
    have hwx : w x ≠ 0 := fun h0 => by simpa [h0] using h1' x
    have hd : (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (u * w) x v) =
        u x * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) w x v) +
          w x * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v) := by
      rw [(((hu x).mdifferentiableAt (by norm_num)).hasMFDerivAt.mul
        ((hw x).mdifferentiableAt (by norm_num)).hasMFDerivAt).mfderiv]
      rfl
    rw [hθ' i x hx v, hθ i x hx v, hd, Pi.mul_apply]
    have : ∀ a b : ℂ, (u x * w x)⁻¹ * (u x * a + w x * b) = (w x)⁻¹ * a + (u x)⁻¹ * b := by
      intro a b
      field_simp
    rw [this, Complex.add_im]
    ring

variable (S) in
/-- Gauge equivalence is an equivalence relation. -/
theorem gaugeEquivalent_equivalence :
    Equivalence (GaugeEquivalent : Configuration S → Configuration S → Prop) :=
  ⟨GaugeEquivalent.refl, GaugeEquivalent.symm, GaugeEquivalent.trans⟩

/-- Gauge equivalent configurations are irreducible together. -/
theorem GaugeEquivalent.isIrreducible_iff (h : GaugeEquivalent c c') :
    c.IsIrreducible ↔ c'.IsIrreducible := by
  obtain ⟨u, -, h1, hψ, -⟩ := h
  have hne : ∀ x, u x ≠ 0 := fun x h0 => by simpa [h0] using h1 x
  have key : c'.spinor = 0 ↔ c.spinor = 0 := by
    simp only [Subtype.ext_iff, funext_iff, ZeroMemClass.coe_zero, Pi.zero_apply]
    refine forall_congr' fun x => ?_
    simp [hψ x, hne x]
  exact not_congr key.symm

/-- Two solutions have the same class in the moduli space exactly when they are gauge
equivalent. -/
theorem quot_mk_eq_iff {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {a b : {c : Configuration S // c.IsMonopole η}} :
    Quot.mk (fun a b : {c : Configuration S // c.IsMonopole η} => GaugeEquivalent a.1 b.1) a =
      Quot.mk _ b ↔ GaugeEquivalent a.1 b.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have := (gaugeEquivalent_equivalence S).comap
    (Subtype.val : {c : Configuration S // c.IsMonopole η} → Configuration S)
  exact this.eqvGen_iff.1 (Quot.eqvGen_exact h)

end Manifold.SpincStructureFour.Configuration
