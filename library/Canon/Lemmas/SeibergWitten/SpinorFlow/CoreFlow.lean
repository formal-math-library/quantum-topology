/-
The spectral flow when the core of the spinor is turned on.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreCompression
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreSystem

/-!
# The spectral flow of the core

At a solution near vortices along closed orbits the spinor vanishes near the orbits. When its second
part is turned on there, the spectral flow of the extended Hessians is minus the sum of the
Conley-Zehnder indices of the covers of the orbits up to their multiplicities.

## Main result

* `SeibergWitten.SpinorFlow.exists_flow_add_core`: this spectral flow.
-/

open EmbeddedContact.Ends Filter Manifold3
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.SpinorFlow

variable (D : SliceDatum) {c : MonopoleFloer.Field D.Slice} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube D.frame} {v b : D.Slice → Fin 3 → ℝ} {κ : ℝ} {d : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field D.Slice}
  {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}

/-- **Turning on the core.** The spectral flow from a solution near vortices along closed orbits to
its sum with a small multiple of the cores is minus the sum of the Conley-Zehnder indices. -/
theorem exists_flow_add_core (hq : D.perturbation = fun _ => c)
    (hT : ∀ i, (T i).IsAdapted D.isLocalFrameOn D.field v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hr : ∀ i z w, ‖z‖ = ‖w‖ → g i z = g i w)
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z))
    (hη : ∀ i, IsCorrection (T i) κ (realConnection (g i)) (fun z => z ^ d i * Real.exp (g i z))
      (η i)) (hell : ∀ i, d i ≤ 1 ∨ (T i).shear = 0 ∧ ∃ ν, ∀ t, (T i).rotation t = ν)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (d i), ∀ z, Φ i (k * (T i).period) z = z → z = 0) (C : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w →
      D.flow w (w.1, fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) =
        -∑ i, ∑ k ∈ Finset.Icc 1 (d i), conleyZehnderIndex (Φ i) (k * (T i).period) := by
  choose m a k S hS using fun i =>
    exists_isCoreSystem hκ (hg i) (hr i) (h i) (hη i) (hell i) (hΦ0 i) (hΦ i) (hN i)
  choose C₀ hC₀ using fun i => (hS i).exists_isSpectralFlow
  obtain ⟨ε₀, hε₀, hε⟩ := exists_eventually_isSpectralFlow_coupled (x := x) D hq hT hd hκ hg h
    (fun i => (hη i).isDecaying) m (fun i => (hS i).isModeSystem) (fun i => (hS i).pos)
    (S := fun s => S s.1 s.2) (fun s => (hS s.1).isSymmetricLoop s.2)
    (fun i => (hS i).apply_eq) (fun s => (hS s.1).eq_zero s.2) C
  refine ⟨ε₀, hε₀, fun ε hε1 hε2 => ?_⟩
  have h1 : ∀ᶠ ρ : ℝ in atTop, ∀ i, C₀ i ≤ ε * ρ :=
    eventually_all.2 fun i => (tendsto_id.const_mul_atTop hε1).eventually_ge_atTop (C₀ i)
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((hε ε hε1 hε2).and h1)
  refine ⟨ρ₀, fun ρ hρ w hw => ?_⟩
  have h2 := isSpectralFlow_coupledOperator_sigma (fun s => (hS s.1).isSymmetricLoop s.2)
    (r := fun t => t * (ε * ρ)) fun i => hC₀ i (ε * ρ) ((hρ₀ ρ hρ).2 i)
  rw [((hρ₀ ρ hρ).1 w hw).unique h2, Finset.sum_neg_distrib]

end SeibergWitten.SpinorFlow
