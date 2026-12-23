import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.ChainPrimitive
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.FinitePart
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Series

/-!
# The root with a base point at a ramification point

On a curve of degree two over the line the integrals from a ramification point, taken as finite
parts, are half of the integrals between the two points with the same value of `m ^ 2`.  So the root
with this base point is defined by ordinary integrals.

## Main result

* `TopologicalRecursion.isRamifiedRoot_iff_halfChain`
-/

noncomputable section

open Filter Set FurtherTheory
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

/-- **The base point at a ramification point.** Let the curve have degree two over the line, so that
its local involutions are parts of one involution `j`, and let `j` and the involution `σ` act as
`-1` on the holomorphic forms, so that the genus is at most one. Then `J^np(p)` with its base point
`o` at a ramification point is the root whose integrals over the chain from `o, σ o` to `p, σ p` are
half of the integrals from `j p, σ (j p)` to `p, σ p`, over a path `δ` from `j p` to `p` and its
image. So each of the primitives of the forms of the recursion is the one that is odd under `j`: the
constants `C_i` are zero. -/
theorem isRamifiedRoot_iff_halfChain (S : EynardOrantin.SpectralCurve x ℓ A B)
    {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X} (hη : IsPeriodData A B η τ)
    (hσ : IsInversion x ℓ σ) (hση : ActsAsNeg η σ)
    {j : X → X} (hj : IsSheetInvolution x j) (hjη : ActsAsNeg η j)
    (hjS : ∀ a ∈ S.ramification, j a = a) (hB : ∀ i s, B i s ∉ S.ramification)
    {vA vB : Fin g → ℝ → ℂ} {μ ν ζ : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ}
    {T : PowerSeries ℂ} (h0 : γ 0 ∈ S.ramification)
    {δ : ℝ → X} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hδ0 : δ 0 = j (γ 1)) (hδ1 : δ 1 = γ 1)
    (hδS : ∀ s ∈ Icc (0 : ℝ) 1, δ s ∉ S.ramification)
    (hζ : ζ = thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
      (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      ∃ (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (_ : IsLogBranch ℓ γ v)
        (hs : ∀ s k, IsLogBranch ℓ (![cut s γ, σ ∘ cut s γ] k) (![cut s v, -cut s v] k)),
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧ r ≠ 0 ∧
        Tendsto (fun s => z s * (nonperturbativeKernel S h (hs s) μ ν ħ).1) (𝓝[>] 0) (𝓝 (r ^ 2)) ∧
        PowerSeries.constantCoeff T = 1 ∧
        T ^ 2 = thetaMean τ μ ν ζ (fun p => chainSeries S (Sum.elim (fun _ => 1 / 2) p)
          (Sum.elim ![δ, σ ∘ δ] B)) * (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹ := by
  subst hζ
  have key : ∀ ζ : Fin g → ℂ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ →
      (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) → ContinuousOn z (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) →
      IsRamifiedRoot.thetaQuotient τ μ ν ζ
          (fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ))
          (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
          (fun p => chainSeries S p B) =
        thetaMean τ μ ν ζ (fun p => chainSeries S (Sum.elim (fun _ => 1 / 2) p)
          (Sum.elim ![δ, σ ∘ δ] B)) * (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹ := by
    intro ζ h1 h2 h3 h4
    have ha : (fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) = 0 :=
      funext fun i => by rw [hση i γ (h1.of_le (by simp)), add_neg_cancel]; rfl
    rw [IsRamifiedRoot.thetaQuotient, ha, add_zero,
      show (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B)) =
        fun p => chainSeries S (Sum.elim (fun _ => 1 / 2) p) (Sum.elim ![δ, σ ∘ δ] B) from
          funext fun p => finitePartSeries_eq_chainSeries_half S hσ hB h0 h2 hδ hδS (fun i =>
            have ⟨_, hΦ⟩ := exists_chainPrimitive S hη hσ hση i
            exists_hasFinitePart_chain hη hσ hj hjη hjS h0 (h1.of_le (by simp)) h2 h3 h4 hδ hδ0 hδ1
              hδS i hΦ) p]
  refine ⟨fun H => ?_, ?_⟩
  · obtain ⟨h, hv, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.1 ⟨H, h0⟩
    have h2' : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification := fun s hs hs' =>
      hs.1.ne' ((h2 s (Ioc_subset_Icc_self hs)).1 hs')
    exact ⟨h, hv, fun s => Fin.forall_fin_two.2 ⟨isLogBranch_cut hv s,
      (isLogBranch_cut hv s).neg hσ⟩, h1, h2', h3, h4, h5, h6, h8, h7.trans (key _ h1 h2' h3 h4)⟩
  · rintro ⟨h, hv, _, h1, h2, h3, h4, h5, h6, h8, h7⟩
    exact (Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.2 ⟨h, hv, h1, fun s hs =>
      ⟨fun h => by_contra fun hs0 => h2 s ⟨hs.1.lt_of_ne' hs0, hs.2⟩ h, fun hs => hs ▸ h0⟩, h3, h4,
      h5, h6, h7.trans (key _ h1 h2 h3 h4).symm, h8⟩).1

end TopologicalRecursion

end
