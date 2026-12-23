/-
Propagator kernels along the fibres of a Berger metric, for a group and a subgroup.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.LiftedKernel
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.ZeroLoop

/-!
# Propagator kernels along the fibres as sums

The part antisymmetric in the indices of a propagator kernel along the fibres `e^{iθ} x`, for a
group with `l` cosets `Γ e^{iπs/2l}` of a subgroup `Γ`, tends to a sum over these cosets.

* `StatementNotions.Berger.IsDevelopment.tendsto_fibreKernel_sub`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- The kernel at `x` and `e^{iθ} x`, on the two vectors across the fibres. -/
def fibreKernel (π : S3 → M) (σ : S3 → P.E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (x : S3) (θ : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  liftKernel π σ L x (circle θ * x) (fun j => (v j, turn (circle θ) (v j))) ξ ζ

omit [IsManifold (𝓡 3) ∞ M] in
/-- The kernel is linear in the second index. -/
theorem fibreKernel_add_smul (x : S3) (θ a b : ℝ) (ξ ζ ζ' : E₃) :
    fibreKernel π σ L x θ ξ (a • ζ + b • ζ') =
      a * fibreKernel π σ L x θ ξ ζ + b * fibreKernel π σ L x θ ξ ζ' := by
  have h : (rightFrame (1 : S3) (a • ζ + b • ζ') : E₃) =
      a • (rightFrame (1 : S3) ζ : E₃) + b • (rightFrame (1 : S3) ζ' : E₃) :=
    (map_add (rightFrame (1 : S3)) _ _).trans (congrArg₂ (fun u v : E₃ => u + v)
      (map_smul (rightFrame (1 : S3)) a ζ) (map_smul (rightFrame (1 : S3)) b ζ'))
  have key : ∀ (T : E₃ →L[ℝ] ℝ) (u v : E₃), T (a • u + b • v) = a * T u + b * T v :=
    fun T u v => by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact (congrArg _ h).trans (key _ _ _)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle S3 N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) (𝓡 3) I''} {Θ' : Q.flatConnections (𝓡 3) I'' hQ}
  {Γ' : Subgroup S3} {ρ' : S3 → S3} {π' : S3 → N} {σ' : S3 → Q.E}
  {L' : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : N => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ' : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **The kernel of a group along the fibres** as a sum over the cosets of a subgroup. -/
theorem IsDevelopment.fibreKernel_eq_sum
    (hd : IsDevelopment Θ Γ ρ π σ) (hd' : IsDevelopment Θ' Γ' ρ' π' σ') {t : ℝ}
    (hτ : IsOrthonormalFraming g o τ)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hτ' : IsOrthonormalFraming g' o' τ')
    (hτπ' : ∀ x a, τ' (π' x) a = mfderiv (𝓡 3) (𝓡 3) π' x (rightFrame x (shrink t (turn x a))))
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    (hL' : IsPropagatorKernel Θ' g' o' B L') (hΘ' : IsAcyclic Θ') (hΓ : Γ ≤ Γ')
    (hρ : ∀ γ ∈ Γ, ρ' γ = ρ γ) {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, circle (r i) ∈ Γ')
    (hr' : ∀ γ ∈ Γ', ∃! i, γ * (circle (r i))⁻¹ ∈ Γ) (x : S3) {θ : ℝ} (hθ : circle θ ∉ Γ')
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    fibreKernel π' σ' L' x θ ξ ζ =
      ∑ i, fibreKernel π σ L x (r i + θ) ξ (turn (ρ' (circle (r i))) ζ) := by
  have hne : π' (x * 1) ≠ π' (circle θ * x * 1) := fun h => by
    rw [mul_one, mul_one] at h
    obtain ⟨γ, hγ, h'⟩ := (hd'.eq_iff _ _).1 h
    exact hθ (mul_right_cancel h' ▸ hγ)
  have h := hd.liftKernel_eq_sum hd' hτ hτπ hτ' hτπ' hL hL' hΘ' hΓ hρ hr hr' 1 x (circle θ * x) hne
    (fun j => ((![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] : Fin 2 → E₃) j,
      turn (circle θ) ((![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] : Fin 2 → E₃) j)))
    ξ ζ
  rw [mul_one, mul_one] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [fibreKernel, circle_add, turn_mul, mul_assoc]

/-- For the group with eight elements and its own holonomy the kernel is diagonal in the indices
across the fibres. -/
theorem IsDevelopment.fibreKernel_offDiagonal (hd : IsDevelopment Θ (dihedral 1) ρ π σ)
    (hρ : ∀ γ ∈ dihedral 1, ρ γ = γ) (hΘ : IsAcyclic Θ)
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    (x : S3) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    fibreKernel π σ L x θ (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 0 ∧
      fibreKernel π σ L x θ (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) = 0 := by
  have hρ' : ∀ γ ∈ dihedral 1, ρ γ ∈ dihedral 1 := fun γ hγ => by rwa [hρ γ hγ]
  have hne : π x ≠ π (circle θ * x) := fun h => by
    obtain ⟨γ, hγ, h'⟩ := (hd.eq_iff _ _).1 h
    exact circle_notMem_dihedral_one h0 h1 (mul_right_cancel h' ▸ hγ)
  exact ⟨hd.kernel_single_of_ne hΘ hL hρ' hne _ (by decide),
    hd.kernel_single_of_ne hΘ hL hρ' hne _ (by decide)⟩

/-- **The part of the kernel along the fibres antisymmetric in the indices**, for the binary
dihedral group of order `8 l` with a holonomy that turns three times less often. -/
theorem IsDevelopment.tendsto_fibreKernel_sub (hd : IsDevelopment Θ (dihedral 1) ρ π σ)
    (hρ : ∀ γ ∈ dihedral 1, ρ γ = γ) (hΘ : IsAcyclic Θ) {l : ℕ} (hl : l ≠ 0)
    (hd' : IsDevelopment Θ' (dihedral l) ρ' π' σ') (hρ' : ∀ γ ∈ dihedral 1, ρ' γ = γ)
    (hr : ∀ s : ℕ, ρ' (circle (Real.pi * s / (2 * l))) = circle (Real.pi * s / 6))
    (hΘ' : IsAcyclic Θ') {t : ℝ} (hτ : IsOrthonormalFraming g o τ)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hτ' : IsOrthonormalFraming g' o' τ')
    (hτπ' : ∀ x a, τ' (π' x) a = mfderiv (𝓡 3) (𝓡 3) π' x (rightFrame x (shrink t (turn x a))))
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    (hL' : IsPropagatorKernel Θ' g' o' B L') {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1)) (x : S3)
    (hfL : ∀ s ∈ Ioo (0 : ℝ) 1, fibreKernel π σ L x (Real.pi * s / 2) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) + fibreKernel π σ L x (Real.pi * s / 2)
          (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) = f s) :
    Tendsto (fun θ => fibreKernel π' σ' L' x θ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) - fibreKernel π' σ' L' x θ (EuclideanSpace.single 2 1)
          (EuclideanSpace.single 1 1)) (𝓝[>] 0)
      (𝓝 (-∑ s ∈ Finset.Icc 1 (l - 1), Real.sin (Real.pi * s / 3) * f (s / l))) := by
  have hl' : (0 : ℝ) < l := by positivity
  have hpi := Real.pi_pos
  set e₁ : E₃ := EuclideanSpace.single 1 1 with he₁
  set e₂ : E₃ := EuclideanSpace.single 2 1 with he₂
  have hkey : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      -∑ s ∈ Finset.Icc 1 (l - 1), Real.sin (Real.pi * s / 3) * f (s / l + 2 * θ / Real.pi) =
        fibreKernel π' σ' L' x θ e₁ e₂ - fibreKernel π' σ' L' x θ e₂ e₁ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / (2 * l) by positivity)] with θ hθ
    have hθ1 : 2 * l * θ < Real.pi := by
      have := (lt_div_iff₀ (by positivity)).1 hθ.2
      linarith
    have hθ' : circle θ ∉ dihedral l := fun h => by
      obtain ⟨s, hs⟩ := circle_mem_dihedral_iff.1 h
      have h1 : 0 < Real.pi * s := by
        rw [← hs]
        exact mul_pos (by positivity) hθ.1
      have h2 : Real.pi * s < Real.pi * 1 := by rwa [← hs, mul_one]
      have h3 : (0 : ℝ) < s := (mul_pos_iff_of_pos_left hpi).1 h1
      have h4 : (s : ℝ) < 1 := lt_of_mul_lt_mul_left h2 hpi.le
      norm_cast at h3 h4
      omega
    have hsum := fun ξ ζ => hd.fibreKernel_eq_sum hd' hτ hτπ hτ' hτπ' hL hL' hΘ' (dihedral_one_le l)
      (fun γ hγ => (hρ' γ hγ).trans (hρ γ hγ).symm)
      (r := fun s : Fin l => Real.pi * (s : ℕ) / (2 * l))
      (fun s => circle_mem_dihedral_iff.2 ⟨(s : ℕ), by push_cast; field_simp⟩)
      (fun γ hγ => existsUnique_mul_inv_mem_dihedral_one hl hγ) x hθ' ξ ζ
    have hterm : ∀ s : ℕ, s < l →
        fibreKernel π σ L x (Real.pi * s / (2 * l) + θ) e₁ (turn (circle (Real.pi * s / 6)) e₂) -
          fibreKernel π σ L x (Real.pi * s / (2 * l) + θ) e₂ (turn (circle (Real.pi * s / 6)) e₁) =
        -(Real.sin (Real.pi * s / 3) * f (s / l + 2 * θ / Real.pi)) := fun s hs => by
      have hs' : (s : ℝ) + 1 ≤ l := by exact_mod_cast hs
      have h1 : Real.pi * s / (2 * l) + θ = Real.pi * (s / l + 2 * θ / Real.pi) / 2 := by
        field_simp
      have h2 : (0 : ℝ) < s / l + 2 * θ / Real.pi :=
        add_pos_of_nonneg_of_pos (by positivity) (by have := hθ.1; positivity)
      have h3 : s / l + 2 * θ / Real.pi < 1 := by
        have h4 : 2 * θ / Real.pi < 1 / l := by
          rw [div_lt_div_iff₀ hpi hl']
          linarith
        calc (s : ℝ) / l + 2 * θ / Real.pi < s / l + 1 / l := by linarith
          _ = (s + 1) / l := by ring
          _ ≤ 1 := (div_le_one hl').2 hs'
      obtain ⟨h4, h5⟩ := hd.fibreKernel_offDiagonal hρ hΘ hL x
        (θ := Real.pi * s / (2 * l) + θ) (by rw [h1]; positivity) (by
          rw [h1]
          have := mul_lt_mul_of_pos_left h3 hpi
          linarith)
      have h6 : 2 * (Real.pi * s / 6) = Real.pi * s / 3 := by ring
      rw [turn_circle_one, turn_circle_two, fibreKernel_add_smul, fibreKernel_add_smul, h4, h5, h6,
        ← hfL _ ⟨h2, h3⟩, ← h1]
      ring
    rw [hsum, hsum, ← Finset.sum_sub_distrib]
    simp only [hr]
    rw [Finset.sum_congr rfl fun (s : Fin l) _ => hterm s s.2,
      ← Finset.sum_range fun s => -(Real.sin (Real.pi * s / 3) * f (s / l + 2 * θ / Real.pi)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_
    · rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Icc] at hs'
      rw [Finset.mem_range] at hs
      obtain rfl : s = 0 := by omega
      simp
  refine Tendsto.congr' hkey (Tendsto.neg (tendsto_finsetSum _ fun s hs => Tendsto.const_mul _ ?_))
  rw [Finset.mem_Icc] at hs
  have h1 : (s : ℝ) < l := by exact_mod_cast (show s < l by omega)
  have h2 : (0 : ℝ) < s := by exact_mod_cast hs.1
  refine (hf.continuousAt (Ioo_mem_nhds (div_pos h2 hl') ((div_lt_one hl').2 h1))).tendsto.comp ?_
  have h3 : Continuous fun θ : ℝ => s / l + 2 * θ / Real.pi := by fun_prop
  have h4 := h3.tendsto 0
  rw [mul_zero, zero_div, add_zero] at h4
  exact h4.mono_left nhdsWithin_le_nhds

end StatementNotions.Berger

end
