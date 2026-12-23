/-
The points of a rigid surface are limits of the zeros of solutions with the same ends.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CountedZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceCounts

/-!
# Zeros near each point of a rigid surface

Let the zeros of solutions of the Seiberg-Witten equations tend to a rigid surface. If at the ends
they have the winding numbers of the surface, there are zeros near each point of the surface.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.eventually_exists_mem_zeroSet`
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver zeroSet)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → VortexLine.LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (hN : N.IsSlow (1 / 10)) {χ : J → Y → ℝ} {q : ℕ}
  {b : Fin q → ℝ → ℝ} {η : Fin q → Y → Fin 3 → ℝ}
  (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hWT : ∀ n t i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → W n t (T i p) = r n • ![1, 0, 0])
  {M : ℕ} {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))
  {E : ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} {j : Fin 2}
  (hz : HasZeroLimit he u E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) {y | y ∈ N.domain → N.field y ≠ 0} z)

include hdir hn h hN hR hr hWT hκ hσ hz hz'

/-- **Zeros near each point of a rigid surface**, for solutions whose zeros tend to the surface and
have its winding numbers at the ends. -/
theorem StillSet.IsRigidSurface.eventually_exists_mem_zeroSet
    (hm : ∀ i (ς : ℤˣ), ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i))
    {p : ℝ × Y} (hp : p ∈ N.surface V Z) (hpO : p.2 ∈ N.offZeros T) {U : Set (ℝ × Y)}
    (hU : U ∈ 𝓝 p) : ∀ᶠ n in atTop, ∃ q ∈ U, q ∈ zeroSet he u (W n) (z j n) := by
  choose v' μ' σ₁ k' L h2 hL h3 h4 using hR.exists_end
  have hN1 : N.IsSlow 1 := fun j => ⟨fun t => ((hN j).1 t).trans (by gcongr; norm_num),
    fun p hp hp' => ((hN j).2 p hp hp').trans (by gcongr; norm_num)⟩
  have hO : IsOpen (univ ∩ N.offZeros T) := isOpen_univ.inter N.isOpen_offZeros
  have hS := h.isSteadySurface hdir hn hN1 (fun ς y => (h2 ς y).1) (fun ς y => (h2 ς y).2) hO
    inter_subset_right (L := fun ς => {y | (0, y) ∈ N.surface V (univ ×ˢ L ς)})
    fun ς y hy => or_congr_left (by
      refine and_congr_left fun hyV => ?_
      have h6 := ((h3 ς).isMovingSectionAt (0, y) hyV).eventually_eq_zero_iff.self_of_nhds
      simp only [mem_prod, mem_univ, true_and] at h6 ⊢
      exact ⟨fun h7 => h6.2 (.inl h7), fun h7 => (h6.1 h7).resolve_right
        fun ⟨i, t, _, h8⟩ => hy.2.2 i t h8.symm⟩)
  rw [← univ_inter {y | y ∈ N.domain → N.field y ≠ 0}] at hz'
  exact (hR.countsOneOver h isCompact_univ subset_rfl (fun _ => subset_univ _)
    (fun _ => subset_univ _) (fun _ _ => mem_univ _) hdir hn hr hWT hκ hσ hS (hz.over univ) hz' hN
      hm).eventually_exists_mem_zeroSet hdir hn hκ hr
    (fun A hA hAO => hz' A hA (hAO.trans fun y hy => ⟨hy.1, hy.2.1⟩)) hS
    (fun A hA hAO η hη => StillSet.eventually_isNearOver hn hr hκ hσ (hz.over univ) hz' hO hA hAO
      hη) hp ⟨mem_univ _, hpO⟩ hU

end SeibergWitten.VortexEnd
