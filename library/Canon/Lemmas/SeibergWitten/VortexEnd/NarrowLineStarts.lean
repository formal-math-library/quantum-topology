/-
Explicit approximate solutions of the Seiberg-Witten equations with narrow tubes about their zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockNormal
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowTubes

/-!
# Narrow tubes about the zeros of explicit pairs

The explicit pairs near exact solutions come with a tube about their zeros. It may be made smaller.
Then it does not connect the parts of the curve with far parts of the manifold.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.LineStart.narrow`: the same pairs with a smaller tube.

## Main result

* `SeibergWitten.VortexEnd.StillSet.LineStart.exists_forall_narrow`: **small tubes are where the
  curve is.**
-/

open Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd.StillSet.LineStart

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} {N : StillSet he u J} {f : ℂ → ℝ}
  {ε : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
  {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
  {z : ℝ → ℝ → MonopoleFloer.Field Y}

/-- The same pairs with a smaller tube about the zeros. -/
def narrow (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z) {d : ℝ} (h : d ∈ Ioc 0 s.d) :
    N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z :=
  { s with
    d := d
    isCurveSetting := s.isCurveSetting.mono h.1 h.2 }

/-- **Small tubes are where the curve is.** Over the closed set `S` the functions `χ j` have the sum
one. The clocks `i j` are far from their supports, and so are the modes of these clocks. -/
theorem exists_forall_narrow [Fintype J] (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z)
    {χ : J → Y → ℝ} {S : Set Y} (hS : IsClosed S) (hχ : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, ∑ j, χ j z = 1)
    {n' : ℕ} {i : Fin n' → Fin n}
    (hη : ∀ l j, Disjoint (tsupport (η (i l))) (tsupport (χ j))) :
    ∃ d₀ ∈ Ioc 0 s.d, ∀ d ∈ Ioc 0 d₀,
      (∀ t y, ‖s.σ t y‖ < d → (s.foot (t, y)).2 ∈ S → ∑ j, χ j y = 1) ∧
      ∀ l κ ρ t y, ∑ j, χ j y ≠ 0 → unitMode he u v κ f s.σ d s.foot
        (clockNormal he u v s.σ (b (i l)) (η (i l))) ρ t y = 0 := by
  obtain ⟨d₁, hd₁, h1⟩ := s.isCurveSetting.exists_forall_mem s.isTransverseSection hS
    (isOpen_interior (s := {y | ∑ j, χ j y = 1})) fun y hy => mem_interior_iff_mem_nhds.2 (hχ y hy)
  obtain ⟨d₂, hd₂, h2⟩ := s.isCurveSetting.exists_forall_mem s.isTransverseSection
    (isClosed_iUnion_of_finite fun l => isClosed_tsupport (η (i l)))
    (isClosed_iUnion_of_finite fun j => isClosed_tsupport (χ j)).isOpen_compl
    (iUnion_subset fun l => subset_compl_comm.1 (iUnion_subset fun j =>
      (hη l j).subset_compl_left))
  refine ⟨min d₁ d₂, ⟨lt_min hd₁.1 hd₂.1, (min_le_left _ _).trans hd₁.2⟩, fun d hd =>
    ⟨fun t y hy hS => ?_, fun l κ ρ t y hy => ?_⟩⟩
  · exact interior_subset (s := {y | ∑ j, χ j y = 1})
      (h1 t y (hy.trans_le (hd.2.trans (min_le_left _ _))) hS)
  have h3 : normalField he u v s.σ d s.foot (clockNormal he u v s.σ (b (i l)) (η (i l))) t y =
      0 := by
    refine (alphaMap_apply _ _ _).symm.trans ((congrArg _ ?_).trans (map_zero _))
    by_contra h3
    obtain ⟨h4, h5⟩ := smul_ne_zero_iff.1 h3
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    refine h2 t y ?_ (mem_iUnion.2 ⟨l, (mem_tsupport_of_clockNormal_ne_zero h5).2⟩)
      (mem_iUnion.2 ⟨j, subset_tsupport _ hj⟩)
    by_contra h6
    refine h4 (Real.smoothTransition.zero_of_nonpos ?_)
    have h7 : 1 ≤ ‖s.σ t y‖ / d :=
      (one_le_div hd.1).2 ((hd.2.trans (min_le_right _ _)).trans (not_lt.1 h6))
    rw [mul_div_assoc]
    linarith
  simp [unitMode, VortexSurface.mode, h3, normalVector, modeValue]

end SeibergWitten.VortexEnd.StillSet.LineStart
