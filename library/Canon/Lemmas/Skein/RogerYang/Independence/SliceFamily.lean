/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.InvariantNullstellensatz
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Skein.RogerYang.Independence.PeripheralSlice
import Canon.Lemmas.Skein.RogerYang.Independence.Vanishing
import Canon.Lemmas.Surface.PeripheralAroundChart

/-!
# The decorated points as a dense family of the relative representations

For a punctured surface with an ideal triangulation and one loop around every puncture, the
representations of the decorated points have trace `-2` at the loops, traces equal up to a
constant sign to `2 cosh` of half lengths, and an invariant function that vanishes at all of them
vanishes at every representation with trace `-2` at the loops.

Route: `Skein.RogerYang.exists_decoratedMap` gives the vanishing off the zeros of one even
invariant function, the irreducibility of the slice removes this condition, and the condition
around a puncture does not depend on the loop as the loops around it are freely homotopic up to
reversal to circles of charts.

## Main results

* `Skein.RogerYang.exists_sliceFamily`: the family.
-/

open scoped Manifold ContDiff MatrixGroups
open Matrix Topology Set Function Metric Teichmuller FundamentalGroup

noncomputable section

namespace Skein.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The trace at a loop around a puncture is the trace at the circle of a chart at it. -/
theorem exists_chart_trace_eq (hM : ∀ x : Sbar, Surface.IsPlanarAt x) [T2Space Sbar]
    {ι : S → Sbar} (hι : IsEmbedding ι) {v : Sbar} {γ : C(Circle, S)} (hγ : Injective γ)
    (h : Surface.IsPeripheralLoopAround (range ι)ᶜ v (ι '' range γ)) {x₀ : S}
    {w : FundamentalGroup S x₀} (hw : RepresentsLoop w γ) :
    ∃ (E : ℂ → Sbar) (c : C(Circle, S)) (w' : FundamentalGroup S x₀), IsOpenEmbedding E ∧
      E 0 = v ∧ (∀ z ≠ 0, E z ∈ range ι) ∧ (∀ z : Circle, ι (c z) = E z) ∧ RepresentsLoop w' c ∧
      ∀ r : FundamentalGroup S x₀ →* SL(2, ℂ), (r w').1.trace = (r w).1.trace := by
  obtain ⟨E, c, hE, hE0, hmem, hc, hom | hom⟩ := h.exists_chart_homotopic hM hι hγ
  · exact ⟨E, c, w, hE, hE0, hmem, hc, hw.of_homotopic hom, fun _ => rfl⟩
  · exact ⟨E, c, w⁻¹, hE, hE0, hmem, hc, (hw.of_homotopic hom).inv fun z => by simp,
      fun r => RelativeVariety.trace_map_inv r w⟩

omit [TopologicalSpace S] in
/-- The real chart at a puncture read on the complex plane. -/
theorem exists_complex_chart {n : ℕ} {ι : S → Sbar}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → Sbar} (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))
    (hιr : range ι = (range fun k => D k 0)ᶜ) (k : Fin n) :
    ∃ E : ℂ → Sbar, IsOpenEmbedding E ∧ E 0 = D k 0 ∧ (∀ z ≠ 0, E z ∈ range ι) ∧
      ∀ z : Circle, E z = D k (Surface.circlePlane z) := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨D k ∘ e, (hD k).comp e.isOpenEmbedding, by simp [e], fun z hz => ?_, fun z => ?_⟩
  · rw [hιr]
    rintro ⟨l, hl⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact hz (e.injective (((hD l).injective hl).symm.trans (by simp [e])))
    · exact disjoint_left.1 (hdisj hlk) ⟨0, hl⟩ ⟨e z, rfl⟩
  · refine congrArg (D k) ?_
    ext i
    fin_cases i <;> simp [e, Surface.circlePlane]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar]

/-- **The family of the decorated points.** -/
theorem exists_sliceFamily (o : Manifold.Orientation (𝓡 2) Sbar) {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) {F K : Type*}
    [Fintype K] (lam : Surface.IdealTriangulation S F K) (x₀ : S)
    (γV : Puncture ι → C(Circle, S)) (hinj : ∀ v, Injective (γV v))
    (haround : ∀ v, Surface.IsPeripheralLoopAround (range ι)ᶜ v.1 (ι '' range (γV v))) :
    ∃ ρ : DecoratedSpace ι → FundamentalGroup S x₀ →* SL(2, ℂ),
      (∀ (c : C(Circle, S)) (w : FundamentalGroup S x₀), RepresentsLoop w c →
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∀ x : DecoratedSpace ι, (ρ x w).1.trace =
          σ * ((2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) : ℝ) : ℂ)) ∧
      (∀ x v (w : FundamentalGroup S x₀), RepresentsLoop w (γV v) → (ρ x w).1.trace = -2) ∧
      ∀ f : CharacterVariety.invariantRing (FundamentalGroup S x₀),
        (∀ x, CharacterVariety.evalAlgHom (ρ x) f = 0) →
        ∀ r : FundamentalGroup S x₀ →* SL(2, ℂ),
          (∀ v w, RepresentsLoop w (γV v) → (r w).1.trace = -2) →
          CharacterVariety.evalAlgHom r f = 0 := by
  have : T2Space Sbar := hS.1.t2Space
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have hM : ∀ x : Sbar, Surface.IsPlanarAt x := fun x => hS.1.isPlanarAt_of_closed x
  have hι := hS.2.1.isEmbedding
  have : LocallyPathConnectedSpace Sbar :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Sbar
  have : LocallyPathConnectedSpace S := hS.2.1.locallyPathConnectedSpace
  have : PathConnectedSpace S :=
    pathConnectedSpace_iff_connectedSpace.2 hS.isOfType.connectedSpace
  obtain ⟨ρ, ⟨xb⟩, hlen, hpar, Gd, hGd, hGd0, heven, hvan⟩ := exists_decoratedMap o hS lam x₀
  refine ⟨ρ, hlen, fun x v w hw => ?_, fun f hf r hr => ?_⟩
  · obtain ⟨E, c, w', hE, hE0, hmem, hc, hw', htr⟩ :=
      exists_chart_trace_eq hM hι (hinj v) (haround v) hw
    rw [← htr]
    exact hpar x E c w' hE (hE0 ▸ v.2) hmem hc hw'
  -- one loop around every puncture is enough
  have hrp : IsParabolicAtPunctures ι r := by
    refine (isParabolicAtPunctures_iff hS lam).2 fun q hq => ?_
    let v : Puncture ι := ⟨q, hq⟩
    obtain ⟨w, hw⟩ := exists_representsLoop x₀ (γV v)
    obtain ⟨E, c, w', hE, hE0, hmem, hc, hw', htr⟩ :=
      exists_chart_trace_eq hM hι (hinj v) (haround v) hw
    exact ⟨E, c, w', hE, hE0, hmem, hc, hw', (htr r).trans (hr v w hw)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D, hD, hdisj, hιr⟩ := hS.exists_centred_discs
  have hdisj' : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1) :=
    fun i j h => (hdisj h).mono (image_subset_range _ _) (image_subset_range _ _)
  have hiff : ∀ r, r ∈ RelativeVariety.parabolicReps ι D x₀ → IsParabolicAtPunctures ι r := by
    intro r hr
    refine (isParabolicAtPunctures_iff hS lam).2 fun q hq => ?_
    obtain ⟨k, hk⟩ : q ∈ range fun k => D k 0 := by
      rwa [hιr, Set.notMem_compl_iff] at hq
    obtain ⟨E, hE, hE0, hmem, hcirc⟩ := exists_complex_chart hD hdisj hιr k
    have hz : ∀ z : Circle, E z ∈ range ι := fun z => hmem _ z.coe_ne_zero
    let c : C(Circle, S) := ⟨fun z => hι.toHomeomorph.symm ⟨E z, hz z⟩,
      hι.toHomeomorph.symm.continuous.comp
        ((hE.continuous.comp continuous_subtype_val).subtype_mk _)⟩
    have hc : ∀ z, ι (c z) = E z := fun z =>
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
    obtain ⟨w, hw⟩ := exists_representsLoop x₀ c
    exact ⟨E, c, w, hE, hE0.trans hk, hmem, hc, hw,
      hr k c (fun z => (hc z).trans (hcirc z)) w hw⟩
  have hiff' : ∀ r, IsParabolicAtPunctures ι r → r ∈ RelativeVariety.parabolicReps ι D x₀ := by
    intro r hr k c hc w hw
    obtain ⟨E, hE, hE0, hmem, hcirc⟩ := exists_complex_chart hD hdisj hιr k
    exact hr E c w hE (fun h => by rw [hE0, hιr] at h; exact h ⟨k, rfl⟩) hmem
      (fun z => (hc z).trans (hcirc z).symm) hw
  exact RelativeVariety.eq_zero_of_mul_eq_zero_of_mem_parabolicReps hS.1 hι hD hdisj' hιr x₀
    (by omega) f.2.1
    hGd.1
    (fun r₁ h₁ r₂ h₂ h => heven r₁ r₂ (hiff r₁ h₁) (hiff r₂ h₂) h)
    (fun r' h' => hvan f.1 f.2 hf r' (hiff r' h'))
    ⟨ρ xb, hiff' _ (hpar xb), hGd0 xb⟩ r (hiff' r hrp)

end Skein.RogerYang
