/-
Phases of paths of pairs whose zeros follow the same tuples of points.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePhase

/-!
# Phases along a path of tuples

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.eventually_hasLogOn_div`
-/

open Complex ContinuousLog EmbeddedContact Filter FloerAnalysis Manifold MeasureTheory Metric Set
open FloerAnalysis.GenericCurves SeibergWitten.LargeField SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {κ : Type*} {l : Filter κ} {φ : κ → ℕ}
  {d : M → Fin 3 → ℝ} {q : ℝ → SymmetricProductSpace S g} {s : ℝ}
  {K A : Set S} {z w : κ → ℝ → MonopoleFloer.Field M}

/-- **Phases along a disc.** If the zeros of two families of paths tend to the points of the same
moving tuples, then the phase of one family relative to the other does not change. -/
theorem IsThinning.eventually_hasLogOn_div (hF : IsThinning F)
    (hφ : ∀ᶠ i in l, (F (φ i)).IsThin)
    (hG : ∀ p ≠ c.symm 0, ∀ t ∈ Icc (11 / 8 : ℝ) (13 / 8), ∃ v : M → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧ ∃ U ∈ 𝓝 ((F 0).page (p, t)), ∀ᶠ i in l, ∀ y ∈ U,
        (F (φ i)).field y = v y ∧ v y ⬝ᵥ v y = 1)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    (hs : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) (hK : IsClosed K) (hK0 : c.symm 0 ∉ K)
    (hq : Continuous q) (hqK : ∀ t, ∀ p ∈ points (q t), p ∈ interior K) (hA : IsClosed A)
    (hAK : A ⊆ K)
    (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hz : FollowsPoints l (fun i => (F (φ i)).toExactField) d (F 0).pageMap s univ K
      (tuplePoints q) z)
    (hw : FollowsPoints l (fun i => (F (φ i)).toExactField) d (F 0).pageMap s univ K
      (tuplePoints q) w) {r r' : ℝ} (hr : ∀ p ∈ A, tuplePoints q r p = 0)
    (hr' : ∀ p ∈ A, tuplePoints q r' p = 0)
    (h : ∀ᶠ i in l, (F (φ i)).IsClear d A (z i r) ∧ (F (φ i)).IsClear d A (z i r') ∧
      (F (φ i)).IsClear d A (w i r) ∧ (F (φ i)).IsClear d A (w i r')) :
    ∀ᶠ i in l, HasLogOn (fun p => (F (φ i)).pagePhase d (z i r') (w i r') p /
      (F (φ i)).pagePhase d (z i r) (w i r) p) A := by
  have hs' : 2 - s ∈ Icc (11 / 8 : ℝ) (13 / 8) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hs0 (t : ℝ) : 2 - (s + t * I : ℂ).re = 2 - s := by simp
  have hKp (p) (hp : p ∈ K) : (p, 2 - s) ∈ (F 0).page.source :=
    (F 0).mk_mem_source (fun h => hK0 (h ▸ hp)) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have h1 := hz.hasLogOn_div hw hd hd1 ordConnected_univ hK.isCompact (fun t _ => ⟨?_, ?_⟩)
    (fun t _ p _ h0 => ?_) (fun t _ p hp => ?_) (fun t _ p hp => ?_) (mem_univ r) (mem_univ r') hAK
    hA.isCompact hr hr'
  · filter_upwards [h1, h, hφ] with i h1 ⟨h2, h3, h4, h5⟩ h6
    have h7 (t : ℝ) (p : S) (hp : p ∈ A) : (F 0).pageMap (s + t * I, p) =
        (t, (F (φ i)).page (p, 2 - s)) := by
      have h8 := (F 0).height_eq_zero p fun h8 => disjoint_left.1 hA1 hp h8
      rw [hF.page_eq]
      refine Prod.ext ?_ ?_
      · change (s + t * I : ℂ).im - (F 0).height p = t
        rw [h8]
        simp
      · change (F 0).page (p, 2 - (s + t * I : ℂ).re) = (F 0).page (p, 2 - s)
        rw [hs0]
    have hA0 : c.symm 0 ∉ A := fun h => hK0 (hAK h)
    have h8 := h2.hasLogOn_div h6 hA0 hd1 hd.continuous hA.isCompact h4 hs'
    have h9 := h3.hasLogOn_div h6 hA0 hd1 hd.continuous hA.isCompact h5 hs'
    refine ((h9.mul h1).mul h8.inv).congr fun p hp => ?_
    have h10 := h2.phase_ne_zero h6 hA0 hd1 h4 hp hs'
    have h11 := h3.phase_ne_zero h6 hA0 hd1 h5 hp hs'
    have h12 := h2.pagePhase_ne_zero h6 hA0 hd1 h4 hp
    simp only [h7 _ _ hp]
    field_simp
  · classical
    exact (points (q t)).toFinset.finite_toSet.subset fun p hp =>
      Multiset.mem_toFinset.2 (not_not.1 (tuplePoints_eq_zero.not.1 hp))
  · exact fun p hp => hqK t p (not_not.1 (tuplePoints_eq_zero.not.1 hp))
  · have h2 : Tendsto (fun y : ℝ × S => (q y.1, y.2)) (𝓝[univ ×ˢ K] (t, p)) (𝓝 (q t, p)) :=
      ((hq.comp continuous_fst).prodMk continuous_snd).continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually (isClosed_setOf_snd_mem_points.isOpen_compl.mem_nhds
      (tuplePoints_eq_zero.1 h0))] with y hy using tuplePoints_eq_zero.2 hy
  · have h2 := hG p (fun h => hK0 (h ▸ hp)) _ hs'
    rwa [← hs0 t] at h2
  · exact hF.exists_contMDiffOn_pageMap (q := (s + t * I, p)) (by rw [hs0]; exact hKp p hp)

end SeibergWitten.HeegaardPlug
