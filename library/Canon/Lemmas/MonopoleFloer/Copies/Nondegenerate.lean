/-
Non-degenerate monopoles on a path of isometric copies.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Path
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies

/-!
# Non-degenerate monopoles on a path of isometric copies

An isotopy carries the metric of a three-manifold and the perturbation of the monopole equations.
Paths of monopoles do not leave a given set of pairs.  If the monopoles in it are non-degenerate at
the time zero, then they are so at all times.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsCopied.isNondegenerate`
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- Smooth families of pairs are continuous in all norms. -/
private theorem tendsto_fieldNorm_sub {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (t : ℝ) (k : ℕ) :
    Tendsto (fun s => fieldNorm (P.datum 0).frame k (z s - z t)) (𝓝 t) (𝓝 0) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 : IsSmoothFamily fun s => z s - z t :=
    ⟨hz.1.sub (hz.1.comp (contMDiff_const.prodMk contMDiff_snd)),
      hz.2.sub (hz.2.comp (contMDiff_const.prodMk contMDiff_snd))⟩
  have h2 : fieldNorm (P.frame 0) k ((0 : ℝ) • (0 : MonopoleFloer.Field Y)) = 0 :=
    (fieldNorm_smul (P.isLocalFrameOn 0) k ⟨contMDiff_const, contMDiff_const⟩ 0).trans (by simp)
  have h3 := (continuous_fieldNorm_family (P.isLocalFrameOn 0) h1 k).tendsto t
  rwa [sub_self, ← zero_smul ℝ (0 : MonopoleFloer.Field Y), h2] at h3

variable {L : Set (MonopoleFloer.Field Y)}
  (hL : ∀ x ∈ L, IsSmoothField x → ∃ k, ∃ r > 0, ∀ y, IsSmoothField y →
    fieldNorm (P.datum 0).frame k (y - x) < r → y ∈ L)
  (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x →
      (∀ k, ∀ r > 0, ∃ y ∈ L, IsSmoothField y ∧ fieldNorm (P.datum 0).frame k (y - x) < r) → x ∈ L)
include hL hclosed

/-- Paths of stationary pairs do not leave the set. -/
private theorem mem_iff_mem_zero {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hs : ∀ t, IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation (z t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ L ↔ z 0 ∈ L := by
  have h1 : IsClopen {s : Icc (0 : ℝ) 1 | z s ∈ L} := by
    refine ⟨isClosed_iff_frequently.2 fun s hf => ?_, isOpen_iff_eventually.2 fun s hs' => ?_⟩
    · refine hclosed s s.2 _ (hs s) fun k r hr => ?_
      have h2 := ((tendsto_fieldNorm_sub (P := P) hz s k).comp
        (continuous_subtype_val.tendsto s)).eventually_lt_const hr
      obtain ⟨a, ha, ha'⟩ := (hf.and_eventually h2).exists
      exact ⟨z a, ha, (hs a).smooth, ha'⟩
    · obtain ⟨k, r, hr, h2⟩ := hL _ hs' (hs s).smooth
      filter_upwards [((tendsto_fieldNorm_sub (P := P) hz s k).comp
        (continuous_subtype_val.tendsto s)).eventually_lt_const hr] with a ha
      exact h2 _ (hs a).smooth ha
  rcases isClopen_iff.1 h1 with h2 | h2 <;> rw [Set.ext_iff] at h2
  · exact iff_of_false (h2 ⟨t, ht⟩).1 (h2 ⟨0, by simp⟩).1
  · exact iff_of_true ((h2 ⟨t, ht⟩).2 trivial) ((h2 ⟨0, by simp⟩).2 trivial)

/-- **Copies of non-degenerate monopoles**: if the monopoles in the set are non-degenerate at the
time zero, then they are so at all times. -/
theorem IsCopied.isNondegenerate {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (h : P.IsCopied Φ)
    (h₀ : ∀ x ∈ L, IsStationary (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation x →
      (P.datum 0).IsNondegenerate x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : MonopoleFloer.Field Y}
    (hx : x ∈ L)
    (hxs : IsStationary (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation x) :
    (P.datum t).IsNondegenerate x := by
  obtain ⟨F, -, hF, hF0, -, hFs⟩ := h.exists_pairIso
  obtain ⟨v, hv⟩ := (F t).surjective_variation (x - ((F t).base, 0))
  obtain rfl : (F t).pair v = x := by rw [PairIso.pair, hv, sub_add_cancel]
  have h1 := (hF t).isStationary_pair_iff.1 hxs
  have h2 := mem_iff_mem_zero hL hclosed (hFs v h1.smooth)
    (fun s => (hF s).isStationary_pair_iff.2 h1) ht
  rw [hF0] at h2
  exact (hF t).isNondegenerate_pair_iff.2 (h₀ v (h2.1 hx) h1)

end FurtherProofs.MonopoleKnot.DataPath
