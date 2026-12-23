/-
Smooth families of monopoles in a set with one monopole at each time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween

/-!
# Smooth families of monopoles

Along a path of data there may be a path of monopoles in a given set. If a smooth family of
monopoles begins in this set, then it stays there, and so it is a path of monopoles, too.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.datum_iff`: equal data have the same properties.
* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.congr`: equal data.
* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.of_isSmoothFamily`: **smooth families.**
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {τ : ℝ → V}

/-- **Data with equal frames, directions and one-forms** have the same properties. -/
theorem datum_iff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {P' : DataPath Y W} {s : V}
    {t : W} (h : P.frame s = P'.frame t) (hd : P.direction = P'.direction)
    (hf : P.form s = P'.form t) (Φ : ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : Y) → TangentSpace (𝓡 3) y) → (MonopoleFloer.Field Y → MonopoleFloer.Field Y) → Prop) :
    Φ (P.isLocalFrameOn s) (P.datum s).field (P.datum s).perturbation ↔
      Φ (P'.isLocalFrameOn t) (P'.datum t).field (P'.datum t).perturbation := by
  have h1 {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (h : e = e')
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) :
      Φ he (fun y => ∑ k, P.direction y k • e k y) (fun _ => (P.form s, 0)) ↔
        Φ he' (fun y => ∑ k, P.direction y k • e' k y) fun _ => (P.form s, 0) := by
    subst h
    rfl
  refine (h1 h _ (P'.isLocalFrameOn t)).trans ?_
  rw [hd, hf]
  rfl

/-- **Equal data** have the same paths of monopoles. -/
theorem IsMonopolePath.congr {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {P' : DataPath Y W}
    {τ' : ℝ → W} {L : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y}
    (h : P.IsMonopolePath τ L z) (hd : P.direction = P'.direction)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.frame (τ t) = P'.frame (τ' t) ∧ P.form (τ t) = P'.form (τ' t)) :
    P'.IsMonopolePath τ' L z := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  refine ⟨fun t ht => ⟨(h.1 t ht).1, ?_⟩, fun t ht k => ?_⟩
  · exact (datum_iff (hP t ht).1 hd (hP t ht).2 fun {e} he u q => (IsMonopole he u q (z t) ∧
      MonopoleFloer.IsNondegenerate he u q (blowUp e (z t))) ∧ ∀ x ∈ L, IsStationary he u q x →
        ∃ γ ∈ gaugeGroup Y, gaugeField he u γ (z t) = x).1 (h.1 t ht).2
  · have h1 := h.2 t ht k
    rwa [show (P.datum (τ 0)).frame = P'.frame (τ' 0) from (hP 0 (by simp)).1] at h1

/-- **A smooth family of monopoles** that begins in the set `L` is a path of monopoles if there is
one in `L`. -/
theorem IsMonopolePath.of_isSmoothFamily {L : Set (MonopoleFloer.Field Y)}
    {ζ z : ℝ → MonopoleFloer.Field Y} (h : P.IsMonopolePath τ L ζ)
    (hL : ∀ x ∈ L, IsSmoothField x → ∃ k, ∃ r > 0, ∀ y, IsSmoothField y →
      fieldNorm (P.datum (τ 0)).frame k (y - x) < r → y ∈ L)
    (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsStationary (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field
      (P.datum (τ t)).perturbation x → (∀ k, ∀ r > 0, ∃ y ∈ L, IsSmoothField y ∧
        fieldNorm (P.datum (τ 0)).frame k (y - x) < r) → x ∈ L)
    (hz : IsSmoothFamily z) (hs : ∀ t ∈ Icc (0 : ℝ) 1, IsStationary (P.isLocalFrameOn (τ t))
      (P.datum (τ t)).field (P.datum (τ t)).perturbation (z t)) (h0 : z 0 ∈ L) :
    P.IsMonopolePath τ L z := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have htend (t : ℝ) (k : ℕ) :
      Tendsto (fun s => fieldNorm (P.datum (τ 0)).frame k (z s - z t)) (𝓝 t) (𝓝 0) := by
    have h1 : IsSmoothFamily fun s => z s - z t :=
      ⟨hz.1.sub (hz.1.comp (contMDiff_const.prodMk contMDiff_snd)),
        hz.2.sub (hz.2.comp (contMDiff_const.prodMk contMDiff_snd))⟩
    have h2 : fieldNorm (P.frame (τ 0)) k ((0 : ℝ) • (0 : MonopoleFloer.Field Y)) = 0 :=
      (fieldNorm_smul (P.isLocalFrameOn (τ 0)) k ⟨contMDiff_const, contMDiff_const⟩ 0).trans
        (by simp)
    have h3 := (continuous_fieldNorm_family (P.isLocalFrameOn (τ 0)) h1 k).tendsto t
    rwa [sub_self, ← zero_smul ℝ (0 : MonopoleFloer.Field Y), h2] at h3
  have h1 : IsClopen {s : Icc (0 : ℝ) 1 | z s ∈ L} := by
    refine ⟨isClosed_iff_frequently.2 fun s hf => ?_, isOpen_iff_eventually.2 fun s hs' => ?_⟩
    · refine hclosed s s.2 _ (hs s s.2) fun k r hr => ?_
      have h2 := ((htend s k).comp (continuous_subtype_val.tendsto s)).eventually_lt_const hr
      obtain ⟨a, ha, ha'⟩ := (hf.and_eventually h2).exists
      exact ⟨z a, ha, (hs a a.2).smooth, ha'⟩
    · obtain ⟨k, r, hr, h2⟩ := hL _ hs' (hs s s.2).smooth
      filter_upwards [((htend s k).comp
        (continuous_subtype_val.tendsto s)).eventually_lt_const hr] with a ha
      exact h2 _ (hs a a.2).smooth ha
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ L := by
    rcases isClopen_iff.1 h1 with h2 | h2 <;> rw [Set.ext_iff] at h2
    · exact absurd h0 (h2 ⟨0, by simp⟩).1
    · exact fun t ht => (h2 ⟨t, ht⟩).2 trivial
  refine ⟨fun t ht => ⟨h2 t ht, ?_⟩, fun t _ k => (htend t k).mono_left nhdsWithin_le_nhds⟩
  obtain ⟨-, h3, h4⟩ := h.1 t ht
  obtain ⟨γ, hγ, h5⟩ := h4 _ (h2 t ht) (hs t ht)
  rw [← h5]
  refine ⟨h3.gaugeField hγ, fun y hy hys => ?_⟩
  obtain ⟨γ', hγ', rfl⟩ := h4 y hy hys
  exact ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hγ',
    (gaugeField_gaugeField (P.datum (τ t)).field_ne_zero hγ' (inv_mem_gaugeGroup hγ) _).symm.trans
      (congrArg (MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field γ')
        (gaugeField_inv_gaugeField (P.datum (τ t)).field_ne_zero hγ _))⟩

end FurtherProofs.MonopoleKnot.DataPath
