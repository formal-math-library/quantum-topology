/-
A compact set meeting every gauge orbit of zeros on the slice, and finite sets of representatives.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Gauge
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.Invariance.CompactPiece
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance

/-!
# Orbits of zeros on the slice

Gauge equivalence of configurations of the slice preserves the zeros of the family.  Over a
compact set of parameters a compact set of zeros meets every orbit, and at a parameter with
finitely many monopoles modulo gauge the slice contains one zero in each orbit, the signs of
which sum to the count.

## Main results

* `SeibergWitten.PathData.family_eq_zero_of_gaugeEquivalent`: the zeros are invariant.
* `SeibergWitten.PathData.exists_compactPiece`: the compact set.
* `SeibergWitten.PathData.exists_slice_representatives`: the representatives.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} (P : PathData he u)

namespace PathData

/-- **The zeros are invariant under gauge equivalence.** -/
theorem family_eq_zero_of_gaugeEquivalent (hE : finrank ℝ E = 3) {t : ℝ}
    {x y : coclosedSlice he} (hxy : GaugeEquivalent he u x.1 y.1) (hx : P.family (t, x) = 0) :
    P.family (t, y) = 0 := by
  obtain ⟨T, hT⟩ := exists_configurationTransport he (P.isFrame t)
  have h := (gaugeEquivalent_iff_of_transportJet he (P.isFrame t) P.base_regular
    (P.field_regular t) (P.direction_eq t) (hT x.1) (hT y.1)).1 hxy
  exact (P.family_eq_zero_iff_isMonopole hE (z := (t, y)) (hT y.1)).2
    ((h.isMonopole_iff hE).1 ((P.family_eq_zero_iff_isMonopole hE (z := (t, x)) (hT x.1)).1 hx))

/-- **A compact set of zeros meeting every orbit** over a compact set of parameters. -/
theorem exists_compactPiece (hE : finrank ℝ E = 3)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) {S : Set ℝ} (hS : IsCompact S) :
    ∃ K : Set (ℝ × coclosedSlice he), IsCompact K ∧
      (∀ z ∈ K, z.1 ∈ S ∧ P.family z = 0) ∧
      ∀ z : ℝ × coclosedSlice he, z.1 ∈ S → P.family z = 0 →
        ∃ y, GaugeEquivalent he u z.2.1 y.1 ∧ (z.1, y) ∈ K := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨π, hπ⟩ := exists_harmonicCoordinates hh
  obtain ⟨Pj, hPj⟩ := Manifold.SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨R, hR⟩ :=
    exists_gaugeEquivalent_coclosed_coordinates_le hPj hE P.base_regular hh horth hexp hπ
  refine ⟨{z | z.1 ∈ S ∧ ‖π (Pj z.2.1)‖ ≤ R ∧ P.value z = 0},
    isCompact_slice_zeros hE he P.isFrame P.direction_eq hA P.base_regular.1 P.base_regular.2
      hexp hπ hPj P.contDiff_lin.continuous P.lin_eq P.contDiff_quad P.quad_eq
      P.contDiff_const.continuous P.const_eq (fun t f c hc hz => (P.monopole_iff t f c hc).2 hz)
      hS R,
    fun z hz => ⟨hz.1, (P.family_eq_zero_iff hE).2 hz.2.2⟩, fun z hzS hz => ?_⟩
  obtain ⟨f, hzf, hf, hle⟩ := hR z.2.1
  refine ⟨⟨f, mem_coclosedSlice.2 hf⟩, hzf, hzS, hle, ?_⟩
  exact (P.family_eq_zero_iff hE).1
    (P.family_eq_zero_of_gaugeEquivalent hE (y := ⟨f, mem_coclosedSlice.2 hf⟩) hzf hz)

/-- **Representatives on the slice.**  At a parameter at which finitely many configurations meet
every orbit of monopoles, finitely many zeros of the slice meet every orbit of zeros exactly once,
and the count is the sum of their signs. -/
theorem exists_slice_representatives (hE : finrank ℝ E = 3) (t : ℝ)
    (hfin : ∃ R : Finset (Configuration (P.isFrame t)), ∀ c : Configuration (P.isFrame t),
      IsMonopole (P.isFrame t) (P.field t) (P.pert t) c →
        ∃ r ∈ R, GaugeEquivalent (P.isFrame t) (P.field t) c r)
    {T : Configuration he ≃L[ℝ] Configuration (P.isFrame t)}
    (hT : ∀ c, ∀ᵐ x ∂frameVolume (P.frame t),
      (T c).1 x = transportJet he (P.frame t) x (c.1 x)) :
    ∃ Ra : Finset (coclosedSlice he), (∀ r ∈ Ra, P.family (t, r) = 0) ∧
      (∀ x, P.family (t, x) = 0 → ∃! r, r ∈ Ra ∧ GaugeEquivalent he u x.1 r.1) ∧
      ∀ n, IsMonopoleCount (P.isFrame t) (P.field t) (P.pert t) n ↔
        n = ∑ r ∈ Ra, monopoleSign (P.isFrame t) (P.field t) (T r.1) := by
  classical
  obtain ⟨R, hR, hRu⟩ := exists_representatives hE (P.field_regular t) hfin
  have htr : ∀ c d : Configuration he, GaugeEquivalent he u c d ↔
      GaugeEquivalent (P.isFrame t) (P.field t) (T c) (T d) := fun c d =>
    gaugeEquivalent_iff_of_transportJet he (P.isFrame t) P.base_regular (P.field_regular t)
      (P.direction_eq t) (hT c) (hT d)
  obtain ⟨Pj, hPj⟩ := Manifold.SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  choose g hg hgco using fun c : Configuration he =>
    exists_gaugeEquivalent_coclosed hPj hE P.base_regular c
  set y : Configuration (P.isFrame t) → coclosedSlice he := fun r =>
    ⟨g (T.symm r), mem_coclosedSlice.2 (hgco (T.symm r))⟩
  have hy : ∀ r, GaugeEquivalent (P.isFrame t) (P.field t) r (T (y r).1) := fun r => by
    simpa [y] using (htr (T.symm r) (y r).1).1 (hg (T.symm r))
  have hinj : Set.InjOn y R := fun r hr r' hr' he' =>
    (hRu r (hR r hr)).unique ⟨hr, gaugeEquivalent_refl_of_compactSpace (P.field_regular t) r⟩
      ⟨hr', (hy r).trans hE (he' ▸ (hy r').symm)⟩
  refine ⟨R.image y, fun r hr => ?_, fun x hx => ?_, fun n => ?_⟩
  · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hr
    exact (P.family_eq_zero_iff_isMonopole hE (z := (t, y r₀)) (hT _)).2
      (((hy r₀).isMonopole_iff hE).1 (hR r₀ hr₀))
  · obtain ⟨r, ⟨hr, hxr⟩, hu⟩ :=
      hRu (T x.1) ((P.family_eq_zero_iff_isMonopole hE (z := (t, x)) (hT _)).1 hx)
    refine ⟨y r, ⟨Finset.mem_image_of_mem y hr, (htr _ _).2 (hxr.trans hE (hy r))⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hs
    rw [hu r' ⟨hr', ((htr _ _).1 hxs).trans hE (hy r').symm⟩]
  · rw [isMonopoleCount_iff_eq_sum (P.field_regular t)
      (fun c c' _ _ hc => (hc.monopoleSign_eq hE).symm) hR hRu n, Finset.sum_image hinj]
    exact Iff.of_eq (congrArg (n = ·) (Finset.sum_congr rfl fun r _ =>
      ((hy r).monopoleSign_eq hE).symm))

end PathData

end SeibergWitten

end
