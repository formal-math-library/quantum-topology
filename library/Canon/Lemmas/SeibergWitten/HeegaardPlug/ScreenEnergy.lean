/-
The energy of stationary solutions from their mass on the screen of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OrbitCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The energy from the mass on the screen

All lines of a field that is equal to the field of a plug off the handles meet the screen. If the
masses of stationary solutions on the screen are bounded and their energies are not, then the limit
current, for energies divided by those of the solutions, vanishes near the screen. So it is zero,
but its energy is one.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_screen_mem_nhds`: the lines.
* `SeibergWitten.HeegaardPlug.PlugField.exists_energy_le_of_integral_le`: the energies.
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

namespace PlugField

omit [T2Space M] in
/-- The points of the lines at times between two times are inner points of a slab. -/
theorem slab_mem_nhds_apply {X : Type*} [TopologicalSpace X] {f : OpenPartialHomeomorph (X × ℝ) M}
    {h : X → ℝ} (hf : ∀ q ∈ f.source, F.winding (f q) = exp (2 * π / T * (h q.1 + q.2 * I)))
    {q : X × ℝ} (hq : q ∈ f.source) {s t : ℝ} (ht : q.2 ∈ Ioo s t) : F.slab s t ∈ 𝓝 (f q) := by
  filter_upwards [(f.isOpen_image_source_inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds
    (mem_image_of_mem f ⟨hq, ht⟩)]
  rintro _ ⟨p, hp, rfl⟩
  exact F.mem_slab (Ioo_subset_Icc_self hp.2) (hf p hp.1)

/-- **All lines meet the screen**, in inner points. -/
theorem IsVariant.exists_screen_mem_nhds {G : ExactField o} (h : F.IsVariant A G E μ)
    (hD : IsPlugDiagram a b c T) {γ : ℝ → M} (hγ : G.IsTrajectory γ) (h0 : G.field (γ 0) ≠ 0) :
    ∃ t, F.screen ∈ 𝓝 (γ t) := by
  by_cases h1 : ∃ s, γ s ∈ F.outside
  · obtain ⟨s, hs⟩ := h1
    obtain ⟨w, r, -, hr⟩ := h.exists_eq_back hγ hs
    obtain ⟨h2, h3⟩ := hr 3 ⟨by norm_num, by linarith [hD.lt]⟩
    refine ⟨3 + r, h3 ▸ mem_of_superset (slab_mem_nhds_apply F.winding_back h2 (s := 11 / 4)
      (t := 13 / 4) ⟨by norm_num, by norm_num⟩) fun x hx => .inl (.inr hx)⟩
  by_cases h2 : ∃ t, F.winding (γ t) = 0
  · obtain ⟨t, ht⟩ := h2
    obtain ⟨s, hs⟩ := (F.winding_eq_zero_iff _).1 ht
    have hr := F.short.radius_pos
    refine ⟨t, mem_of_superset ((F.short.isOpen_image F.isFrame (d := F.short.radius / 2)
      (by linarith)).mem_nhds ⟨(s, 0), by simpa using hr, hs.symm⟩) ?_⟩
    rintro _ ⟨p, hp : ‖p.2‖ < _, rfl⟩
    exact .inr ⟨p, hp.le, rfl⟩
  push Not at h1 h2
  obtain ⟨i, j, p, hp, ⟨t, ht⟩, -⟩ := h.exists_mem_range γ hγ h0 h1 h2
  have hpc : p ≠ c.symm 0 := fun h3 =>
    disjoint_left.1 (hD.disjoint_lower i) hp.1 ⟨0, by simp, h3.symm⟩
  exact ⟨t, ht ▸ mem_of_superset (slab_mem_nhds_apply F.winding_page (q := (p, 3 / 2))
    (mem_page_source_of_mem_Ioo hpc ⟨by norm_num, by norm_num⟩) (s := 11 / 8) (t := 13 / 8)
      ⟨by norm_num, by norm_num⟩) fun x hx => .inl (.inl hx)⟩

end PlugField

/-- **The energy is bounded by the mass on the screen**, which all lines meet. -/
theorem PlugField.exists_energy_le_of_integral_le [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (hD : IsPlugDiagram a b c T) {G : ℝ → ExactField o} (hG : IsMildPath G)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ}
    {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (C : ℝ) : ∃ C' R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      ∫ z in F.screen, r * ‖spinorVector (n z) (x.2 z) - (G s).field z‖
          ∂frameVolume (G s).frame ≤ C →
        VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ C' := by
  by_contra! H
  choose s hs r hr x hx hC hE using fun i : ℕ => H (i + 1) (i + 1)
  obtain ⟨k, hkE⟩ : ∃ k : ℕ → ℝ, ∀ i, VortexLine.energy (G (s i)).isFrame
      (fun y => (G (s i)).vector (n y) y) (fun y k => (G (s i)).form y fun _ => (G (s i)).frame k y)
        (W (s i)) (x i) = k i := ⟨_, fun _ => rfl⟩
  simp only [hkE] at hE
  have hk0 (i : ℕ) : 1 ≤ k i := (le_add_of_nonneg_left i.cast_nonneg).trans (hE i).le
  have hi : Tendsto (fun i : ℕ => (i : ℝ) + 1) (hyperfilter ℕ) atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_left
      Nat.hyperfilter_le_atTop
  have hk := (tendsto_atTop_mono (fun i => (hE i).le) hi).inv_tendsto_atTop
  obtain ⟨s₀, hs₀, hss₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map s) (le_principal_iff.2 (mem_map.2 (univ_mem' hs)))
  obtain ⟨Λ, hΛ, hΛt⟩ := hG.exists_isCurrent_inv_mul hn hn1 hW
    (fun s hs => (h s hs).isSimpleZero_lower) (fun s hs => (h s hs).isSimpleZero_upper)
    (h s₀ hs₀).injective_zero (fun s hs => (h s hs).eq_of_field_eq_zero) hs hss₀
    (tendsto_atTop_mono hr hi) hk0 hk (J' := Empty) (y' := Empty.elim) (z' := Empty.elim) (by simp)
    hx (E := 1) fun i => ((hkE i).trans (mul_one _).symm).le
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  have h1 := (hΛ.isInvariant Empty.rec Empty.rec).eq_sum (J := Empty) (n := Empty.elim)
    (D := Empty.elim) (c := Empty.elim) Empty.rec fun γ hγ hγ0 => by
      obtain ⟨t, ht⟩ := (h s₀ hs₀).exists_screen_mem_nhds hD hγ hγ0
      refine ⟨t, ExactField.VanishesAt.hasMultiplicity_zero ⟨_, ht, fun η hη hηF => ?_⟩⟩
      obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
        hη.contMDiff.continuous.continuousOn
      refine tendsto_nhds_unique (hΛt _ (isSmoothFunctionFamily_const hη.contMDiff))
        (squeeze_zero_norm (fun i => ?_) (by simpa using hk.mul_const (b * (B + C))))
      have h1 := ExactField.abs_energy_le_setIntegral hn hn1 (hB _ (hs i)).1
        hη.contMDiff.continuous (fun y => hb y trivial) (U := F.screen)
        (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hηF h))
        ((add_nonneg i.cast_nonneg zero_le_one).trans (hr i)) (hx i)
      have hki := inv_nonneg.2 (zero_le_one.trans (hk0 i))
      rw [norm_mul, Real.norm_of_nonneg hki]
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hB _ (hs i)).2 (hC i)) ((norm_nonneg _).trans (hb (γ t) trivial)))) hki
  have h2 := (hΛt _ hG.isSmoothFunctionFamily_form).congr fun i => by
    rw [hkE, inv_mul_cancel₀ (zero_lt_one.trans_le (hk0 i)).ne']
  rw [hΛ.eq_sum_integral (h s₀ hs₀).hasMildZeros Empty.rec h1.1] at h2
  simpa using tendsto_nhds_unique tendsto_const_nhds h2

end SeibergWitten.HeegaardPlug
