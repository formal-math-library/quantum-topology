/-
The energy of stationary solutions whose zeros are near those of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryLabel

/-!
# The energy near a generator

We consider stationary solutions for a large perturbation along a field that is equal to the field
of a plug off the handles. If the zeros of a solution are near the lines of a generator of the Floer
complex, and its spinor is as large as that of a vacuum off these lines, then the energy of the
solution is nearly the action of the generator.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.HasMultiplicities.vanishesAt_back`: points without zeros
  outside the plug.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_abs_energy_sub_le`
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {W : M → Fin 3 → ℝ}
  {τ : M → Fin 3 → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {k : ℕ} {σ : M → ℍ[ℝ]}

omit [RiemannSurface S] in
/-- The limit of stationary solutions vanishes at a point outside the plug if there are no small
spinors nearby. -/
theorem PathSequence.HasMultiplicities.vanishesAt_back [IsManifold 𝓘(ℂ) ω S] {P : PathSequence o}
    {V : Set M} {x : ℕ → MonopoleFloer.Field M} {N : ℂ → S → ℕ∞} {B K : ℂ → ℂ → ℕ∞}
    {Λ : (M → Fin 3 → ℝ) → ℝ} (hΛ : P.HasMultiplicities F G V x N B K Λ) {w : ℂ}
    (hw : (w, 3) ∈ F.back.source) (h3 : (3 : ℝ) ∈ Ioo (5 / 2) (T + 1 / 2))
    (hx : ∀ᶠ q in atTop ×ˢ 𝓝 (F.back (w, 3)),
      3 / 4 ≤ ‖alphaPart (G.field q.2) (P.direction q.2) ((x q.1).2 q.2)‖ ^ 2) :
    G.VanishesAt Λ (F.back (w, 3)) := by
  have hre : (2 - (3 : ℝ) + (0 : ℝ) * I : ℂ).re = -1 := by norm_num
  obtain ⟨h5, h6, h7⟩ := hΛ.hasScreenLimit.back (2 - (3 : ℝ) + (0 : ℝ) * I, w)
    (by rw [hre]; norm_num; exact hw) (by rw [hre]; norm_num)
  have h8 : (F.backMap (2 - (3 : ℝ) + (0 : ℝ) * I, w)).2 = F.back (w, 3) := by
    rw [PlugField.backMap, discMap, hre]
    norm_num
  have h9 : B (2 - (3 : ℝ) + (0 : ℝ) * I) w = 0 := by
    refine (h7.eq_zero_iff h5 h6.map_nhds).2 ?_
    rw [← h8] at hx
    filter_upwards [(tendsto_fst.prodMk (continuousAt_snd.tendsto.comp tendsto_snd)).eventually hx]
      with q hq
    simp only [PathSequence.smallSet, LargeField.smallSet, mem_ofPred_eq, not_lt, alphaPath,
      P.direction_eq]
    rwa [hΛ.isStationaryOn.field_eq, hΛ.isStationaryOn.path_eq]
  obtain ⟨m, hm⟩ := hΛ.exists_hasMultiplicity _ (.inl (.inr (PlugField.back_mem_outside h3)))
  obtain rfl : m = 0 := by exact_mod_cast (hΛ.back_eq (w, 3) hw h3 m hm 0).symm.trans h9
  exact hm.vanishesAt

omit [RiemannSurface S] in
/-- **Nothing outside the plug**: the limit of stationary solutions vanishes outside the plug if off
the zeros of the section of a generator their spinors are as large as those of a vacuum. -/
private theorem hasMultiplicity_zero [IsManifold 𝓘(ℂ) ω S] {P : PathSequence o}
    {x : ℕ → MonopoleFloer.Field M} {N : ℂ → S → ℕ∞} {B K : ℂ → ℂ → ℕ∞} {U : Ultrafilter ℕ}
    {Λ : (M → Fin 3 → ℝ) → ℝ} {ρ : ℕ → ℝ} (hΛ : P.HasCurrent F G W x N B K U Λ)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hx : ∀ n, ∀ z ∈ F.middle, ρ n ≤ ‖σ z‖ →
      √(G.field z ⬝ᵥ G.field z) ≤ ‖(x n).2 z‖ ^ 2 + ρ n)
    (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : F.IsLabelSection G P.direction y k σ) {z : M} (hz : z ∈ F.outside) :
    G.HasMultiplicity Λ 0 z := by
  have hP := hΛ.isStationary
  have hT := hD.lt
  obtain ⟨γ, hγ, rfl⟩ := G.exists_isTrajectory z
  obtain ⟨w, r, -, hr⟩ := h.exists_eq_back hγ hz
  have h3 : (3 : ℝ) ∈ Ioo (5 / 2) (T + 1 / 2) := ⟨by norm_num, by linarith⟩
  obtain ⟨hw, hγw⟩ := hr 3 h3
  -- the section is not zero
  have h1 := F.winding_back _ hw
  have h2 : F.back (w, 3) ∈ F.screen := .inl (.inr (F.mem_slab (by norm_num) h1))
  have h4 := F.screen_subset_middle hT h2
  have h0 : σ (F.back (w, 3)) ≠ 0 := fun h0 => by
    rcases hσ.winding_eq_zero_or _ h2 h0 with h5 | ⟨p, hp, t, ht, h5⟩
    · exact exp_ne_zero _ (h1.symm.trans h5)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hy hp).1
      have h6 := F.winding_page (p, t) (PlugField.mem_page_source_of_mem_Ioo (fun h6 =>
        disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, h6.symm⟩) ht)
      rw [← h5, h1] at h6
      linarith [ht.2, eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [ht.2],
        by linarith [ht.1]⟩) h6]
  -- so there are no small spinors nearby
  have h9 : F.outside ∈ 𝓝 (F.back (w, 3)) := by
    refine (F.back.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      fun q hq => ?_).mem_nhds (mem_image_of_mem _ ⟨mem_univ w, h3⟩)
    rw [F.back_source]
    exact ⟨⟨by linarith [hq.2.1], hq.2.2⟩, fun h => absurd hq.2.1 h.not_gt⟩
  obtain ⟨s, hs, h10⟩ : ∃ s > 0, ∀ᶠ z in 𝓝 (F.back (w, 3)), s < ‖σ z‖ ∧
      G.field z ⬝ᵥ G.field z = 1 ∧ z ∈ F.middle := by
    refine ⟨_, half_pos (norm_pos_iff.2 h0), ?_⟩
    filter_upwards [(hσ.continuousAt _ (h.field_ne_zero h4)).norm.eventually_const_lt
      (half_lt_self (norm_pos_iff.2 h0)), h.eventually_eq h4, h9] with z h5 h6 h7
    exact ⟨h5, h6.2.2.2, .inl (.inr h7)⟩
  refine ((hΛ.isCurrent.isInvariant (fun i => (h.isSimpleZero_lower i).1) fun i =>
    (h.isSimpleZero_upper i).1).vanishesAt_apply hγ (s := 3 + r)
      (hγw ▸ hΛ.vanishesAt_back hw h3 ?_) 0).hasMultiplicity_zero
  filter_upwards [((hP.eventually_norm_sq_le (c := 1 / 16) (by norm_num)).and
    ((hρ.eventually_le_const (show (0 : ℝ) < 1 / 16 by norm_num)).and
      (hρ.eventually_le_const hs))).prod_mk h10] with q hq
  obtain ⟨⟨h11, h12, h13⟩, h14, h15, h16⟩ := hq
  have h17 := h11 _ h15
  have h18 := hx q.1 _ h16 (h13.trans h14.le)
  rw [alphaPath, hP.direction_eq] at h17
  rw [h15, Real.sqrt_one] at h18
  linarith

/-- **The energy of a stationary solution** whose zeros are near those of a generator. -/
theorem PlugField.IsVariant.exists_abs_energy_sub_le [CompactSpace S] {n : M → Fin 3 → ℝ}
    (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) (hε : F.IsFine ε)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : F.IsLabelSection G n y k σ) (hδ : 0 < δ) (C : ℝ) : ∃ R, ∃ δ' > 0, ∀ r ≥ R, ∀ x,
    IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
    VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
      (fun y k => G.form y fun _ => G.frame k y) W x ≤ C →
    F.HasLabel n ε y k x → (∀ z ∈ F.middle, δ' ≤ ‖σ z‖ →
      √(G.field z ⬝ᵥ G.field z) ≤ ‖x.2 z‖ ^ 2 + δ') →
      |VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
        (fun y k => G.form y fun _ => G.frame k y) W x - (F.action y + k)| ≤ g * μ + δ := by
  by_contra! H
  choose r hr x hx hC hL hxσ hE using fun i : ℕ => H (i + 1) (1 / (i + 1)) (by positivity)
  obtain ⟨P, φ, hφ, rfl, N, B, K, Λ, hΛ⟩ := h.exists_hasCurrent hn hn1 hW hWi hr hx hC
    Nat.hyperfilter_le_atTop
  obtain ⟨y', hy', k', -, -, h1, h2⟩ := hΛ.exists_hasLabel_of_outside hD h fun z =>
    hasMultiplicity_zero hΛ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun i => hxσ (φ i)) hD h hy hσ
  obtain ⟨i, hi⟩ := (h2 ε hε).exists
  obtain ⟨rfl, rfl⟩ := h.eq_of_hasLabel hD hn hn1 hε (hx _).smooth hy hy' (hL (φ i)) hi
  obtain ⟨i, hi⟩ := (((hΛ.tendsto_energy _ G.contMDiff_form).sub_const
    (F.action y + k)).abs.eventually_lt_const (h1.trans_lt (lt_add_of_pos_right _ hδ))).exists
  exact (hE (φ i)).not_gt hi

end SeibergWitten.HeegaardPlug
