/-
The linearised equation along the surface of lines and a page is invertible.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FreePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.SeparateParts

/-!
# The surface of lines and a page is invertible

The map `U` counts solutions whose spinors vanish along the lines of a generator and along a page
outside the plug. The lines and the page are separate parts of the surface. Along the lines the
linearised equation is invertible, and along the page up to two clocks.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isInvertible_plane`: the surface of lines and a page.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.MovingPath SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Real RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The surface of lines and a page is invertible**: along it the linearised equation can be
solved, and its adjoint up to two clocks, if the handles are small and the barriers are high. The
bound `K₂` does not depend on the size of the handles and the height of the barriers. -/
theorem exists_isInvertible_plane (M S : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (g : ℕ) : ∃ l₀ : ℝ, ∀ {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {x : SymmetricProductSpace S g}
    {X : Fin g ⊕ Fin g → ℂ → ℂ}, IsPlugDiagram a b c T →
    (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
    IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun _ => x) X →
    HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun _ => x) X →
    HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun _ => x) X ![] ![] → l₀ ≤ l →
    ∀ {σ₀ : ℂ}, σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2) →
    ∀ {b₀ : Fin 2 → ℝ → ℝ} {f : Fin 2 → M → ℝ} {f₀ : M → ℝ}, (∀ i, ContDiff ℝ ∞ (b₀ i) ∧
      HasCompactSupport (b₀ i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i) ∧
      IsPlaneTest univ (clockDensity (F.planeMap σ₀) (b₀ i) (f i) f₀) ∧
      ∀ p ∈ tsupport (b₀ i) ×ˢ tsupport (f i), ∃ z : ℂ, z.im ∈ Ioo (5 / 2) (T + 1 / 2) ∧
        F.winding p.2 = exp (2 * π / T * z)) → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ →
      LinearIndependent ℝ (fun i => ∫ z, clockDensity (F.planeMap σ₀) (b₀ i) (f i) f₀ z) →
    ∃ C, ∃ t > 0, ∀ {A : Set M} {H' : Handle w d} {μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B},
      H.IsRaised H' a₁ b₁ → t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → 0 < μ → μ ≤ t → μ ≤ ε → 0 < η →
      H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
      ∀ (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
        {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}, N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ Y →
      (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
      IsClosed (N.surface (fun _ => x) ξ) →
      ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet N.isFrame u (Fin g ⊕ Fin g)}
        {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : M → Fin 3 → ℝ} {h : M → ℝ} {ρ : ℝ}
        {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k : ℕ} {a' : Fin (k + 1) → ℂ → ℂ}
        {σ : ℝ → M → ℍ[ℝ]}, G.IsFilled V v h → IsOpen W → St.carrier ⊆ W →
      (∀ p ∈ N.surface (fun _ => x) ξ, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
      (∀ j, (∀ y ∉ A, χ j y = 0) ∧
        ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) →
      (∀ t ∈ Ioo (5 / 2) (T + 1 / 2), (∀ y ∈ F.slice t, y ∉ W ∧ y ∉ A) ∧
        (∀ p ∈ N.surface (fun _ => x) ξ, p.2 ∉ F.slice t) ∧
        ∀ᶠ y in 𝓝ˢ (F.slice t), v y = F.field y ∧ ∀ k, N.frame k y = F.frame k y) →
      let T' (_ : Unit) : LinearTube N.frame := (F.short.congr hFN).shrink hρ hρF
      St.HasSurface (fun _ => v) (fun _ => h) T' (fun _ => k) (fun _ => k) (fun _ => k + 1)
        (fun _ => F.short.rotation 0) V (N.surface (fun _ => x) ξ ∪ F.plane σ₀) (fun _ _ _ => 0)
        (fun _ => a') σ →
      St.IsInvertibleWith χ (fun _ => v) T' (fun _ => k) (fun _ => k) (fun _ => k + 1) σ b₀
        (fun i => gradientForm N.frame (f i) f₀) C := by
  obtain ⟨l₀, h1⟩ := exists_isSolvable_surface M S g (show (0 : ℝ) < 1 / 10 by norm_num)
  refine ⟨l₀, fun {o ι a b c thin T L w d F H P ν ε δ K κ ℓ l a₀ a₁ b₁ x X} hD hF h hden hdual hl σ₀
    hσ₀ b₀ f f₀ hf hf₀ hind => ?_⟩
  have hT := hD.lt
  have hT0 : 0 < T := by linarith
  -- the points over the pages outside the plug
  set U : Set M := {y | ∃ z : ℂ, z.im ∈ Ioo (5 / 2) (T + 1 / 2) ∧
    F.winding y = exp (2 * π / T * z)} with hU'
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun y ⟨z, hz, hy⟩ => by
    have h2 : HasStrictDerivAt (fun z : ℂ => exp (2 * π / T * z))
      (exp (2 * π / T * z) * (2 * π / T * 1)) z :=
        ((hasStrictDerivAt_id z).const_mul _).cexp
    have h3 : (fun z : ℂ => exp (2 * π / T * z)) ''
        {z | z.im ∈ Ioo (5 / 2) (T + 1 / 2)} ∈ 𝓝 (F.winding y) := by
      rw [hy, ← h2.map_nhds_eq (by simp [ofReal_ne_zero.2 hT0.ne', Real.pi_ne_zero])]
      exact Filter.image_mem_map ((isOpen_Ioo.preimage continuous_im).mem_nhds hz)
    filter_upwards [F.contMDiff_winding.continuous.continuousAt.eventually h3] with y ⟨z', hz', hy⟩
    exact ⟨z', hz', hy.symm⟩
  have hUs (y : M) (hy : y ∈ U) :
      F.winding y ≠ 0 ∧ ∃ s ∈ Ioo (5 / 2) (T + 1 / 2), y ∈ F.slice s := by
    obtain ⟨z, hz, h2⟩ := hy
    refine ⟨h2 ▸ exp_ne_zero _, z.im, hz, Real.exp (2 * π / T * z.re), (Real.exp_pos _).le, ?_⟩
    rw [h2, ofReal_exp, ← exp_add]
    congr 1
    nth_rw 1 [← re_add_im z]
    push_cast
    ring
  have hb0 (i : Fin 2) : ∃ s, s ∈ tsupport (b₀ i) := by
    by_contra! h2
    refine hind.ne_zero i (integral_eq_zero_of_ae (.of_forall fun z => ?_))
    simp [clockDensity, image_eq_zero_of_notMem_tsupport (h2 _)]
  have hfU (i : Fin 2) (y : M) (hy : y ∈ tsupport (f i)) : y ∈ U := by
    obtain ⟨s, hs⟩ := hb0 i
    exact (hf i).2.2.2.2 (s, y) ⟨hs, hy⟩
  obtain ⟨K₁, L₁, t₁, ht₁, h1⟩ := h1 hD h hden hl ![] ![]
  obtain ⟨K₂, L₂, h2⟩ := F.exists_isSolvablePart_plane hσ₀ hD.closedBall_subset hT hD.irrational
    (fun i => (hf i).2.2.2.1) hind (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨N₀, hN₀, hfree⟩ := F.exists_freeClocks_plane hσ₀ hT (fun i => (hf i).2.2.2.1) hind
  set K₀ := |K₁| + |K₂|
  have hK₀ : 0 ≤ K₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨K₃, C₃, hK₃, hfree⟩ := hfree (1 / (240 * (1 + N₀ * K₀))) (by positivity)
  set K' := K₀ + 2 * K₃ * (1 + N₀ * K₀)
  have hK' : K₀ ≤ K' := le_add_of_nonneg_right (by positivity)
  -- the clocks live at bounded times and away from the short orbit
  obtain ⟨t₀, ht₀, hb, hw⟩ : ∃ t₀ > 0, (∀ i, ∀ s ∈ tsupport (b₀ i), |s| < t₀⁻¹) ∧
      ∀ i, ∀ y ∈ tsupport (f i), t₀ < ‖F.winding y‖ := by
    obtain ⟨C, hC⟩ := (isCompact_iUnion fun i => (hf i).2.1).isBounded.exists_norm_le
    obtain ⟨w₀, hw₀, hw₀'⟩ := (isCompact_iUnion fun i =>
      (isClosed_tsupport (f i)).isCompact).exists_forall_le'
        F.contMDiff_winding.continuous.norm.continuousOn (a := 0) fun y hy => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          exact norm_pos_iff.2 (hUs y (hfU i y hi)).1
    refine ⟨min (w₀ / 2) (|C| + 1)⁻¹, by positivity, fun i s hs => ?_, fun i y hy => ?_⟩
    · refine lt_of_lt_of_le ?_ (le_inv_of_le_inv₀ (by positivity) (min_le_right _ _))
      linarith [hC s (mem_iUnion.2 ⟨i, hs⟩), le_abs_self C, Real.norm_eq_abs s]
    · exact (min_le_left _ _).trans_lt ((half_lt_self hw₀).trans_le
        (hw₀' y (mem_iUnion.2 ⟨i, hy⟩)))
  obtain ⟨t, ht, htt₀, htt₁, htC, htw⟩ : ∃ t > 0, t ≤ t₀ ∧ t ≤ t₁ ∧ t ≤ (|C₃| + 1)⁻¹ ∧
      t ≤ Real.exp (2 * π / T * (σ₀.re - C₃)) :=
    ⟨min t₀ (min t₁ (min (|C₃| + 1)⁻¹ (Real.exp (2 * π / T * (σ₀.re - C₃))))), by positivity,
      by simp⟩
  refine ⟨K', t, ht, fun {A H' μ B η N} hHH hHt hμ hμt hμε hη' hB hA hH hFN G ξ Y hG hξ hΓ u St χ V
    W v m ρ hρ hρF k a' σ hGV hW hStW hξW hχ hs => ?_⟩
  intro T' hσ
  set Γ := N.surface (fun _ => x) ξ
  have hn {p : ℝ × M} (hp : p ∈ F.plane σ₀) :
      ‖F.winding p.2‖ = Real.exp (2 * π / T * (σ₀.re - p.1)) := by
    rw [PlugField.mem_plane_iff.1 hp, norm_exp_time]
  have hpl {p : ℝ × M} (hp : p ∈ F.plane σ₀) : p.2 ∈ F.slice σ₀.im :=
    PlugField.mem_slice_of_mem_plane hp
  -- the lines and the page are separate
  obtain ⟨f', hf', hf'', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (hΓ.union (isClosed_eq (F.contMDiff_winding.continuous.comp continuous_snd)
      continuous_const)) (PlugField.isClosed_plane (F := F) (σ := σ₀))
      (disjoint_left.2 fun p hp hp' => by
        obtain hp | hp := hp
        · exact (hs _ hσ₀).2.1 p hp (hpl hp')
        · have h3 := hn hp'
          rw [show F.winding p.2 = 0 from hp, norm_zero] at h3
          exact (Real.exp_pos _).ne h3)
  have hfc : Continuous f' := f'.contMDiff.continuous
  let C : Fin 2 → Set (ℝ × M) := ![{p | f' p ≤ 1 / 3}, {p | 2 / 3 ≤ f' p}]
  have hC₀ : IsClosed (C 0) := isClosed_le hfc continuous_const
  have hC₁ : IsClosed (C 1) := isClosed_le continuous_const hfc
  have hΓC (p : ℝ × M) (hp : p ∈ Γ ∨ F.winding p.2 = 0) : p ∈ C 0 := by
    have h3 : f' p = 0 := hf'.self_of_nhdsSet p hp
    exact h3.trans_le (by norm_num)
  have hQC (p : ℝ × M) (hp : p ∈ F.plane σ₀) : p ∈ C 1 := by
    have h3 : f' p = 1 := hf''.self_of_nhdsSet p hp
    exact (by norm_num : (2 / 3 : ℝ) ≤ 1).trans_eq h3.symm
  have hCC (p : ℝ × M) (hp : p ∈ C 0) : p ∉ C 1 := fun hp' => by
    have h3 : f' p ≤ 1 / 3 := hp
    have h4 : 2 / 3 ≤ f' p := hp'
    linarith
  -- the clocks
  have hη (i : Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (gradientForm N.frame (f i) f₀) :=
    contMDiff_gradientForm (hf i).2.2.1 hf₀ N.isFrame
  have hηs (i : Fin 2) : tsupport (gradientForm N.frame (f i) f₀) ⊆ tsupport (f i) :=
    closure_mono fun y hy h0 => hy (by
      funext k
      simp [gradientForm, h0])
  have hδ : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_pos (by norm_num)
  set L₀ := |L₁| + |L₂|
  obtain ⟨l₁, h3⟩ := hG.exists_isSetting (b₀ := b₀) (θ := fun i => gradientForm N.frame (f i) f₀) hD
    hF h hHH hHt hμ hμt hμε hη' hB hA hH hFN hξ (fun _ => hGV) hW hStW hξW (fun j => (hχ j).2)
    (C := C 0) (O := {p | f' p < 1 / 2}) (fun p hp => ⟨((hs _ hσ₀).1 _ (hpl hp)).1, hn hp⟩) hC₀
    (isOpen_lt hfc continuous_const) (fun p (hp : f' p ≤ 1 / 3) => show f' p < 1 / 2 by linarith)
    (disjoint_left.2 fun p (hp : f' p < 1 / 2) hp' => by
      have h3 : 2 / 3 ≤ f' p := hQC p hp'
      linarith) hΓC hσ (fun i => ⟨(hf i).2.1, fun y hy => by
        obtain ⟨h3, s, hs', h4⟩ := hUs y (hfU i y (hηs i hy))
        exact ⟨h3, ((hs s hs').1 y h4).1, fun j => (hχ j).1 y ((hs s hs').1 y h4).2⟩⟩) (L₀ := L₀)
  refine ⟨l₁, fun l' L' hl' hL' => ?_⟩
  obtain ⟨S₀, h3⟩ := h3 l' L' hl' hL'
  refine ⟨S₀, fun S' hS' => ?_⟩
  obtain ⟨r₀, hr₀, h3⟩ := h3 S' hS'
  refine ⟨r₀, hr₀, fun r c' d' σ' P' B' foot R' hr hr' => ?_⟩
  intro Ω hσ' hσσ'
  obtain ⟨J, W', Z, Z', hZ, hset, hJ, hJ', hDJ, hs', hZc, hZJ, hQ1, hQ2, hQ3, hσ0⟩ :=
    h3 r c' d' σ' P' B' foot R' hr hr' hσ' hσσ'
  have hZΩ := hZ.subset_interior
  -- the equation along the lines
  obtain ⟨hZ1, hZ2⟩ : IsSolvable N.isFrame u (fun _ => v) σ' P' B' d' foot
      (curveRegion σ' d' foot (Z ∩ C 0)) (curveRegion σ' d' foot (Z' ∩ C 0)) K₀ (1 / 10) ∧
      ∀ q : Fin 0 → ℝ → M → ℍ[ℝ], IsDualSolvable N.isFrame u (fun _ => v) σ' P' B' d' foot q
        (curveRegion σ' d' foot (Z' ∩ C 0)) (curveRegion σ' d' foot (Z ∩ C 0))
        (curveRegion σ' d' foot (Z' ∩ C 0)) K' (1 / 4) := by
    set D := hset.setting
    have e0 : Z ∩ C 0 ⊆ D.region := inter_subset_inter_left _ hZ.subset
    obtain ⟨e1, e2⟩ := h1 (D.ofLE htt₁) J (Z ∩ C 0) hJ hJ' hDJ hs' (hZc.inter hC₀) e0 fun p hp h0 =>
      ⟨(hZJ p hp h0).1, fun hpF => (Icc_subset_Icc (by linarith [le_abs_self L₁, abs_nonneg L₂])
        (by linarith [le_abs_self L₁, abs_nonneg L₂])).trans ((hZJ p hp h0).2 hpF)⟩
    have e3 := D.isDiscSection.isCurveSetting
    have e4 : |K₁| ≤ K₀ := le_add_of_nonneg_right (abs_nonneg _)
    have e5 := And.intro (hZc.inter hC₀) (e0.trans D.region_subset)
    exact ⟨e1.of_le e3 e5 e4 hδ.le, fun q => (e2 hdual q fun i => i.elim0).mono e3 e5
      ⟨D.isClosed_region, D.region_subset⟩ (e4.trans hK') (hδ.trans_le (by norm_num))⟩
  have hpv (p : ℝ × M) (hp : p ∈ F.plane σ₀) :
      ∀ᶠ x in 𝓝 p, v x.2 = F.field x.2 ∧ ∀ k, N.frame k x.2 = F.frame k x.2 :=
    continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 (hs _ hσ₀).2.2 _ (hpl hp))
  -- the clocks see the page
  let O : Set (ℝ × M) := {p | (|p.1| < t₀⁻¹ ∧ t₀ < ‖F.winding p.2‖) ∧ p.2 ∈ U}
  have hO : IsOpen O := ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt
    continuous_const (F.contMDiff_winding.continuous.comp continuous_snd).norm)).inter
      (hU.preimage continuous_snd)
  have hbO (i : Fin 2) : tsupport (b₀ i) ×ˢ tsupport (f i) ⊆ O := fun p hp =>
    ⟨⟨hb i _ hp.1, hw i _ hp.2⟩, hfU i _ hp.2⟩
  have hOZ (p : ℝ × M) (hp : p ∈ O) : p ∈ Z' := by
    obtain ⟨-, s, hs', h4⟩ := hUs _ hp.2
    exact hQ3 p ((hs s hs').1 _ h4).1 (hp.1.1.le.trans (inv_anti₀ ht htt₀))
      (htt₀.trans hp.1.2.le)
  have hOσ (p : ℝ × M) (hp : p ∈ O) (h0 : σ' p.1 p.2 = 0) : p ∈ F.plane σ₀ := by
    obtain ⟨h4, s, hs', h5⟩ := hUs _ hp.2
    exact (((hσ0 p (hOZ p hp)).1 h0).resolve_right fun h6 => h4 h6.2).resolve_left
      fun h6 => (hs s hs').2.1 p h6 h5
  -- the equation along the page
  obtain ⟨h4, h5⟩ := h2 (he := N.isFrame) hσ' (hZ.isClosed.inter hC₁)
    (inter_subset_left.trans hZΩ) hJ hJ' hFN fun p hp hpJ => ⟨⟨hQ1 p hp hpJ, hQC p hp⟩,
      (hσ0 p (hQ1 p hp hpJ)).2 (.inl (.inr hp)), hpv p hp⟩
  have hn' := contMDiff_direction N.isFrame u hσ'.contMDiff_field hσ'.field_ne_zero
  have hq (i : Fin 2) := isTestField_clockNormal (he := N.isFrame) (u := u) (v := fun _ => v)
    hσ'.isNormalSection.contMDiff hn' hσ'.contMDiff (hf i).1 (hf i).2.1 (hη i)
  have hqf (i : Fin 2) (φ : ℝ → M → ℍ[ℝ]) (z : ℂ → ℂ) (hφ : IsTestField univ φ) :=
    F.curveIntegral_clockNormal (h := z) hσ₀ hT hσ' (hf i).1 (hf i).2.1 (hf i).2.2.1 hf₀ hO (hbO i)
      hOσ (fun p hp => ⟨hZΩ (hOZ p hp.2), (hσ0 p (hOZ p hp.2)).2 (.inl (.inr hp.1)), hpv p hp.1⟩)
        (hf i).2.2.2.1.hasCompactSupport hφ.1.continuous
  have h5 := h5 _ fun i => ⟨hq i, hqf i⟩
  -- the two parts
  let Z₁ (j : Fin 2) : Set (ℝ × M) := Z ∩ C j
  let Z₂ (j : Fin 2) : Set (ℝ × M) := Z' ∩ C j
  have hC (j : Fin 2) : IsClosed (C j) := by
    fin_cases j
    exacts [hC₀, hC₁]
  have hZ₁ (j : Fin 2) : IsClosed (Z₁ j) ∧ Z₁ j ⊆ Z₂ j :=
    ⟨hZc.inter (hC j), inter_subset_inter_left _ hZ.subset⟩
  have hZ₂ (j : Fin 2) : IsClosed (Z₂ j) ∧ Z₂ j ⊆ interior Ω :=
    ⟨hZ.isClosed.inter (hC j), inter_subset_left.trans hZΩ⟩
  have hd : Disjoint (Z₂ 0) (Z₂ 1) := disjoint_left.2 fun p hp hp' => hCC p hp.2 hp'.2
  have hE (p : ℝ × M) (hp : p ∈ Z₁ 1) (h0 : σ' p.1 p.2 = 0) :
      p ∈ F.plane σ₀ ∧ Icc (p.1 - L₂) (p.1 + L₂) ⊆ J := by
    have h6 : p ∈ F.plane σ₀ := by
      obtain (h6 | h6) | h6 := (hσ0 p (hZ.subset hp.1)).1 h0
      exacts [absurd hp.2 (hCC p (hΓC p (.inl h6))), h6, absurd hp.2 (hCC p (hΓC p (.inr h6.2)))]
    exact ⟨h6, (Icc_subset_Icc (by linarith [le_abs_self L₂, abs_nonneg L₁])
      (by linarith [le_abs_self L₂, abs_nonneg L₁])).trans (hQ2 p hp.1 h6)⟩
  have hK : |K₂| ≤ K₀ := le_add_of_nonneg_left (abs_nonneg _)
  have hZ₁' := And.intro (hZ₁ 1).1 ((hZ₁ 1).2.trans (hZ₂ 1).2)
  have hqZ (i : Fin 2) (t : ℝ) (y : M) (h0 : σ' t y = 0) (hi : clockNormal N.isFrame u (fun _ => v)
      σ' (b₀ i) (gradientForm N.frame (f i) f₀) t y ≠ 0) : (t, y) ∈ Z₂ 1 := by
    obtain ⟨h6, h7⟩ := mem_tsupport_of_clockNormal_ne_zero hi
    have h8 : (t, y) ∈ O := hbO i ⟨subset_tsupport _ h6, hηs i h7⟩
    exact ⟨hOZ _ h8, hQC _ (hOσ _ h8 h0)⟩
  -- the clocks are free
  obtain ⟨η', w', hη', hw', hηN, hqη⟩ := hfree (he := N.isFrame) hσ' (hZ₂ 1).1 (hZ₂ 1).2
    (fun p hp hpC => by
      have h6 := le_inv_of_le_inv₀ ht htC
      have h7 : p ∈ Z' := hQ3 p ((hs _ hσ₀).1 _ (hpl hp)).1 (by linarith [le_abs_self C₃])
        (htw.trans (hn hp ▸ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.1 hpC).2]) (by positivity))))
      exact ⟨⟨h7, hQC p hp⟩, (hσ0 p h7).2 (.inl (.inr hp)), hpv p hp⟩)
    (fun i => clockNormal N.isFrame u (fun _ => v) σ' (b₀ i) (gradientForm N.frame (f i) f₀))
      fun i => ⟨hq i, imQ_mul_clockNormal (fun y => dotProduct_direction_self N.isFrame u
        (hσ'.field_ne_zero y)) hσ'.dotProduct_self, hqZ i, hqf i⟩
  have hmem (p : ℝ × M) (hp : p ∈ Z') (h0 : σ' p.1 p.2 = 0) : p ∈ C 0 ∨ p ∈ C 1 := by
    obtain (h6 | h6) | h6 := (hσ0 p hp).1 h0
    exacts [.inl (hΓC p (.inl h6)), .inr (hQC p h6), .inl (hΓC p (.inr h6.2))]
  refine ⟨W', Z₁ 0 ∪ Z₁ 1, Z₂ 0 ∪ Z₂ 1,
    { isOpen := hZ.isOpen
      carrier_subset := hZ.carrier_subset
      isClosed := (hZ₂ 0).1.union (hZ₂ 1).1
      subset := union_subset_union (hZ₁ 0).2 (hZ₁ 1).2
      subset_interior := union_subset (hZ₂ 0).2 (hZ₂ 1).2
      mem_simpleRegion := fun p hp => hZ.mem_simpleRegion p (hp.elim And.left And.left)
      mem := fun p h0 hp hpS hpχ => ?_
      mem_of_clockNormal_ne_zero := fun p h0 i hi => ?_
      nonneg := hK₀.trans hK'
      isSolvableWith := IsSolvable.isSolvableWith (w := w') hσ'
        (union_subset_union (hZ₁ 0).2 (hZ₁ 1).2)
        ⟨(hZ₂ 0).1.union (hZ₂ 1).1, union_subset (hZ₂ 0).2 (hZ₂ 1).2⟩
        (fun i => ⟨hq i, fun t y h0 hi => .inr (hqZ i t y h0 hi)⟩) hK₀
        (show (0 : ℝ) ≤ 1 / 10 by norm_num) (.union hσ' hZ₁ hZ₂ hd (Fin.forall_fin_two.2 ⟨hZ1,
          (h4.isSolvable _ (hZ₁ 1).1 (hZ₁ 1).2 hE).of_le hσ' hZ₁' hK hδ.le⟩))
        (fun i => ⟨(hη' i).1, (hη' i).2.1, fun t y h0 hi => .inr ((hη' i).2.2 t y h0 hi)⟩) hw' hN₀
        hK₃ (by positivity) hηN (fun i j => by simp [hqη i j]; positivity) le_rfl ?_
      isDualSolvable := .union hσ' hZ₁ hZ₂ hd (fun i => ⟨hq i, hqZ i⟩) (hZ2 ![])
        ((h5.isDualSolvable _ (hZ₁ 1).1 (hZ₁ 1).2 hE).mono hσ' hZ₁' (hZ₂ 1) (hK.trans hK')
          (hδ.trans_le (by norm_num))) }⟩
  · have h6 := hZ.mem p h0 hp hpS hpχ
    exact (hmem p (hZ.subset h6) h0).imp (And.intro h6) (And.intro h6)
  · obtain ⟨⟨h6, h7⟩, h8⟩ := hZ.mem_of_clockNormal_ne_zero p h0 i hi
    exact ⟨⟨(hmem p h6 h0).imp (And.intro h6) (And.intro h6), h7⟩, h8⟩
  · have h6 : 0 < 1 + N₀ * K₀ := by positivity
    refine le_of_eq_of_le ?_ (show (1 : ℝ) / 10 + 1 / 40 ≤ 1 / 8 by norm_num)
    field_simp
    norm_num

end SeibergWitten.HeegaardPlug
