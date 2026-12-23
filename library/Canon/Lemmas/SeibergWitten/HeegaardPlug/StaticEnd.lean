/-
Sections of surfaces that do not move have the zeros of generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLabel
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest

/-!
# The section of a generator

A generator has a surface that does not move, outside of a set where the field has its zeros. We
continue the section of this surface by the vacuum in that set. It has the zeros of the generator.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_continued`: the section and the vacuum are joined.
* `SeibergWitten.HeegaardPlug.exists_isLabelSection`
-/

open Complex Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*}

/-- A continuous function that is a multiple of the vacuum off the set `V` is joined with the
vacuum. -/
theorem StillSet.exists_continued (N : StillSet he u J) {V : Set Y} (hV : IsClosed V)
    (hVN : V ⊆ interior N.carrier) {s₀ : Y → ℍ[ℝ]} (hs₀ : Continuous s₀)
    (h : ∀ y ∈ N.core \ V, ∃ r > (0 : ℝ), N.vacuum y = r • s₀ y) :
    ∃ s, Continuous s ∧ (∀ y ∉ interior N.core ∩ interior N.carrier, s =ᶠ[𝓝 y] s₀) ∧
      ∀ y ∈ N.core, (∀ j, y ∉ (N.chart j).toFun '' (N.chart j).region) →
        ∃ r > (0 : ℝ), s y = r • N.vacuum y := by
  have h1 : IsOpen (⋃ j, (N.chart j).toFun '' (N.chart j).region) := isOpen_iUnion fun j =>
    (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
      (subset_closure.trans (N.chart j).closure_subset)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (hV.sdiff h1) (isOpen_interior.inter isOpen_interior).isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun y hy => ⟨(N.carrier_subset (interior_subset
      (hVN hy.1))).resolve_right hy.2, hVN hy.1⟩)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  let s (y : Y) : ℍ[ℝ] := χ y • s₀ y + (1 - χ y) • N.vacuum y
  have h2 (y) (hy : y ∉ interior N.core ∩ interior N.carrier) : s =ᶠ[𝓝 y] s₀ := by
    filter_upwards [hχ1 y hy] with z hz
    simp [s, hz]
  refine ⟨s, continuous_iff_continuousAt.2 fun y => ?_, h2, fun y hy hyj => ?_⟩
  · by_cases hy : y ∈ interior N.core ∩ interior N.carrier
    · have h3 := χ.contMDiff.continuous.continuousAt (x := y)
      exact (h3.smul hs₀.continuousAt).add ((continuousAt_const.sub h3).smul
        (N.eventually_vacuum.self_of_nhdsSet y (interior_subset hy.1)).2.1.continuousAt)
    · exact (hs₀.continuousAt).congr (h2 y hy).symm
  · by_cases hyV : y ∈ V
    · exact ⟨1, one_pos, by simp [s, (hχ0 y ⟨hyV, by simpa using hyj⟩).self_of_nhds]⟩
    · obtain ⟨r, hr, h3⟩ := h y ⟨hy, hyV⟩
      refine ⟨χ y * r⁻¹ + (1 - χ y), ?_, ?_⟩
      · obtain h4 | h4 := (hχ y).1.eq_or_lt
        · simp [← h4]
        · linarith [mul_pos h4 (inv_pos.2 hr), (hχ y).2]
      · simp only [s, add_smul, mul_smul, h3, inv_smul_smul₀ hr.ne']

end SeibergWitten.VortexEnd

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {E μ ε : ℝ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {J : Type*} {x : SymmetricProductSpace S g}

/-- **The static surface of a generator** gives a section with its label, continued by the vacuum in
the still set. -/
theorem exists_isLabelSection (hT : 6 < T) (hG : F.IsVariant A G E μ)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hGe : G.frame = e)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hε : ε ∈ Ioo 0 (1 / 4))
    (hx : ∀ p ∈ points x, p ≠ c.symm 0)
    (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y) {ρ : ℝ} (hρ : 0 < ρ)
    (hρF : ρ ≤ F.short.radius) {N : StillSet he u J} {v : M → Fin 3 → ℝ} {l : M → ℝ}
    {k : ℕ} {V Z : Set M} {s₀ : M → ℍ[ℝ]}
    (h : N.HasSurface (fun _ => v) (fun _ => l)
      (fun _ : Unit => (F.short.congr hF).shrink hρ hρF) (fun _ => k) (fun _ => k) (fun _ => k)
      (fun _ => F.short.rotation 0) V (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => s₀)
    (hGV : ∀ y ∉ V, G.field y = l y • v y) (hN : ∀ y ∈ N.domain, N.field y = G.field y)
    (hNA : ∀ j, (N.chart j).toFun '' closure (N.chart j).region ⊆ A)
    (hZ : ∀ p ∈ points x, ∀ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) ∈ Z)
    (hZA : ∀ y ∈ Z \ A, ∃ p ∈ points x, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = y)
    (hNx : ∀ p ∈ points x, ∀ t ∈ Ioo (1 + ε) (2 - ε), F.page (p, t) ∉ N.carrier)
    (hγ : ∀ γ, G.IsTrajectory γ → (∃ p ∈ points x, F.page (p, 3 / 2) ∈ range γ) → γ 0 ∉ A →
      ∃ p ∈ points x, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = γ 0) :
    ∃ s, F.IsLabelSection G (direction he u) x k s ∧
      (∀ y ∉ interior N.carrier, ∃ r ∈ Icc (0 : ℝ) 1, s y = r • s₀ y) ∧
      ∀ y ∈ N.carrier, s y ≠ 0 → y ∈ N.core ∧ ∃ r > (0 : ℝ), s y = r • N.vacuum y := by
  have hmA {y : M} (hy : y ∈ F.middle) : y ∉ A := hG.notMem hy
  have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : M => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀ := h.isSteady.contMDiff.comp h0
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := h.isSteady_field.contMDiff.comp h0
  obtain ⟨d, hd⟩ := h.isSheetedEnd_right.exists_tendsto
  -- in the still set the section is joined with the vacuum
  obtain ⟨s₁, hs₁, hs₁0, hs₁N⟩ := N.exists_continued h.isClosed h.subset_interior hs₀.continuous
    fun y hy => by
      obtain ⟨c₀, hc₀, h1⟩ := h.exists_vacuum_eq
      obtain ⟨c₁, hc₁, h2⟩ := h.exists_pos
      obtain ⟨h3, h4⟩ := h1.self_of_nhdsSet y hy 0
      exact ⟨_, div_pos (Real.sqrt_pos.2 (hc₁.trans_le (h2 0 y))) (hc₀.trans_le h3), h4⟩
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hG.isClosed F.isCompact_screen.isClosed (disjoint_right.2 fun y hy =>
      hmA (F.screen_subset_middle hT hy))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  let s (y : M) : ℍ[ℝ] := χ y • s₁ y
  have hs : Continuous s := χ.contMDiff.continuous.smul hs₁
  have hscreen {y : M} (hy : y ∈ F.screen) : s =ᶠ[𝓝 y] s₁ := by
    filter_upwards [hχ1 y hy] with z hz
    simp [s, hz]
  have hcore {y : M} (hy : y ∈ N.carrier) (hyA : y ∉ A) :
      y ∈ N.core ∧ ∃ r > (0 : ℝ), s₁ y = r • N.vacuum y := by
    have h1 (j) : y ∉ (N.chart j).toFun '' (N.chart j).region := fun h =>
      hyA (hNA j (image_mono subset_closure h))
    have h2 := interior_subset ((N.carrier_subset hy).resolve_right (by simpa using h1))
    exact ⟨h2, hs₁N y h2 h1⟩
  -- the lines of the points of the generator
  have hpage {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
      (p, t) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo (hx p hp) ht
  have hline {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Ioo (1 + ε) (2 - ε)) :
      F.page (p, t) ∉ V ∧ s₁ =ᶠ[𝓝 (F.page (p, t))] s₀ ∧ s₀ (F.page (p, t)) = 0 := by
    have h1 := hNx p hp t ht
    have h2 : F.page (p, t) ∉ V := fun h3 => h1 (interior_subset (h.subset_interior h3))
    exact ⟨h2, hs₁0 _ fun h => h1 (interior_subset h.2),
      (h.isMovingSectionAt (0, F.page (p, t)) h2).eventually_eq_zero_iff.self_of_nhds.2
        (.inl ⟨trivial, hZ p hp t (Ioo_subset_Icc_self ht)⟩)⟩
  -- the short orbit
  have hshort {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ / 2) : s₁ =ᶠ[𝓝 (F.short p)] s₀ ∧ s₀ (F.short p) =
      orbitSpinor (exp (2 * Real.pi * I * d () * p.1 / F.short.period) * p.2 ^ k) :=
    ⟨hs₁0 _ fun h1 => disjoint_left.1 (h.disjoint_domain ()) (.inr (.inl (interior_subset h1.1)))
      ⟨p, hp.trans (half_lt_self hρ), rfl⟩, tendsto_nhds_unique tendsto_const_nhds (hd () p hp)⟩
  -- in the middle of the plug the field has length one
  have hvG {y : M} (hy : y ∈ F.middle) (hyN : y ∉ N.carrier) : v y = G.field y := by
    have h1 := hGV y fun h1 => hyN (interior_subset (h.subset_interior h1))
    have h2 := (hG.eventually_eq hy).self_of_nhds.2.2.2
    obtain ⟨c₁, hc₁, h3⟩ := h.exists_pos
    rw [h1, smul_dotProduct, dotProduct_smul, h.dotProduct_self 0 y, smul_eq_mul, smul_eq_mul,
      mul_one] at h2
    rw [h1, (by nlinarith [hc₁.trans_le (h3 0 y)] : l y = 1), one_smul]
  refine ⟨s, ⟨fun _ _ => hs.continuousAt, fun y hy => ?_, ?_, fun y hy h0 => ?_, fun p hp => ?_,
    ?_⟩, fun y hy => ⟨χ y, hχ y, ?_⟩, fun y hy h => ?_⟩
  · have hyF := F.screen_subset_middle hT hy
    rw [(hscreen hy).self_of_nhds]
    by_cases hyN : y ∈ N.carrier
    · obtain ⟨h2, r, -, h3⟩ := hcore hyN (hmA hyF)
      have h4 := (N.eventually_vacuum.self_of_nhdsSet y h2).2.2.2
      have h5 := congrArg norm h4
      rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one, norm_imQ_eq, hN y (.inl h2),
        (hG.eventually_eq hyF).self_of_nhds.2.2.2, Real.sqrt_one] at h5
      rw [← hN y (.inl h2), h3, mul_smul_comm, smul_mul_assoc, ← h4, mul_assoc,
        Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h5, Quaternion.coe_one,
        mul_one]
    · rw [(hs₁0 y fun h => hyN (interior_subset h.2)).self_of_nhds, ← hvG hyF hyN]
      exact h.imQ_mul 0 y
  · rintro γ hγt (hp | ⟨hj, h0⟩)
    · by_cases hA0 : γ 0 ∈ A
      · simp [s, (hχ0 _ hA0).self_of_nhds]
      · obtain ⟨p, hp, t, ht, h1⟩ := hγ γ hγt hp hA0
        have h2 : ContinuousOn (fun t => s (F.page (p, t))) (Icc (1 + ε) (2 - ε)) := fun t ht =>
          (hs.continuousAt.comp (ContinuousAt.comp (g := F.page) (f := fun t : ℝ => (p, t))
            (F.page.continuousAt (hpage hp ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩))
              (by fun_prop))).continuousWithinAt
        have h3 : EqOn (fun t => s (F.page (p, t))) 0 (Ioo (1 + ε) (2 - ε)) := fun t ht => by
          obtain ⟨-, h3, h4⟩ := hline hp ht
          simp [s, h3.self_of_nhds, h4]
        rw [← h1]
        exact h3.of_subset_closure h2 continuousOn_const Ioo_subset_Icc_self
          (closure_Ioo (by linarith [hε.2] : 1 + ε ≠ 2 - ε)).ge ht
    · obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff _).1 h0
      obtain ⟨h1, h2⟩ := hshort (p := (t, 0)) (by simpa using half_pos hρ)
      rw [ht, ← norm_eq_zero]
      simp [s, h1.self_of_nhds, h2, zero_pow hj, norm_smul, norm_orbitSpinor]
  · have hyA := hmA (F.screen_subset_middle hT hy)
    rw [(hscreen hy).self_of_nhds] at h0
    by_cases hyN : y ∈ N.carrier
    · obtain ⟨h2, r, hr, h3⟩ := hcore hyN hyA
      exact absurd (h3.symm.trans h0) (smul_ne_zero hr.ne'
        (N.eventually_vacuum.self_of_nhdsSet y h2).2.2.1)
    · rw [(hs₁0 y fun h => hyN (interior_subset h.2)).self_of_nhds] at h0
      obtain h1 | ⟨-, t, -, h1⟩ := (h.isMovingSectionAt (0, y) fun h1 => hyN (interior_subset
        (h.subset_interior h1))).eventually_eq_zero_iff.self_of_nhds.1 h0
      · obtain ⟨p, hp, t, ht, h2⟩ := hZA y ⟨h1.2, hyA⟩
        exact .inr ⟨p, hp, t, ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩, h2.symm⟩
      · exact .inl ((F.winding_eq_zero_iff _).2 ⟨t, h1⟩)
  · obtain ⟨h1, h2, h3⟩ := hline hp (t := 3 / 2) ⟨by linarith [hε.2], by linarith [hε.2]⟩
    have hq := hpage hp (t := 3 / 2) (by norm_num)
    have hyF := F.page_mem_middle hq (by norm_num)
    have h4 : F.page (p, 3 / 2) ∈ F.screen :=
      .inl (.inl (F.mem_slab (by norm_num) (F.winding_page _ hq)))
    have h5 := (hscreen h4).trans h2
    obtain ⟨hfr, -, hfi, -⟩ := (hG.eventually_eq hyF).self_of_nhds
    exact F.exists_eq_spinorSMul hq (hG.isProductAt_page (p, 3 / 2) hq (by norm_num))
      ((h.isMovingSectionAt (0, F.page (p, 3 / 2)) h1).congr
        ((continuous_snd.tendsto ((0 : ℝ), _)).eventually h5)) hn hn1
      (.of_forall fun y => ⟨hv y, h.dotProduct_self 0 y⟩) (fun _ t _ ht =>
        F.winding_page_ne_zero hq ((F.winding_eq_zero_iff _).2 ⟨t, ht⟩))
      (h5.self_of_nhds.trans h3) (hGe ▸ hfr)
      ((hvG hyF (hNx p hp _ ⟨by linarith [hε.2], by linarith [hε.2]⟩)).trans hfi)
  · refine ⟨fun _ => orbitSpinor 1, continuousAt_const,
      norm_ne_zero_iff.1 (by simp [norm_orbitSpinor]), ?_⟩
    filter_upwards [ball_mem_nhds 0 (half_pos hρ)] with w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨h1, h2⟩ := hshort (p := (0, w)) hw
    have h3 : F.short (0, w) ∈ F.screen :=
      .inr ⟨(0, w), hw.le.trans (by linarith), rfl⟩
    have h4 : direction he u (F.short (0, w)) = ![-1, 0, 0] :=
      (h.isAdapted () 0).direction_eq (0, w) (hw.trans (half_lt_self hρ))
    rw [(hscreen h3).self_of_nhds, h1.self_of_nhds, h2, h4, spinorSMul_orbitSpinor]
    simp
  · exact congrArg (χ y • ·) (hs₁0 y fun h => hy h.2).self_of_nhds
  · have hyA : y ∉ A := fun h1 => h (by simp [s, (hχ0 y h1).self_of_nhds])
    have hχy : 0 < χ y := (hχ y).1.lt_of_ne fun h1 => h (by simp [s, ← h1])
    obtain ⟨h1, r, hr, h2⟩ := hcore hy hyA
    exact ⟨h1, χ y * r, mul_pos hχy hr, by simp only [s, h2, smul_smul]⟩

end SeibergWitten.HeegaardPlug
