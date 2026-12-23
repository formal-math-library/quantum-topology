/-
Approximate solutions of the Seiberg-Witten equations exist along each surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentNormalSection
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsSurfaceStart
import Canon.Lemmas.SeibergWitten.VortexEnd.FittedSection
import Canon.Lemmas.SeibergWitten.VortexEnd.LineStart
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroFields
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Approximate solutions along a surface

A surface that ends in a set where nothing moves has a normal section. It can be taken from the flat
coordinates near the lines of zeros, and it is fitted to the tubes. So there are approximate
solutions of the Seiberg-Witten equations along each surface.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isCurveSetting`: normal sections of a surface.
* `SeibergWitten.VortexEnd.StillSet.exists_isSurfaceStart`: approximate solutions.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Fitted

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {S l r : ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ P B σ' P' B' : ℝ → Y → ℍ[ℝ]}

/-- Whether a normal section is fitted to the tubes does not depend on it off the tubes. -/
theorem IsFitted.congr (h : IsFitted he u T k m m' ν S l r a a' σ P B)
    (hr : ∀ i, 4 * r < 7 / 8 * (T i).radius)
    (h' : ∀ i t, ∀ y ∈ (T i).image (7 / 8 * (T i).radius),
      σ' t y = σ t y ∧ P' t y = P t y ∧ B' t y = B t y) :
    IsFitted he u T k m m' ν S l r a a' σ' P' B' := by
  have hR (i : ι) := (T i).radius_pos
  have hT {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < 7 / 8 * (T i).radius) :
      T i p ∈ (T i).image (7 / 8 * (T i).radius) := ⟨p, hp, rfl⟩
  obtain ⟨c, hc, h1⟩ := h.exists_large
  obtain ⟨σ₀, h2, h3⟩ := h.exists_section
  refine ⟨⟨c, hc, fun i s p hi hp hΩ => ?_⟩,
    fun t y => σ₀ t y + (σ' t y - σ t y),
    fun p hp => (congrArg (· + _) (h2 p hp)).trans (add_sub_cancel _ _), ?_⟩
  · have h4 := hT (i := i) (p := p) (by linarith [hR i])
    obtain ⟨h5, h6, h7⟩ := h' i s _ h4
    rw [h5, h7, pathDirac_congr h6 (χ := σ)]
    · exact h1 i s p hi hp hΩ
    · have h8 := ((T i).isOpen_image he (by linarith [hR i])).mem_nhds h4
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h8] with q hq
      exact (h' i q.1 q.2 hq).1
  · have key {i : ι} {ς j : ℝ} {n : ℕ} {b : Fin n → ℂ → ℂ} {R : Set (ℝ × ℝ × ℂ)}
        {θ g : ℝ → Y → ℝ} (h4 : IsTubeSection he u (T i) (ν i) ς j b R σ₀ θ g)
        (h5 : ∀ q ∈ R, ‖q.2.2‖ < 7 / 8 * (T i).radius) : IsTubeSection he u (T i) (ν i) ς j b R
          (fun t y => σ₀ t y + (σ' t y - σ t y)) θ g := { h4 with
      eq_smul := fun s p hp => by
        rw [(h' i s _ (hT (h5 _ hp))).1, sub_self, add_zero]
        exact h4.eq_smul s p hp }
    intro i
    obtain ⟨h4, h5, h6⟩ := h3 i
    refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨j, θ, g, h7⟩ := h4 hi
      exact ⟨j, θ, g, key h7 fun q hq => by linarith [hq.2.1, hR i]⟩
    · obtain ⟨j, θ, g, h7⟩ := h5 hi
      exact ⟨j, θ, g, key h7 fun q hq => by linarith [hq.2.1, hR i]⟩
    · obtain ⟨j, θ, g, h7⟩ := h6 hi
      exact ⟨j, θ, g, key h7 fun q hq => hq.2.trans_lt (hr i)⟩

/-- Fields that change slowly. -/
theorem StillSet.IsSlow.mono {J : Type*} {N : StillSet he u J} {δ δ' : ℝ} (h : N.IsSlow δ)
    (hδ : δ ≤ δ') : N.IsSlow δ' := fun j =>
  ⟨fun t => ((h j).1 t).trans (by gcongr), fun p hp hN => ((h j).2 p hp hN).trans (by gcongr)⟩

end Fitted

variable [T2Space Y] [CompactSpace Y]

section Section

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **Normal sections of a surface**: near the lines of zeros they are explicit, and they are fitted
to the tubes. -/
theorem StillSet.HasSurface.exists_isJoined_isFitted
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hN : N.IsSlow 1) (l : ℝ) :
    ∃ V' : Set Y, V ⊆ V' ∧ closure V' ⊆ interior N.carrier ∧ ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0,
      ∀ r, 0 < r → r ≤ r₀ → ∀ ε > 0,
        let Ω := simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'}
        (∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω) ∧
        ∃ σ P B : ℝ → Y → ℍ[ℝ], IsTransverseSection he u v σ ∧ IsNormalSection he u v Ω σ P B ∧
          (∀ j, IsSteady e (![σ, P, B] j)) ∧ IsPositiveMultiple Ω ε σ₀ σ ∧
          N.IsJoined (interior N.carrier) v μ σ P B ∧
          IsFitted he u T k m m' ν S l r a a' σ P B := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  have hR (i : ι) := (T i).radius_pos
  -- an open set about `V`
  obtain ⟨V', hV', hVV', hV'N⟩ :=
    normal_exists_closure_subset h.isClosed isOpen_interior h.subset_interior
  have hND : N.carrier ⊆ N.domain := N.carrier_subset.trans
    (union_subset_union interior_subset (iUnion_mono fun j => image_mono subset_closure))
  have hNT (i : ι) : Disjoint N.domain ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_right
  have hVT (i : ι) : Disjoint V ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_left
  have hV'T (i : ι) : Disjoint V' ((T i).image (T i).radius) :=
    (hNT i).mono_left (subset_closure.trans (hV'N.trans (interior_subset.trans hND)))
  -- the points off the tubes
  obtain ⟨W, hW⟩ : ∃ W : Set Y, W = (⋃ i, T i '' {p | ‖p.2‖ ≤ 7 / 8 * (T i).radius})ᶜ := ⟨_, rfl⟩
  have hWo : IsOpen W := hW ▸ (isClosed_iUnion_of_finite fun i =>
    (T i).isClosed_image_le (by linarith [hR i])).isOpen_compl
  have hWN : N.domain ⊆ W := hW ▸ fun y hy h1 => by
    obtain ⟨i, p, hp, h1⟩ := mem_iUnion.1 h1
    exact disjoint_left.1 (hNT i) hy ⟨p, lt_of_le_of_lt (show ‖p.2‖ ≤ 7 / 8 * (T i).radius from hp)
      (by linarith [hR i]), h1⟩
  have hWT (i : ι) (y : Y) (hy : y ∈ (T i).image (7 / 8 * (T i).radius)) : y ∉ W := fun h1 => by
    obtain ⟨p, hp, rfl⟩ := hy
    rw [hW] at h1
    exact h1 (mem_iUnion.2 ⟨i, p, (show ‖p.2‖ < 7 / 8 * (T i).radius from hp).le, rfl⟩)
  obtain ⟨m₀, hm, hμm⟩ := h.exists_pos
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨c, hc, hcσ⟩ := h.exists_vacuum_eq
  obtain ⟨S₁, h1⟩ := h.toIsSurfaceSection.exists_isNormalSection_isSeam hn hn1 h.disjoint_tube
    h.isAdapted h.isClosed hVT hV' hVV' l
  obtain ⟨S₂, h2⟩ := h.toIsSurfaceSection.exists_isFitted h.isAdapted hVT hV'T l
  refine ⟨V', hVV', hV'N, max S₁ S₂, fun S hS => ?_⟩
  obtain ⟨hS1, hS2⟩ := max_le_iff.1 hS
  obtain ⟨r₁, hr₁, h1⟩ := h1 S hS1
  obtain ⟨r₂, hr₂, h2⟩ := h2 S hS2
  obtain ⟨r₀, hr₀, hr₀1, hr₀2, hr₀T⟩ :
      ∃ r₀ > 0, r₀ ≤ r₁ ∧ r₀ ≤ r₂ ∧ ∀ i, r₀ < (T i).radius / 5 := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₁ ∧ r ≤ r₂ ∧ ∀ i, r < (T i).radius / 5 :=
      ((eventually_le_nhds hr₁).and ((eventually_le_nhds hr₂).and
        (eventually_all.2 fun i => eventually_lt_nhds (by linarith [hR i])))).filter_mono
          nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  refine ⟨r₀, hr₀, fun r hr hr' ε hε => ?_⟩
  obtain ⟨ε₁, hε₁, h2⟩ := h2 r hr (hr'.trans hr₀2)
  obtain ⟨ε₀, hε₀, hε1, hε2, hε3⟩ : ∃ ε₀ > 0, ε₀ ≤ ε ∧ ε₀ ≤ ε₁ ∧ ε₀ ≤ c :=
    ⟨min ε (min ε₁ c), by positivity, by simp⟩
  obtain ⟨σ, P, B, w, w', -, -, -, q, hσt, hσ, -, hw, hp, hq⟩ :=
    h1 r ε₀ hr (hr'.trans hr₀1) hε₀
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'} := ⟨_, rfl⟩
  have hWΩ {y : Y} (hy : y ∈ W) (hyV : y ∉ V') (t : ℝ) : (t, y) ∈ Ω := by
    rw [hΩ]
    have h4 (i : ι) {d : ℝ} (hd : d ≤ 7 / 8 * (T i).radius) : y ∉ (T i).image d :=
      fun h => hWT i y ((T i).image_subset hd h) hy
    exact ⟨fun i => ⟨fun _ => h4 i (by linarith [hr₀T i, hR i]),
      fun _ _ => h4 i (by linarith [hR i]), fun _ _ => h4 i (by linarith [hR i])⟩, hyV⟩
  have hfit := h2 (hp.mono subset_rfl hε2 fun _ _ => rfl) { hq with
      eq_smul := fun t y hy h => hq.eq_smul t y hy (h.imp_right hε2.trans)
      im_eq_zero := fun t y hy h => hq.im_eq_zero t y hy (hε2.trans h) }
  rw [← hΩ] at hσ hp
  have hs (j : Fin 3) : IsSteady e (![σ, P, B] j) := by
    refine HasBoundedDerivs.isSteady he ?_ (hw j).1 (hw j).2
    have h4 (l : List (Fin 4)) := hσ.exists_norm_le l
    fin_cases j
    · exact ⟨hσ.contMDiff, fun l => (h4 l).imp fun C hC t y => (hC t y).1⟩
    · exact ⟨hσ.contMDiff_form, fun l => (h4 l).imp fun C hC t y => (hC t y).2.1⟩
    · exact ⟨hσ.contMDiff_spinor, fun l => (h4 l).imp fun C hC t y => (hC t y).2.2⟩
  -- near the lines of zeros the section is explicit
  obtain ⟨σ', P', B', h4, h5, h6, h7, h8, h9⟩ := exists_isJoined hn hn1 hv hv1 N hN hm hμm hVV' hV'N
    h.toIsContinued hM hε₀ (hcσ.mono fun y hy t => hε3.trans (hy t).1)
    (mem_of_superset (hWo.mem_nhdsSet.2 (sdiff_subset.trans hWN)) fun y hy => hWΩ hy) hσt hσ hs hp
    (W := W) (hWo.interior_eq.symm ▸ hWN)
  have hΩN : ∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω := by
    filter_upwards [(hWo.inter isClosed_closure.isOpen_compl).mem_nhdsSet.2 (fun y hy =>
      ⟨hWN hy.1, fun h => hy.2 (hV'N h)⟩ :
        N.domain \ interior N.carrier ⊆ W ∩ (closure V')ᶜ)] with y hy
    exact hWΩ hy.1 fun h => hy.2 (subset_closure h)
  exact ⟨hΩ ▸ hΩN, σ', P', B', h4, hΩ ▸ h5, h6, hΩ ▸ h7.mono subset_rfl hε1 fun _ _ => rfl, h8,
    hfit.congr (fun i => by linarith [hr₀T i, hR i]) fun i t y hy => h9 t y (hWT i y hy)⟩

/-- **Normal sections of a surface** exist, with a retraction to their zeros. -/
theorem StillSet.HasSurface.exists_isCurveSetting
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hN : N.IsSlow 1) {l ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      ∃ (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsCurveSetting he u v Ω σ P B d foot R ∧ IsPositiveMultiple Ω ε σ₀ σ := by
  obtain ⟨V', -, hV'N, S₀, h1⟩ := h.exists_isJoined_isFitted hu hu0 hN l
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 S hS
  refine ⟨r₀, hr₀, fun r hr hr' => ?_⟩
  obtain ⟨-, σ, P, B, h2, h3, -, h4, -⟩ := h1 r hr hr' ε hε
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  have hv1 := h.dotProduct_self
  obtain ⟨d, foot, R, hR⟩ := h2.exists_isRetraction hn hn1 hv hv1
  obtain ⟨d', -, hR, hR'⟩ := hR.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le hv1
    h3.contMDiff (fun l => (h3.exists_norm_le l).imp fun C hC t y => (hC t y).1) h3.imQ_mul
  have hΩ : simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} ⊆
      simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'} :=
    sdiff_subset_sdiff (simpleRegion_subset le_rfl le_rfl (by norm_num)) fun p hp =>
      hV'N (subset_closure hp)
  exact ⟨σ, P, B, d', foot, R, ⟨hu, hu0, hv.contMDiff, hv1, hv.exists_norm_le, h3.mono hΩ, hR, hR'⟩,
    h4.mono hΩ le_rfl fun _ _ => rfl⟩

end Section

/-- **Approximate solutions along a surface** for a field that moves and has zeros. -/
theorem StillSet.exists_isSurfaceStart [MeasurableSpace Y] [BorelSpace Y] {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {l ε' : ℝ}, N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.IsSlow δ → 0 ≤ l → 0 < ε' →
      ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∃ (σ P B : ℝ → Y → ℍ[ℝ]) (d K : ℝ) (foot : ℝ × Y → ℝ × Y)
          (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), IsTransverseSection he u v σ ∧
          IsNormalSection he u v Ω σ P B ∧ (∀ j, IsSteady e (![σ, P, B] j)) ∧
          IsRetraction e σ d foot R ∧ IsPositiveMultiple Ω ε' σ₀ σ ∧
          N.IsJoined (interior N.carrier) v μ σ P B ∧ ∀ τ C : ℝ, 0 < τ → ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
            ∀ w : ℝ → Y → Fin 3 → ℝ, N.IsPerturbation v μ (1 / 2) ρ (C / ρ) 0 w →
              ∃ A φ : ℝ → Y → ℍ[ℝ],
                IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C' / ρ) ε ε' K f σ P B a a' A φ ∧
                (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, A (s * t) y = A (s * ρ ^ τ) y ∧
                  φ (s * t) y = φ (s * ρ ^ τ) y) ∧
                let E := pathError he u w A φ
                (∀ t y, ‖A t y‖ ≤ C' * ρ ∧ ‖φ t y‖ ≤ C' * ρ ∧ ‖E t y‖ ≤ C') ∧
                ∀ s, windowMean e E s ≤ C' / ρ := by
  obtain ⟨δ, hδ, h10⟩ := exists_isZeroField (Y := Y) hf (half_pos hε)
  refine ⟨min δ 1, by positivity, fun {e he u} hu0 hu {J ι} _ _
    {N v μ T k m m' ν V Z a a' σ₀ l ε'} h hN hl hε' => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  obtain ⟨m₀, hm, hμm⟩ := h.exists_pos
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨S₂, ha⟩ := h.toIsSurfaceSection.exists_isSheets fun i =>
    (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨V', hVV', hV'N, S₁, h1⟩ :=
    h.exists_isJoined_isFitted hu hu0 (hN.mono (min_le_right _ _)) (l + 4)
  obtain ⟨S₃, h3⟩ := exists_isSurfaceStart_of_isFitted hn hn1 hv hv1 h.isSteady_length hm hμm
    contMDiff_const h.isAdapted h.length_eq_one h.disjoint_tube
    (fun i => (h.disjoint_domain i).mono_left subset_union_right) h.rotation_eq ha hl one_half_pos
    hf hε hε'
  refine ⟨max S₃ (S₁ + 2), fun S hS => ?_⟩
  obtain ⟨hS3, hS⟩ := max_le_iff.1 hS
  obtain ⟨r₁, hr₁, h1⟩ := h1 (S - 2) (le_sub_iff_add_le.2 hS)
  obtain ⟨r₃, hr₃, h3⟩ := h3 S hS3
  refine ⟨min r₁ r₃, lt_min hr₁ hr₃, fun r hr hr' => ?_⟩
  obtain ⟨hr1, hr3⟩ := le_min_iff.1 hr'
  obtain ⟨hΩN, σ, P, B, h4, h5, h6, h7, h8, hfit⟩ :=
    h1 (3 / 4 * r) (by positivity) (by linarith) ε' hε'
  obtain ⟨d, foot, R, hret⟩ := h4.exists_isRetraction hn hn1 hv.toHasBoundedDerivs hv1
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) \
      {p | p.2 ∈ V'} := ⟨_, rfl⟩
  rw [← hΩ] at hΩN h5 h7
  obtain ⟨M', hM'⟩ : ∃ M', ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M' * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨C, hC, h11⟩ := h7.exists_norm_le
    refine ⟨|M| * C ^ 2, fun p hp => ?_⟩
    have h12 : p.2 ∉ V := fun h => (hΩ ▸ hp).2 (hVV' h)
    refine ((hM p.1 p.2 h12).trans (mul_le_mul_of_nonneg_right (le_abs_self M)
      (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (h11 p hp).1
  obtain ⟨K, hK⟩ := h3 hr hr3 hV'N h4 (hΩ ▸ h5) h6 hret (hΩ ▸ hM') hfit h8
    (h10 hu0 hu (hN.mono (min_le_left _ _)) hv hv1 h.isSteady_length hm hμm h5 hM' hΩN h8)
  have hΩ' : simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} ⊆ Ω := by
    rw [hΩ]
    exact sdiff_subset_sdiff (simpleRegion_subset (by linarith) (by linarith) (by norm_num))
      fun p hp => hV'N (subset_closure hp)
  exact ⟨σ, P, B, d, K, foot, R, h4, h5.mono hΩ', h6, hret, h7.mono hΩ' le_rfl fun _ _ => rfl, h8,
    hK⟩

end SeibergWitten.VortexEnd
