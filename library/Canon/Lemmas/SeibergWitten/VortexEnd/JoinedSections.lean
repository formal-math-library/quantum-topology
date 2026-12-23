/-
Normal sections of a surface that are equal to a given one near a closed set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenSection
import Canon.Lemmas.SeibergWitten.VortexSurface.JoinedRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowTubes

/-!
# Normal sections that are given near a closed set

The normal section of a surface may be prescribed near a closed set, together with its retraction.
So the approximate solutions along different surfaces are the same where the surfaces are.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsGivenSection.exists_isRetraction`: a normal section that is
  the given one near a closed set has the given retraction there.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasSections_of_isGivenSection`: such sections exist.
-/

open Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {V K K' : Set Y} {σ₀ σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]}
  {f₁ : Y → Y} {R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **A section that is the given one** near a closed set has the given retraction there. -/
theorem StillSet.IsGivenSection.exists_isRetraction
    (h : N.IsGivenSection v T σ₀ K K' σ₁ P₁ B₁ f₁ R₁)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsTransverseSection he u v σ)
    (hσn : IsNormalSection he u v Ω σ P B)
    {ε : ℝ} (hp : IsPositiveMultiple Ω ε σ₀ σ) (hΩ : ∀ᶠ y in 𝓝ˢ K', ∀ t, (t, y) ∈ Ω)
    (hσ₁ : ∀ᶠ y in 𝓝ˢ K, ∀ t, σ t y = σ₁ t y ∧ P t y = P₁ t y ∧ B t y = B₁ t y) {S : Set Y}
    (hS : IsClosed S) (hSK : S ⊆ interior K) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), d ≤ d₀ ∧
      IsRetraction e σ d foot R ∧
        ∀ d' ∈ Ioc 0 d, AgreesNear K S σ₁ P₁ B₁ f₁ R₁ σ P B d' foot R := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨d₄, foot₀, R₀, h1⟩ := hσ.exists_isRetraction hn hn1 hv hv1
  obtain ⟨O, hO, hKO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hσ₁
  obtain ⟨d₁, foot, R, h2, h3⟩ := h1.exists_eq_static he ⟨hσ.contMDiff, hσ.exists_norm_le⟩
    h.isClosed (hO.inter isOpen_interior) (subset_inter hKO h.subset_interior)
    (fun t y hy => by
      rw [(hO1 y hy.1 t).1, (hO1 y hy.1 0).1, h.eq_zero_time t y (interior_subset hy.2)])
    (h.contMDiffOn.mono inter_subset_right) (fun t y hy => by
      obtain ⟨h4, h5⟩ := h.mapsTo hy.2
      obtain ⟨_, _, hb, h6⟩ := h.exists_smul
      obtain ⟨x, hx, h6⟩ := h6.self_of_nhdsSet _ h4 t
      have h7 : σ₀ t (f₁ y) = 0 := (smul_eq_zero.1 (h6.symm.trans
        ((h.eq_zero_time t _ h4).trans h5))).resolve_left (hb.trans_le hx.1).ne'
      obtain ⟨_, _, _, hp⟩ := hp
      obtain ⟨x, -, -, h8, -⟩ := hp _ (hΩ.self_of_nhdsSet _ h4 t)
      rwa [h7, smul_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at h8)
    (fun y hy h4 => h.eq_self y hy.2 ((hO1 y hy.1 0).1 ▸ h4))
    (fun t y hy => h.mfderiv_apply t y hy.2) fun y hy h4 w => by
      have h5 : normalVector e σ 0 y w = normalVector e σ₁ 0 y w := by
        have h6 : ∀ᶠ p : ℝ × Y in 𝓝 (0, y), σ p.1 p.2 = σ₁ p.1 p.2 :=
          (continuousAt_snd.eventually_mem (hO.mem_nhds hy.1)).mono fun p hp => (hO1 _ hp _).1
        simp only [normalVector, VortexSurface.pathDeriv_congr h6]
      rw [h5]
      exact h.apply_normalVector y hy.2 ((hO1 y hy.1 0).1 ▸ h4) w
  -- the tube is narrow over `S`
  obtain ⟨d₂, hd₂, h4, h5⟩ := h2.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le hv1
    hσ.contMDiff hσ.exists_norm_le hσ.imQ_mul
  obtain ⟨d₃, hd₃, h6⟩ := IsCurveSetting.exists_forall_mem ⟨hu, hu0, hv.contMDiff, hv1,
    hv.exists_norm_le, hσn, h4, h5⟩ hσ hS isOpen_interior hSK
  exact ⟨min d₃ d₀, foot, R, min_le_right _ _,
    h4.mono (lt_min hd₃.1 hd₀) ((min_le_left _ _).trans hd₃.2), fun d hd => ⟨hσ₁,
      h3.mono fun y hy t ht => hy t (ht.trans_le (hd.2.trans ((min_le_left _ _).trans
        (hd₃.2.trans hd₂)))),
      fun t y hy h => interior_subset (h6 t y (hy.trans_le (hd.2.trans (min_le_left _ _))) h)⟩⟩

/-- **The normal section of a surface may be given** near a closed set. -/
theorem StillSet.HasSurface.hasSections_of_isGivenSection [Finite J] [Finite ι]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {k m m' : ι → ℕ}
    {ν : ι → ℝ} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hN : N.IsSlow 1) (h₁ : N.IsGivenSection v T σ₀ K K' σ₁ P₁ B₁ f₁ R₁) {S : Set Y}
    (hS : IsClosed S) (hSK : S ⊆ interior K) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    N.HasSections v μ T k m m' ν V a a' σ₀ fun σ P B d foot R =>
      d ≤ d₀ ∧ AgreesNear K S σ₁ P₁ B₁ f₁ R₁ σ P B d foot R := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  intro l
  obtain ⟨V', hVV', hV'N, S₀, H⟩ := h.exists_isJoined_isFitted hu hu0 hN l
  refine ⟨V', hVV', hV'N, S₀, fun s hs => ?_⟩
  obtain ⟨r₀, hr₀, H⟩ := H s hs
  obtain ⟨r₁, hr₁, hr₁T⟩ : ∃ r₁ > 0, ∀ i, 4 * r₁ < 7 / 8 * (T i).radius := by
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, 4 * r < 7 / 8 * (T i).radius := eventually_all.2 fun i =>
      (continuous_const_mul (4 : ℝ)).continuousAt.eventually_lt continuousAt_const (by
        have := (T i).radius_pos
        simp only [mul_zero]
        positivity)
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (h2.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr hr' ε hε => ?_⟩
  obtain ⟨hΩN, σ, P, B, h2, h3, h4, h5, h6, h7⟩ := H r hr (hr'.trans (min_le_left _ _)) ε hε
  refine ⟨hΩN, ?_⟩
  set Ω := simpleRegion T k m m' (s + l) r (2 / 5) \ {p | p.2 ∈ V'} with hΩ
  have hR₀ (i : ι) := (T i).radius_pos
  have hKT (i : ι) : K' ⊆ (T i '' {p | ‖p.2‖ ≤ 7 / 8 * (T i).radius})ᶜ := by
    rintro y hy ⟨p, hp, rfl⟩
    exact disjoint_left.1 (h₁.disjoint_tube i) hy
      ⟨p, lt_of_le_of_lt (show ‖p.2‖ ≤ _ from hp) (by linarith [hR₀ i]), rfl⟩
  have hKΩ : ∀ᶠ y in 𝓝ˢ K', ∀ t, (t, y) ∈ Ω := by
    filter_upwards [N.isClosed_carrier.isOpen_compl.mem_nhdsSet.2
      (disjoint_left.1 h₁.disjoint_carrier), eventually_all.2 fun i =>
        ((T i).isClosed_image_le (d := 7 / 8 * (T i).radius)
          (by linarith [hR₀ i])).isOpen_compl.mem_nhdsSet.2 (hKT i)] with y hy hy' t
    have h8 (i : ι) {b : ℝ} (hb : b ≤ 7 / 8 * (T i).radius) : y ∉ (T i).image b := by
      rintro ⟨p, hp, h⟩
      exact hy' i ⟨p, (show ‖p.2‖ < b from hp).le.trans hb, h⟩
    refine ⟨fun i => ⟨fun _ => h8 i ?_, fun _ _ => h8 i ?_, fun _ _ => h8 i ?_⟩,
      fun h => hy (interior_subset (hV'N (subset_closure h)))⟩
    · linarith [hr₁T i, hr'.trans (min_le_right _ _)]
    all_goals linarith [hR₀ i]
  obtain ⟨χ, h01, hχ0, hχ1, h8, h9, h10, h11⟩ :=
    h₁.exists_joined hn hn1 hv hv1 h2 h3 h4 h5 hKΩ
  have h12 := h₁.isJoined h.toIsContinued h.subset_interior (fun t y => hc.trans_le (hμ t y)) h6 h01
    hχ0
  set j := fun (x x₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) => x t y + χ y • (x₁ t y - x t y) with hj
  have hj1 {y : Y} (hy : χ y = 1) (x x₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) : j x x₁ t y = x₁ t y := by
    simp [hj, hy]
  obtain ⟨d, foot, R, hd, hR, hag⟩ := h₁.exists_isRetraction hu hu0 hv.toHasBoundedDerivs hv1 h8 h9
    h11 hKΩ (hχ1.mono fun y hy t => ⟨hj1 hy _ _ _, hj1 hy _ _ _, hj1 hy _ _ _⟩) hS hSK hd₀
  refine ⟨j σ σ₁, j P P₁, j B B₁, d, foot, R, h8, h9, h10, h11, h12,
    h7.congr (fun i => by linarith [hr₁T i, hr'.trans (min_le_right _ _)]) fun i t y hy => ?_, hR,
    fun d' hd' => ⟨hd'.2.trans hd, hag d' hd'⟩⟩
  have h13 : y ∉ K' := fun h => disjoint_left.1 (h₁.disjoint_tube i) h
    ((T i).image_subset (by linarith [hR₀ i]) hy)
  simp [hj, hχ0 y h13]

end SeibergWitten.VortexEnd
