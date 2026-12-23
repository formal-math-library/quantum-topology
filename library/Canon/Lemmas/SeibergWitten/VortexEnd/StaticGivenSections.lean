/-
Normal sections that do not move and are equal to a given one near a closed set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.JoinedSections
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSections

/-!
# Static normal sections that are given near a closed set

The normal section of a surface that does not move may be prescribed near a closed set, together
with its retraction, if they do not move either.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasStaticSections_of_isGivenSection`
-/

open Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {K S : Set Y}
  {f₁ : Y → Y} {R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- A retraction at the time zero that is a given one near a closed set. -/
private theorem AgreesNear.static (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {σ P B σ₁ P₁ B₁ : Y → ℍ[ℝ]} {d d' : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R R' : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : Continuous σ)
    (hR₁ : ∀ᶠ y in 𝓝ˢ K, ∀ t h, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p : ℝ × Y => (p.1, f₁ p.2)) (t, y) (tangentVector e (t, y) h) =
        tangentVector e (t, f₁ y) (R₁ y h))
    (h : AgreesNear K S (fun _ => σ₁) (fun _ => P₁) (fun _ => B₁) f₁ R₁ (fun _ => σ) (fun _ => P)
      (fun _ => B) d foot R) (hd : d' ≤ d)
    (hR' : IsRetraction e (fun _ => σ) d' (fun p => (p.1, (foot (0, p.2)).2)) R') :
    AgreesNear K S (fun _ => σ₁) (fun _ => P₁) (fun _ => B₁) f₁ R₁ (fun _ => σ) (fun _ => P)
      (fun _ => B) d' (fun p => (p.1, (foot (0, p.2)).2)) R' where
  eventually_eq := h.eventually_eq
  eventually_foot_eq := by
    obtain ⟨O, hO, hKO, h1⟩ := eventually_nhdsSet_iff_exists.1 h.eventually_foot_eq
    filter_upwards [hO.mem_nhdsSet.2 hKO, hR₁] with y hy hy₁ t ht
    have h2 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), (p.1, (foot (0, p.2)).2) = (p.1, f₁ p.2) := by
      filter_upwards [continuousAt_snd.eventually_mem (hO.mem_nhds hy),
        (hσ.comp continuous_snd).norm.continuousAt.eventually_lt_const (ht.trans_le hd)]
        with p hp h3
      rw [(h1 p.2 hp 0 h3).1]
    have h3 : (foot (0, y)).2 = f₁ y := congrArg Prod.snd h2.self_of_nhds
    refine ⟨Prod.ext rfl h3, ContinuousLinearMap.ext fun a => injective_tangentVector he
      (p := (t, f₁ y)) ?_⟩
    have h4 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, f₁ p.2))
        (t, y) (tangentVector e (t, y) a) = tangentVector e (t, (foot (0, y)).2) (R' t y a) :=
      (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
        L (tangentVector e (t, y) a)) (Filter.EventuallyEq.mfderiv_eq h2)).symm.trans
          (hR'.mfderiv_apply (t, y) ht a)
    exact (congrArg (fun z => (tangentVector e (t, z) (R' t y a) : ℝ × EuclideanSpace ℝ (Fin 3)))
      h3).symm.trans (h4.symm.trans (hy₁ t a))
  mem t y hy hS := h.mem 0 y (hy.trans_le hd) hS

/-- **The static normal section of a surface may be given** near a closed set. -/
theorem StillSet.HasSurface.hasStaticSections_of_isGivenSection [Finite J] [Finite ι]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : Y → Fin 3 → ℝ}
    {μ : Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
    {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {s : Y → ℍ[ℝ]}
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V Z a a' fun _ => s) (hN : N.IsSlow 1)
    {K' : Set Y} {σ₁ P₁ B₁ : Y → ℍ[ℝ]}
    (h₁ : N.IsGivenSection (fun _ => v) T (fun _ => s) K K' (fun _ => σ₁) (fun _ => P₁)
      (fun _ => B₁) f₁ R₁) (hS : IsClosed S) (hSK : S ⊆ interior K) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    N.HasStaticSections v μ T k V s fun σ P B d foot R =>
      d ≤ d₀ ∧ AgreesNear K S (fun _ => σ₁) (fun _ => P₁) (fun _ => B₁) f₁ R₁ σ P B d foot R := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  intro r hr ε hε
  obtain ⟨r₁, hr₁, hr₁r, hr₁T⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ i, r₁ ≤ (T i).radius / 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ r ∧ ∀ i, t ≤ (T i).radius / 2 :=
      ((eventually_le_nhds hr).and (eventually_all.2 fun i =>
        eventually_le_nhds (half_pos (T i).radius_pos))).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h1).exists
  obtain ⟨V', hVV', hV'N, σ, P, B, d, foot, R, h2, hσ, h4, h5, -⟩ :=
    h.hasStaticSections hu hu0 hN r₁ hr₁ ε hε
  have hR₀ (i : ι) := (T i).radius_pos
  have hKΩ : ∀ᶠ y in 𝓝ˢ K', ∀ t : ℝ,
      (t, y) ∈ (univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r₁} : Set (ℝ × Y)) := by
    filter_upwards [N.isClosed_carrier.isOpen_compl.mem_nhdsSet.2
      (disjoint_left.1 h₁.disjoint_carrier), eventually_all.2 fun i =>
        ((T i).isClosed_image_le (d := (T i).radius / 2)
          (by linarith [hR₀ i])).isOpen_compl.mem_nhdsSet.2 fun y hy h => by
            obtain ⟨p, hp, rfl⟩ := h
            exact disjoint_left.1 (h₁.disjoint_tube i) hy
              ⟨p, lt_of_le_of_lt (show ‖p.2‖ ≤ _ from hp) (by linarith [hR₀ i]), rfl⟩]
      with y hy hy' t
    exact ⟨trivial, fun h => hy (interior_subset (hV'N (subset_closure h))), fun i _ ⟨p, hp, h⟩ =>
      hy' i ⟨p, (show ‖p.2‖ < r₁ from hp).le.trans (hr₁T i), h⟩⟩
  have hst {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f 0) :=
    hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨χ, h01, hχ0, hχ1, h6, h7, -, h8⟩ := h₁.exists_joined hn hn1 hv hv1 h2 hσ (fun j => by
    fin_cases j
    exacts [.const he (hst (f := fun _ => σ) hσ.contMDiff),
      .const he (hst (f := fun _ => P) hσ.contMDiff_form),
      .const he (hst (f := fun _ => B) hσ.contMDiff_spinor)]) h4 hKΩ
  have h9 := h₁.isJoined h.toIsContinued h.subset_interior (fun t y => hc.trans_le (hμ t y)) h5 h01
    hχ0
  obtain ⟨d₁, foot₁, R', hd₁, hR, hag⟩ := h₁.exists_isRetraction hu hu0 hv.toHasBoundedDerivs hv1 h6
    h7 h8 hKΩ (hχ1.mono fun y hy t => by simp [hy]) hS hSK hd₀
  obtain ⟨d₂, hd₂, R₂, hR₂⟩ := hR.exists_static hn hv.toHasBoundedDerivs h6
  have hΩ : univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r} ⊆
      (univ ×ˢ {y | y ∉ V' ∧ ∀ i, 1 < k i → y ∉ (T i).image r₁} : Set (ℝ × Y)) :=
    prod_mono_right fun y hy => ⟨hy.1, fun i hi h => hy.2 i hi ((T i).image_subset hr₁r h)⟩
  refine ⟨V', hVV', hV'N, fun y => σ y + χ y • (σ₁ y - σ y), fun y => P y + χ y • (P₁ y - P y),
    fun y => B y + χ y • (B₁ y - B y), d₂, fun y => (foot₁ (0, y)).2, R₂, h6, h7.mono hΩ,
    h8.mono hΩ le_rfl fun _ _ => rfl, h9, hR₂,
    fun d' hd' => ⟨hd'.2.trans (hd₂.2.trans hd₁), ?_⟩⟩
  exact (hag d₁ ⟨hR.pos, le_rfl⟩).static he (hst (f := fun _ => _) h6.contMDiff).continuous
    (eventually_of_mem (isOpen_interior.mem_nhdsSet.2 h₁.subset_interior) fun y hy t =>
      h₁.mfderiv_apply t y hy) (hd'.2.trans hd₂.2) (hR₂.mono hd'.1 hd'.2)

end SeibergWitten.VortexEnd
