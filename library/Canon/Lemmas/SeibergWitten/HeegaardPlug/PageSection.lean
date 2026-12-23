/-
Sections with the zeros of a page outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSectionExists

/-!
# The section of lines and a page

A section of the spinor line bundle that does not move has zeros on some lines. We change it such
that it vanishes on a page outside the plug, too. At late times the page is one more sheet at the
short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isSurfaceSection_plane`: the section.
-/

open Complex Filter SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The identity is a small motion. -/
theorem isSmallMotion_id {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsSmallMotion e δ fun _ => id where
  contMDiff := contMDiff_snd
  isSteady _ hf := .const he hf
  exists_mfderiv_apply t y h := ⟨h, by simpa using mul_nonneg hδ (norm_nonneg h),
    congrArg (fun L => L (tangentVector e (t, y) h)) (mfderiv_id (I := 𝓘(ℝ, ℝ).prod (𝓡 3)))⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- **The section of lines and a page.** A static section with the zeros `Z` can be changed such
that it vanishes on a page outside the plug, too. -/
theorem PlugField.exists_isSurfaceSection_plane (hT : 6 < T) (hTi : Irrational T)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hu : ∀ y ∈ F.short.image F.short.radius, direction he u y = ![-1, 0, 0])
    {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (hFσ : ∀ᶠ y in 𝓝ˢ (F.slice σ₀.im), v y = F.field y ∧ ∀ k, e k y = F.frame k y)
    {V₀ V₁ V : Set M} (hV₁ : IsClosed V₁) (hV : IsOpen V) (hV₀₁ : V₀ ⊆ V₁) (hV₁V : V₁ ⊆ V)
    (hVσ : Disjoint V (F.slice σ₀.im)) {r : ℝ} (hr : 0 < r) (hrF : r ≤ F.short.radius)
    (hvT : ∀ y ∈ F.short.image r, v y = ![1, 0, 0])
    (hVT : Disjoint V (F.short.image r)) {Z : Set M} (hZ : IsClosed Z)
    (hZσ : Disjoint Z (F.slice σ₀.im)) (hZT : Disjoint Z (F.short.image r)) {s : M → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hsv : ∀ y, imQ (v y) * s y = s y * imQ (direction he u y)) {k : ℕ}
    (hsS : ∀ y ∉ V₀, IsSectionAt he u v (fun _ : Unit => F.short.congr hF) (fun _ => k)
      (univ ×ˢ Z) (fun _ => s) (0, y))
    {n : ℤ} (hsT : ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      s (F.short p) = orbitSpinor (exp (2 * Real.pi * I * n * p.1) * p.2 ^ k))
    (hs0 : ∀ y ∈ V₀, s y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => s) 0 y w = 0 → w = 0) :
    ∃ (a' : Fin (k + 1) → ℂ → ℂ) (σ : ℝ → M → ℍ[ℝ]), IsSurfaceSection he u (fun _ => v)
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k) (fun _ => k)
      (fun _ => k + 1) (fun _ => F.short.rotation 0) V₀ (univ ×ˢ Z ∪ F.plane σ₀)
      (fun _ _ _ => 0) (fun _ => a') σ ∧ (∃ R, HasRate (2 * π / T) R a' 1) ∧
        ∀ t, ∀ y ∈ V₁, σ t y = s y := by
  have hT0 : 0 < T := by linarith
  have hrr : F.short.image r ⊆ F.short.image F.short.radius :=
    image_mono fun p hp => lt_of_lt_of_le hp hrF
  set X : Set (ℝ × M) := univ ×ˢ Z ∪ F.plane σ₀ with hX
  obtain ⟨c', a', S₁, hc', ha', hra⟩ :=
    F.exists_isPolynomialEnd_plane (he := he) hT hTi hF hu σ₀ k hr hrF
  obtain ⟨S₀, hS₀⟩ := F.exists_le_of_mem_plane hT0 σ₀
  have hXV (t : ℝ) (y : M) (hy : (t, y) ∉ F.plane σ₀) : (t, y) ∈ X ↔ y ∈ Z := by
    simp [hX, hy]
  have hVX (t : ℝ) (y : M) (hy : y ∈ V) : (t, y) ∈ X ↔ y ∈ Z :=
    hXV t y fun h => disjoint_left.1 hVσ hy (PlugField.mem_slice_of_mem_plane h)
  -- the pages lie in the tube at late times
  have hlate : ∀ᶠ t : ℝ in atTop, ∀ y ∉ F.short.image (r / 2), (t, y) ∉ F.plane σ₀ := by
    obtain ⟨ε, hε, h1⟩ := F.exists_forall_mem_short (half_pos hr) ((half_le_self hr.le).trans hrF)
    have h2 : Tendsto (fun t : ℝ => Real.exp (2 * π / T * (σ₀.re - t))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by positivity) ?_)
      exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
    filter_upwards [h2.eventually_lt_const hε] with t ht y hy h
    refine hy (h1 y ?_)
    rw [PlugField.mem_plane_iff.1 h, norm_exp_time]
    exact ht
  have hc1 : IsPolynomialEnd he u (fun _ => ![1, 0, 0])
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k)
      (X ∩ {p | ∃ _ : Unit, p.2 ∈ F.short.image r}) 1 c' := by
    convert hc' using 1
    ext p
    have h1 : p.2 ∈ F.short.image r → (p ∈ X ↔ p ∈ F.plane σ₀) := fun h =>
      ⟨fun h2 => h2.resolve_left fun h3 => disjoint_left.1 hZT h3.2 h, .inr⟩
    simp only [exists_const]
    exact and_congr_left h1
  have hsh {C : Set (ℝ × M)} {σ : ℝ → M → ℍ[ℝ]} {p : ℝ × M}
      (h : IsMovingSectionAt he u (fun _ : Unit => F.short.congr hF) (fun _ => k) C (fun _ => v) σ
        p) : IsMovingSectionAt he u (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k)
        C (fun _ => v) σ p := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
  -- local sections
  have hoff (p : ℝ × M) (hp : p.2 ∉ V₀) (hp' : p ∉ F.plane σ₀) : IsMovingSectionAt he u
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k) X (fun _ => v) (fun _ => s)
      p := by
    refine hsh ((isSectionAt_const (hsS p.2 hp) p.1).congr_field ?_)
    filter_upwards [PlugField.isClosed_plane.isOpen_compl.mem_nhds hp'] with q hq
    exact ⟨rfl, (hXV q.1 q.2 hq).trans (by simp)⟩
  have hS' (p : ℝ × M) (hp : p.2 ∉ V₀) : ∃ τ, IsMovingSectionAt he u
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k) X (fun _ => v) τ p := by
    by_cases hpX : p ∈ F.plane σ₀
    · have h1 := PlugField.mem_slice_of_mem_plane hpX
      refine PlugField.exists_isMovingSectionAt_plane hT hσ₀ hpX hn hn1 hv hv1
        (eventually_nhdsSet_iff_forall.1 hFσ _ h1) ?_ fun _ t _ =>
          PlugField.ne_short_of_mem_plane hpX t
      filter_upwards [continuousAt_snd.eventually (hZ.isOpen_compl.mem_nhds fun h =>
        disjoint_left.1 hZσ h h1)] with q hq
      exact or_iff_right fun h => hq h.2
    · exact ⟨_, hoff p hp hpX⟩
  have hx0 (y : M) (hy : y ∈ V₁) (hsy : s y = 0) (w : ℍ[ℝ])
      (hw : imQ (v y) * w = w * imQ (direction he u y))
      (hw0 : normalVector e (fun _ => s) 0 y w = 0) : w = 0 := by
    by_cases hy0 : y ∈ V₀
    · exact hs0 y hy0 hsy w hw hw0
    refine (hsS y hy0).isTransverseAt hn (hv.comp contMDiff_snd) (fun _ => hv1) ?_ w hw hw0
    refine ((hsS y hy0).eventually_eq_zero_iff.self_of_nhds.1 hsy).resolve_right ?_
    exact fun ⟨_, t, _, ht⟩ => disjoint_left.1 hVT (hV₁V hy) ⟨(t, 0), by simpa, ht.symm⟩
  have hid {O : Set (M × M)} (hO : O ∈ 𝓝ˢ (diagonal M)) (y : M) : (y, id y) ∈ O :=
    subset_of_mem_nhdsSet hO rfl
  obtain ⟨σ, hσ, hσs⟩ := SeibergWitten.VortexEnd.exists_isSurfaceSection
    (T := fun _ : Unit => (F.short.congr hF).shrink hr hrF) hn hn1 (.const he hv) (fun _ => hv1)
    (fun i j h => (h rfl).elim)
    (fun _ t p hp => ⟨hvT _ ⟨p, hp, rfl⟩, hu _ (hrr ⟨p, hp, rfl⟩)⟩) hV₁ hV hV₁V
    (fun _ => hVT) (fun _ _ _ => rfl) (fun p hp => hS' p fun h => hp (hV₀₁ h)) hc1
    (fun O hO δ hδ => by
      obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hlate
      filter_upwards [eventually_ge_atTop b₀] with b hb
      refine ⟨fun _ => id, isSmallMotion_id he hδ.le, fun _ => Function.bijective_id,
        fun _ => hid hO, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun t ht y _ hy => ?_⟩
      exact (hXV t y (hb₀ t (hb.trans ht) y (hy ()))).trans (hXV b y (hb₀ b hb y (hy ()))).symm)
    (fun p hp _ t _ h => hp.elim (fun h1 => disjoint_left.1 hZT h1.2 ⟨(t, 0), by simpa, h.symm⟩)
      fun h1 => PlugField.ne_short_of_mem_plane h1 t h)
    (ν := fun _ => F.short.rotation 0)
    (fun _ _ t => by
      obtain ⟨k, hk⟩ := F.short_rotation
      exact ⟨(hk t).trans (hk 0).symm, F.short_shear t⟩)
    (fun _ _ => ha') ((eventually_lt_atBot S₀).mono fun t ht _ y hy h => h.elim
      (fun h1 => disjoint_left.1 hZT h1.2 hy) fun h1 => (hS₀ _ h1).not_gt ht)
    (Z := Z) (fun _ y hy h => disjoint_left.1 hZT h hy)
    (fun O hO δ hδ => by
      filter_upwards [eventually_lt_atBot S₀] with b hb
      exact ⟨fun _ => id, isSmallMotion_id he hδ.le, fun _ => Function.bijective_id,
        fun _ => hid hO, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun t ht y _ _ =>
          hXV t y fun h => (hS₀ _ h).not_gt (ht.trans_lt hb)⟩)
    (fun t y hy => hVX t y hy.1) (fun _ => tendsto_const_nhds) hs hsv
    (fun y hy => hsh (hsS y fun h => hy (hV₀₁ h))) (d := fun _ => n)
    (fun _ p hp => by
      rw [show ((F.short.congr hF).shrink hr hrF).period = 1 from F.short_period, ofReal_one,
        div_one]
      exact hsT p hp) hx0
  refine ⟨a', σ, { hσ with isMovingSectionAt := fun p hp => ?_ }, ⟨S₁, hra⟩,
    fun t y hy => (hσs y hy).self_of_nhds t⟩
  by_cases hp1 : p.2 ∈ V₁
  · refine (hoff p hp fun h => disjoint_left.1 hVσ (hV₁V hp1)
      (PlugField.mem_slice_of_mem_plane h)).congr ?_
    filter_upwards [continuousAt_snd.eventually (hσs p.2 hp1)] with p' hp' using hp' p'.1
  · exact hσ.isMovingSectionAt p hp1

end SeibergWitten.HeegaardPlug
