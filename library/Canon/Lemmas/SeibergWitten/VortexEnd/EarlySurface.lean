/-
Sections with zeros along a surface at early times.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.FollowingSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd

/-!
# The early end of a surface

A surface in the product of the line with a three-manifold tends to the zeros of a section that does
not move. Then at early times there is a section with zeros along the surface that comes to rest.

## Main result

* `SeibergWitten.VortexEnd.exists_earlySection`
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {v₀ : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ} {V₀ V : Set Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
    v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
  (hV₀ : IsClosed V₀) (hV : IsOpen V) (hV₀V : V₀ ⊆ V) (hVv : ∀ t, ∀ y ∈ V, v t y = v 0 y)
  {S : Set (ℝ × Y)} (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p)

include hn hn1 hv hv1 hT hV₀ hV hV₀V hVv hS

/-- **The early end of a surface.** A section on `Y` whose zeros are the limit of the surface `S` is
followed by one with the zeros `S`. -/
theorem exists_earlySection {Z : Set Y} {ν : ι → ℝ} {α β : (i : ι) → Fin (k i) → ℂ → ℂ}
    {x : Y → ℍ[ℝ]}
    (hx : IsSurfaceSection he u (fun _ => v₀) T k k k ν V₀ (univ ×ˢ Z) α β fun _ => x)
    (hST : ∀ᶠ t in atBot, ∀ i, ∀ y ∈ (T i).image (T i).radius, (t, y) ∉ S)
    (hZT : ∀ i, ∀ y ∈ (T i).image (T i).radius, y ∉ Z)
    (hψ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ δ > 0, ∀ᶠ b in atBot, ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
      (∀ t, Function.Bijective (φ t)) ∧ (∀ t y, (y, φ t y) ∈ O) ∧ (∀ t, ∀ y ∈ V, φ t y = y) ∧
      (∀ t i, ∀ y ∈ (T i).image (T i).radius, φ t y = y) ∧ ∀ t ≤ b, ∀ y ∉ V₀,
        (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ((t, y) ∈ S ↔ φ t y ∈ Z))
    (hSV : ∀ t, ∀ y ∈ V \ V₀, (t, y) ∈ S ↔ y ∈ Z)
    (hv₀ : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (v₀ y))) :
    ∃ (a : ℝ) (σ : ℝ → Y → ℍ[ℝ]), IsSteady e σ ∧
      (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z) ∧
      (∀ t i, ∀ y ∈ (T i).image ((T i).radius / 2), σ t y = x y) ∧
      (∀ p : ℝ × Y, p.1 ≤ a → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p) ∧
      (∃ C, ∀ t i, ∀ y ∈ (T i).image (T i).radius, ‖x y‖ ≤ C * ‖σ t y‖) ∧
      ∃ c > 0, ∀ t ≤ a, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 3)) → ‖σ t y‖ < c →
        ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          c * ‖w‖ ≤ ‖normalVector e σ t y w‖ := by
  have hr (i : ι) := (T i).radius_pos
  have hv₀' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀ :=
    hx.isSteady_field.contMDiff.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have hx' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x :=
    hx.isSteady.contMDiff.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have hvV (t : ℝ) {y : Y} (hy : y ∈ V) : v t y = v₀ y :=
    tendsto_nhds_unique (by simp only [hVv _ y hy, tendsto_const_nhds]) (hv₀ y)
  have hvT (t : ℝ) {i : ι} {y : Y} (hy : y ∈ (T i).image (T i).radius) : v t y = v₀ y := by
    obtain ⟨p, hp, rfl⟩ := hy
    exact tendsto_nhds_unique (by simp only [(hT i _ p hp).1, tendsto_const_nhds]) (hv₀ (T i p))
  -- a small motion
  obtain ⟨O, hO, hOv⟩ := exists_nhdsSet_diagonal (he := he) (u := u) hn hv (.inr rfl)
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨b, ⟨⟨φ, hφ, hφb, hφO, hφV, hφT, hφS⟩, hbT⟩, hbv⟩ := (((hψ O hO (1 / 100)
    (by norm_num)).and (eventually_forall_le_atBot.2 hST)).and
      ((tendsto_atTop_add_const_right atBot (-1 : ℝ) tendsto_neg_atBot_atTop).eventually
        hOv)).exists
  obtain ⟨τ, hτv, hτb, hτ⟩ := hv.exists_delay he (.inr rfl) (-b)
  have hτ' {t : ℝ} (ht : t < b) (y : Y) : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), τ q.1 = q.1 := by
    filter_upwards [continuousAt_fst.eventually_lt_const (show (t, y).1 < b from ht)] with q hq
      using hτ _ (by linarith)
  -- the regions
  set W := V ∪ ⋃ i, (T i).image (T i).radius
  have hW : IsOpen W := hV.union (isOpen_iUnion fun i => (T i).isOpen_image he le_rfl)
  have hWv (t : ℝ) {y : Y} (hy : y ∈ W) : v t y = v₀ y ∧ ∀ s, φ s y = y := by
    rcases hy with hy | hy
    · exact ⟨hvV t hy, fun s => hφV s y hy⟩
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      exact ⟨hvT t hy, fun s => hφT s i y hy⟩
  obtain ⟨N, hN, hN', hNW⟩ := normal_exists_closure_subset
    (hV₀.union (isClosed_iUnion_of_finite fun i => (T i).isClosed_image_le
      (half_lt_self (hr i)))) hW (union_subset_union hV₀V (iUnion_mono fun i =>
        image_mono fun p hp => lt_of_le_of_lt hp (half_lt_self (hr i))))
  have hNV {y : Y} (hy : y ∈ V₀) : y ∈ N := hN' (.inl hy)
  have hNT {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ (T i).radius / 2) : T i p ∈ N :=
    hN' (.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩))
  have hNi : N ⊆ interior (closure N) := hN.subset_interior_closure
  have hxW (t : ℝ) (ht : t < b) {y : Y} (hy : y ∈ W \ V₀) :
      IsMovingSectionAt he u T k S (fun t => v (τ t)) (fun _ => x) (t, y) := by
    refine (hx.isMovingSectionAt (t, y) hy.2).congr_field ?_
    have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), q ∈ S ↔ q.2 ∈ Z := by
      rcases hy.1 with h | h
      · filter_upwards [continuousAt_snd.eventually_mem ((hV.sdiff hV₀).mem_nhds ⟨h, hy.2⟩)]
          with q hq using hSV q.1 q.2 hq
      · obtain ⟨i, h⟩ := mem_iUnion.1 h
        filter_upwards [continuousAt_fst.eventually_lt_const (show (t, y).1 < b from ht),
          continuousAt_snd.eventually_mem (((T i).isOpen_image he le_rfl).mem_nhds h)] with q hq hq'
          using iff_of_false (hbT _ hq.le i _ hq') (hZT i _ hq')
    filter_upwards [h1, continuousAt_snd.eventually_mem (hW.mem_nhds hy.1)] with q hq hq'
      using ⟨(hWv _ hq').1, hq.trans (by simp)⟩
  have hcore {y : Y} (hy : y ∉ closure N) : ¬∃ i t, k i ≠ 0 ∧ y = T i (t, 0) := by
    rintro ⟨i, t, -, rfl⟩
    exact hy (subset_closure (hNT (by simpa using (half_pos (hr i)).le)))
  have hyV {y : Y} (hy : y ∉ closure N) : y ∉ V₀ := fun h => hy (subset_closure (hNV h))
  have hφv (t : ℝ) (y : Y) : ‖imQ (v (τ t) y - v₀ (φ t y))‖ ≤ 1 / 100 :=
    le_of_tendsto (((by fun_prop : Continuous fun a => ‖imQCLM (v (τ t) y - a)‖).tendsto _).comp
      (hv₀ (φ t y))) <| by
        filter_upwards [eventually_le_atBot b] with s hs
          using (hbv _ _ (by linarith [hτb t]) (by linarith) _ (hφO t y)).1
  have hφW (t : ℝ) : MapsTo (φ t) Wᶜ Wᶜ := fun y hy h => hy (by
    rwa [← (hφb t).1 ((hWv 0 h).2 t)])
  have hxZ {y : Y} (hy : y ∉ closure N) := hx.isMovingSectionAt (0, y) (hyV hy)
  obtain ⟨σ, hσ, hσv, hσx, hσS, ⟨c, hc, hσc⟩, C, hC⟩ := exists_isMovingSectionAt_of_isSmallMotion
    (he := he) (u := u) (T := T) (k := k) (S := S) hn hn1 hτv (fun t y => hv1 _ y) hv₀'
    (hx.dotProduct_self 0) (V := V₀) (W := W) (W' := closure N) (Z := Z) hx' (hx.imQ_mul 0)
    (fun y hy => ((hxZ hy).eventually_eq_zero_iff.self_of_nhds.trans
      (or_iff_left (hcore hy))).trans (by simp))
    (fun y hy => ⟨(hxZ hy.2).exists_ne_zero ⟨trivial, hy.1⟩, fun h => ⟨0, by simp, by
      rw [(hxZ hy.2).eventually_defect.self_of_nhds ⟨trivial, hy.1⟩ h, norm_zero]
      positivity⟩⟩) hφ (fun t y => ⟨hφv t y, (hbv b b (by linarith) (by linarith) _
      (hφO t y)).2⟩) (b₀ := 1 - b) (.inr rfl)
    (fun t ht y hy => hφS t (by linarith) y (hyV hy) fun i ⟨p, hp, h⟩ =>
      hy (subset_closure (h ▸ hNT (le_of_lt hp))))
    (fun t ht y hy => (hS (t, y) hy).imp fun ρ h => h.congr_field
      ((hτ' (by linarith) y).mono fun q hq => ⟨by rw [hq], .rfl⟩)) hW isClosed_closure
    hNW (fun y hy => hNi (hNV hy)) (fun i t _ => hNi (hNT (by simpa using (half_pos (hr i)).le)))
    (fun t y hy => ⟨(hWv _ hy).1, (hWv 0 hy).2 t⟩) hφW
    fun t ht y hy => hxW t (by linarith) hy
  obtain ⟨c', hc', hxc⟩ := hx.exists_le
  refine ⟨b - 2, σ, hσ, fun y hy => ?_, fun t i y ⟨p, hp, h⟩ => h ▸ hσx t _ (subset_closure
    (hNT (le_of_lt hp))), fun p hp hp' => (hσS p.1 (by linarith) p.2 hp').congr_field ((hτ' (by
      linarith) p.2).mono fun q hq => ⟨by rw [hq], .rfl⟩), ⟨C, fun t i y hy => ?_⟩, min c c',
    lt_min hc hc', fun t ht y hy h0 w hw => ?_⟩
  · filter_upwards [hN.mem_nhds (hNV hy)] with z hz t using hσx t z (subset_closure hz)
  · simpa only [hφT t i y hy] using hC t y
  · by_cases hyN : y ∈ interior (closure N)
    · have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ q.1 q.2 = x q.2 := by
        filter_upwards [continuousAt_snd.eventually_mem (isOpen_interior.mem_nhds hyN)] with q hq
          using hσx _ _ (interior_subset hq)
      have h2 : normalVector e σ t y w = normalVector e (fun _ => x) t y w := by
        rw [normalVector, pathDeriv_congr (g := fun _ => x) h1, normalVector]
      rw [h2]
      refine le_trans ?_ (hxc t y hy ?_ w ?_)
      · gcongr
        exact min_le_right c c'
      · rw [← h1.self_of_nhds]
        exact h0.trans_le (min_le_right c c')
      · rwa [← (hWv t (hNW (interior_subset hyN))).1]
    · refine le_trans ?_ (hσc t y hyN (h0.trans_le (min_le_left c c')) w ?_)
      · gcongr
        exact min_le_left c c'
      · rwa [hτ t (by linarith)]

end SeibergWitten.VortexEnd
