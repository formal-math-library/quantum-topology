/-
A smooth embedded path from a homotopy of the feet to a simple one.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EndTrack
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RadialArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RadialHomotopy

/-!
# Smoothing the path of two feet

Two smooth arcs of a level follow one another and deform with fixed ends, off a finite set save
their middle point, to a simple path off that set. Then they deform so to a smooth embedded curve
with their germs at the two ends: near the simple path it is an embedded arc, and in discs round the
ends it turns in logarithmic coordinates as often as the homotopy does.

## Main results

* `Manifold3.SeifertIsotopy.exists_smooth_path_of_homotopy`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {h : M → ℝ} {T δ : ℝ} {Θ : ℝ → M → M}

/-- Radial discs for the germs of two curves at different points of a finite set `K` of the level
are disjoint and meet `K` at their centres only. -/
theorem exists_disjoint_radial_levelDiscs (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {V₀ V₂ : ℝ → M}
    (hV₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ V₀) (hV₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ V₂)
    (hV₀t : ∀ u ∈ Icc (0 : ℝ) 1, h (V₀ u) = T) (hV₂t : ∀ u ∈ Icc (0 : ℝ) 1, h (V₂ u) = T)
    (hV₀v : curveVelocity V₀ 0 ≠ 0) (hV₂v : curveVelocity V₂ 0 ≠ 0) (hne : V₀ 0 ≠ V₂ 0)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {K : Set M}
    (hK : (K ∩ h ⁻¹' {T}).Finite) :
    ∃ (q₀ q₂ : ℂ → M) (Q₀ Q₂ : M → ℂ) (O₀ O₂ : Set M) (R₀ R₂ η : ℝ),
      IsLevelDisc h T q₀ Q₀ O₀ R₀ ∧ IsLevelDisc h T q₂ Q₂ O₂ R₂ ∧ q₀ 0 = V₀ 0 ∧ q₂ 0 = V₂ 0 ∧
      0 < η ∧ η < R₀ ∧ η < R₂ ∧ (∀ u ∈ Icc 0 η, q₀ (u : ℂ) = V₀ u) ∧
      (∀ u ∈ Icc 0 η, q₂ (u : ℂ) = V₂ u) ∧ Disjoint (q₀ '' ball 0 R₀) (q₂ '' ball 0 R₂) ∧
      (∀ y ∈ q₀ '' ball 0 R₀, y ∈ K → y = q₀ 0) ∧ ∀ y ∈ q₂ '' ball 0 R₂, y ∈ K → y = q₂ 0 := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨q₀, Q₀, O₀, R₀, η₀, hq₀, hc₀, hη₀, -, hW₀⟩ :=
    exists_radial_levelDisc hh hV₀ one_pos hV₀t hV₀v (hreg _ (hV₀t 0 h0I))
  obtain ⟨q₂, Q₂, O₂, R₂, η₂, hq₂, hc₂, hη₂, -, hW₂⟩ :=
    exists_radial_levelDisc hh hV₂ one_pos hV₂t hV₂v (hreg _ (hV₂t 0 h0I))
  obtain ⟨U₀, U₂, hU₀, hU₂, hU₀p, hU₂p, hUd⟩ := t2_separation hne
  have hclosed : ∀ p : M, IsClosed ((K ∩ h ⁻¹' {T}) \ {p}) := fun p =>
    (hK.subset sdiff_subset).isClosed
  obtain ⟨r₀, hr₀, hr₀le, hr₀U⟩ := hq₀.exists_image_ball_subset
    (hU₀.sdiff (hclosed (V₀ 0))) (by rw [hc₀]; exact ⟨hU₀p, fun hm => hm.2 rfl⟩)
  obtain ⟨r₂, hr₂, hr₂le, hr₂U⟩ := hq₂.exists_image_ball_subset
    (hU₂.sdiff (hclosed (V₂ 0))) (by rw [hc₂]; exact ⟨hU₂p, fun hm => hm.2 rfl⟩)
  set η := min (min η₀ η₂) (min (r₀ / 2) (r₂ / 2))
  have hη : η ≤ η₀ ∧ η ≤ η₂ ∧ η ≤ r₀ / 2 ∧ η ≤ r₂ / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨q₀, q₂, Q₀, Q₂, _, _, r₀, r₂, η, hq₀.shrink hr₀ hr₀le, hq₂.shrink hr₂ hr₂le, hc₀, hc₂,
    lt_min (lt_min hη₀ hη₂) (lt_min (half_pos hr₀) (half_pos hr₂)), by linarith [hη.2.2.1],
    by linarith [hη.2.2.2], fun u hu => hW₀ u ⟨hu.1, hu.2.trans hη.1⟩,
    fun u hu => hW₂ u ⟨hu.1, hu.2.trans hη.2.1⟩,
    disjoint_left.2 fun y hy hy' => disjoint_left.1 hUd (hr₀U hy).1 (hr₂U hy').1,
    fun y hy hyK => ?_, fun y hy hyK => ?_⟩
  · rw [hc₀]
    by_contra hn
    exact (hr₀U hy).2
      ⟨⟨hyK, ((hq₀.mem_image_iff hr₀le).1 hy).1⟩, hn⟩
  · rw [hc₂]
    by_contra hn
    exact (hr₂U hy).2
      ⟨⟨hyK, ((hq₂.mem_image_iff hr₂le).1 hy).1⟩, hn⟩

variable [CompactSpace M]

/-- **A smooth path with the germs of two arcs.** The arcs `W` and `W'` deform by `G`, with fixed
ends and off `K` save the point `p₁`, to a simple path off `K`. So they deform likewise, keeping
their germs at the ends, to a smooth embedded curve off `K`. -/
theorem exists_smooth_path_of_homotopy (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ T δ) {K : Set M} (hK : IsClosed K) (hKfin : (K ∩ h ⁻¹' {T}).Finite)
    {W W' : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) (hW' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W')
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWt' : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T)
    (hWv : curveVelocity W (-1) ≠ 0) (hWv' : curveVelocity W' 1 ≠ 0) {p₁ : M}
    (hp₀ : W (-1) ∈ K) (hp₀₁ : W (-1) ≠ p₁) (hp₂ : W' 1 ∈ K) (hp₂₁ : W' 1 ≠ p₁)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 3))
    (hGt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (G p) = T)
    (hGl : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, r) = W r)
    (hGr : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, 2 + r) = W' r)
    (hGend : ∀ s ∈ Icc (0 : ℝ) 1, G (s, -1) = W (-1) ∧ G (s, 3) = W' 1)
    (hGoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, G (s, r) ∈ K → G (s, r) = p₁)
    (hGinj : InjOn (fun r => G (1, r)) (Icc (-1) 3))
    (hGoff1 : ∀ r ∈ Ioo (-1 : ℝ) 3, G (1, r) ∉ K) :
    ∃ (D : ℝ → M) (ζ : ℝ) (H : ℝ × ℝ → M), 0 < ζ ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D ∧
      (∀ r, h (D r) = T) ∧ (∀ r, curveVelocity D r ≠ 0) ∧ InjOn D (Icc (-1) 3) ∧
      (∀ r ∈ Ioo (-1 : ℝ) 3, D r ∉ K) ∧ (∀ r ∈ Icc (-1 : ℝ) (-1 + ζ), D r = W r) ∧
      (∀ r ∈ Icc (1 - ζ) 1, D (2 + r) = W' r) ∧ ContinuousOn H (Icc 0 1 ×ˢ Icc (-1) 3) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (H p) = T) ∧
      (∀ r ∈ Icc (-1 : ℝ) 1, H (0, r) = W r) ∧ (∀ r ∈ Icc (-1 : ℝ) 1, H (0, 2 + r) = W' r) ∧
      (∀ r ∈ Icc (-1 : ℝ) 3, H (1, r) = D r) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ -1 + ζ ∨ 3 - ζ ≤ r → H (s, r) = D r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, H (s, r) ∈ K → H (s, r) = p₁ := by
  classical
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the two radial discs
  have hrev : curveVelocity (fun u => W' (1 - u)) 0 ≠ 0 := by
    rw [curveVelocity_comp (hW'.mdifferentiableAt (by simp)) ((hasDerivAt_id' (0 : ℝ)).const_sub 1),
      show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp, sub_zero]
    exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) hWv')
  have hfwd : curveVelocity (fun u => W (-1 + u)) 0 ≠ 0 := by
    rw [curveVelocity_comp (hW.mdifferentiableAt (by simp))
      ((hasDerivAt_id' (0 : ℝ)).const_add (-1)), add_zero]
    exact hWv
  have hne : (fun u => W (-1 + u)) 0 ≠ (fun u => W' (1 - u)) 0 := fun he => by
    simp only [add_zero, sub_zero] at he
    have := hGinj (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
      (((hGend 1 h1I).1.trans he).trans (hGend 1 h1I).2.symm)
    norm_num at this
  obtain ⟨q₀, q₂, Q₀, Q₂, O₀, O₂, R₀, R₂, η₀, hq₀, hq₂, hc₀, hc₂, hη₀, hη₀R₀, hη₀R₂, hq₀W, hq₂W,
    hdisj, hK₀, hK₂⟩ := exists_disjoint_radial_levelDiscs hh
      (V₀ := fun u => W (-1 + u)) (V₂ := fun u => W' (1 - u))
      (hW.comp (contDiff_const.add contDiff_id).contMDiff)
      (hW'.comp (contDiff_const.sub contDiff_id).contMDiff)
      (fun u hu => hWt _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => hWt' _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) hfwd hrev hne hreg hKfin
  simp only [add_zero] at hc₀
  simp only [sub_zero] at hc₂
  -- the cuts near the ends
  obtain ⟨r₀, ε₀, e₀, hr₀, hr₀R, hε₀η, hε₀', he₀, hxe₀, hG₀, hgap₀⟩ := hq₀.exists_end_cut hG hGt
    (fun s hs => (hGend s hs).1.trans hc₀.symm) hGinj hη₀
  set G' : ℝ × ℝ → M := fun z => G (z.1, 2 - z.2)
  have hr2 : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 3 → 2 - u ∈ Icc (-1 : ℝ) 3 := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hG' : ∀ s u, G' (s, 2 - u) = G (s, u) := fun s u => by simp [G']
  obtain ⟨r₂, ε₂, e₂', hr₂, hr₂R, hε₂η, hε₂', he₂, hxe₂, hG₂, hgap₂⟩ := hq₂.exists_end_cut
    (G := G') (hG.comp (by fun_prop) fun z hz => ⟨hz.1, hr2 hz.2⟩)
    (fun p hp => hGt _ ⟨hp.1, hr2 hp.2⟩)
    (fun s hs => by
      show G (s, 2 - (-1)) = q₂ 0
      rw [hc₂, ← (hGend s hs).2]
      norm_num)
    (fun u hu r hr he => by linarith [hGinj (hr2 hu) (hr2 hr) he]) hη₀
  set e₂ := 2 - e₂'
  have he : e₀ < e₂ := by linarith [he₀.2, he₂.2]
  have heI : Icc e₀ e₂ ⊆ Ioo (-1 : ℝ) 3 := fun u hu =>
    ⟨by linarith [he₀.1, hu.1], by linarith [he₂.1, hu.2]⟩
  have hxI : ContinuousOn (fun r => G (1, r)) (Icc e₀ e₂) :=
    hG.comp (by fun_prop) fun r hr => ⟨h1I, Ioo_subset_Icc_self (heI hr)⟩
  have hxt : ∀ u ∈ Icc e₀ e₂, h (G (1, u)) = T := fun u hu =>
    hGt _ ⟨h1I, Ioo_subset_Icc_self (heI hu)⟩
  -- the neighbourhood of the path
  obtain ⟨hU₀o, -, hU₀, hU₀'⟩ := hq₀.preimage_ball_spec hr₀
  obtain ⟨hU₂o, -, hU₂, hU₂'⟩ := hq₂.preimage_ball_spec hr₂
  set V : Set (M × M) := {z | z.2 ∉ K ∧
    (z.1 ∉ q₀ '' closedBall 0 (r₀ / 2) ∨ z.2 ∈ O₀ ∩ Q₀ ⁻¹' ball 0 r₀) ∧
    (z.1 ∉ q₂ '' closedBall 0 (r₂ / 2) ∨ z.2 ∈ O₂ ∩ Q₂ ⁻¹' ball 0 r₂)}
  have hV : IsOpen V := (hK.isOpen_compl.preimage continuous_snd).inter
    ((((hq₀.isCompact_image (by linarith)).isClosed.isOpen_compl.preimage continuous_fst).union
      (hU₀o.preimage continuous_snd)).inter
    (((hq₂.isCompact_image (by linarith)).isClosed.isOpen_compl.preimage continuous_fst).union
      (hU₂o.preimage continuous_snd)))
  obtain ⟨N, τ, F, hN, hxN, hτ, hτI, -, hF, hF0, hF1, hFt, hFV⟩ :=
    exists_pullback_to_path hh hΘs hΘ he.le hxI hxt
      (hGinj.mono (heI.trans Ioo_subset_Icc_self)) hV fun u hu => by
        refine ⟨hGoff1 u (heI hu), ?_, ?_⟩ <;> rw [or_iff_not_imp_left, not_not] <;>
          rintro ⟨z, hz, hze⟩
        · show G (1, u) ∈ _
          rw [← show q₀ z = G (1, u) from hze]
          exact hU₀' z (closedBall_subset_ball (by linarith) hz)
            (closedBall_subset_ball (half_lt_self hr₀) hz)
        · show G (1, u) ∈ _
          rw [← show q₂ z = G (1, u) from hze]
          exact hU₂' z (closedBall_subset_ball (by linarith) hz)
            (closedBall_subset_ball (half_lt_self hr₂) hz)
  obtain ⟨A, v₀, w₂, hvw, hAc, hAN, hw₂B, harc⟩ := exists_radial_arc hh hreg hq₀ hq₂ hdisj hK
    hK₀ hK₂ hr₀ hr₀R hr₂ hr₂R he hxI hxt (hGinj.mono (heI.trans Ioo_subset_Icc_self))
    (fun u hu => hGoff1 u (heI hu)) hN hxN hxe₀ hxe₂
  -- the tracks
  set S : Set M := {y | h y = T ∧ (y ∈ K → y = p₁)}
  have hGS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc e₀ e₂, G (s, u) ∈ S := fun s hs u hu =>
    ⟨hGt _ ⟨hs, Ioo_subset_Icc_self (heI hu)⟩, hGoff s hs u (heI hu)⟩
  have hFS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, F (s, y) ∈ S := fun s hs y hy =>
    ⟨hFt s hs y hy, fun hm => ((hFV s hs y hy).1 hm).elim⟩
  have hES : ∀ {R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}, IsLevelDisc h T q Q O R →
      (∀ y ∈ q '' ball 0 R, y ∈ K → y = q 0) → ∀ z : ℂ, z.re < Real.log R →
        q (Complex.exp z) ∈ S := fun {R q Q O} hd hc z hz =>
    ⟨(hd.mem _ (hd.exp_mem hz)).1, fun hm => absurd (hd.injOn (hd.exp_mem hz)
      (mem_ball_self hd.pos) (hc _ (mem_image_of_mem _ (hd.exp_mem hz)) hm))
      (Complex.exp_ne_zero z)⟩
  have hYc : ∀ y ∈ N, ∀ e ∈ Icc e₀ e₂,
      ContinuousOn (fun s => pullTrack G τ F s e y) (Icc 0 3) := fun y hy e he' =>
    (continuousOn_pullTrack hG hτ (heI.trans Ioo_subset_Icc_self) hτI hF hF1
      (isClosed_Icc.prod (isClosed_singleton (x := (0 : ℝ)))) continuous_fst continuous_const
      continuousOn_const fun p hp => ⟨hp.1, he', hy⟩).comp (f := fun s : ℝ => (s, (0 : ℝ)))
      (by fun_prop) fun s hs => ⟨hs, rfl⟩
  have hY₀ : ∀ y ∈ N, y ∈ q₀ '' closedBall 0 (r₀ / 2) → ∀ s ∈ Icc (0 : ℝ) 3,
      pullTrack G τ F s e₀ y ∈ q₀ '' ball 0 R₀ ∧ pullTrack G τ F s e₀ y ≠ q₀ 0 :=
    fun y hy hyB s hs => by
    refine ⟨pullTrack_mem_image hr₀R.le (Ioc_subset_Icc_self he₀) hG₀ hgap₀
      ⟨by linarith [(hτI y).1, he₀.1], by linarith [(hτI y).2, he₂.1]⟩ (hF1 y hy)
      (fun s hs => hU₀ _ (hFt s hs y hy) ((hFV s hs y hy).2.1.resolve_left fun hn => hn hyB)) hs,
      fun he' => ?_⟩
    obtain ⟨-, hp⟩ := pullTrack_spec (P := fun z => z ∈ S) hGS hτI (fun s hs => hFS s hs y hy) hs
      (left_mem_Icc.2 he.le)
    exact hp₀₁ (by rw [← hc₀, ← he']; exact hp (by rw [he', hc₀]; exact hp₀))
  have hY₂ : ∀ y ∈ N, y ∈ q₂ '' closedBall 0 (r₂ / 2) → ∀ s ∈ Icc (0 : ℝ) 3,
      pullTrack G τ F s e₂ y ∈ q₂ '' ball 0 R₂ ∧ pullTrack G τ F s e₂ y ≠ q₂ 0 :=
    fun y hy hyB s hs => by
    refine ⟨?_, fun he' => ?_⟩
    · rw [← pullTrack_reflect G τ F s e₂ y, show 2 - e₂ = e₂' by simp [e₂]]
      exact pullTrack_mem_image hr₂R.le (Ioc_subset_Icc_self he₂) hG₂ hgap₂
        ⟨by linarith [(hτI y).2, he₂.1], by linarith [(hτI y).1, he₀.1]⟩
        ((hF1 y hy).trans (hG' 1 (τ y)).symm)
        (fun s hs => hU₂ _ (hFt s hs y hy) ((hFV s hs y hy).2.2.resolve_left fun hn => hn hyB)) hs
    obtain ⟨-, hp⟩ := pullTrack_spec (P := fun z => z ∈ S) hGS hτI (fun s hs => hFS s hs y hy) hs
      (right_mem_Icc.2 he.le)
    exact hp₂₁ (by rw [← hc₂, ← he']; exact hp (by rw [he', hc₂]; exact hp₂))
  have hlog : ∀ {R d : ℝ}, 0 < d → d < R → (Real.log d : ℂ).re < Real.log R ∧
      Complex.exp (Real.log d : ℂ) = (d : ℂ) := fun hd hlt =>
    ⟨by rw [Complex.ofReal_re]; exact Real.log_lt_log hd hlt,
      by rw [← Complex.ofReal_exp, Real.exp_log hd]⟩
  obtain ⟨hw₂N, hw₂T, -⟩ := hAN w₂ (right_mem_Icc.2 hvw.le)
  have hd₂ : 0 < 3 - e₂ ∧ 3 - e₂ ≤ η₀ := ⟨by linarith [he₂.1], by linarith [he₂.2]⟩
  have hd₀ : 0 < e₀ + 1 ∧ e₀ + 1 ≤ η₀ := ⟨by linarith [he₀.1], by linarith [he₀.2]⟩
  obtain ⟨L₂, hL₂, hL₂0, hL₂P⟩ := hq₂.exists_log_track three_pos
    (hYc _ hw₂N _ (right_mem_Icc.2 he.le)) (hY₂ _ hw₂N hw₂B) (L₀ := (Real.log (3 - e₂) : ℂ))
    (hlog hd₂.1 (hd₂.2.trans_lt hη₀R₂)).1 (by
      rw [pullTrack_zero, (hlog hd₂.1 (hd₂.2.trans_lt hη₀R₂)).2, hq₂W _ ⟨hd₂.1.le, hd₂.2⟩,
        ← hGr _ ⟨by linarith [he₂.2], by linarith [he₂.1]⟩]
      congr 2
      ring)
  have h3 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := right_mem_Icc.2 zero_le_three
  obtain ⟨w₀, hw₀, hw₀B, harc'⟩ := harc (L₂ 3) (by
    obtain ⟨hre, hP⟩ := hL₂P 3 h3
    rw [pullTrack_three, hF0 _ hw₂N hw₂T] at hP
    rw [hP, hq₂.left_inv _ (hq₂.exp_mem hre)])
  obtain ⟨hw₀N, hw₀T, -⟩ := hAN w₀ ⟨hw₀.1, hw₀.2.le⟩
  obtain ⟨L₀, hL₀, hL₀0, hL₀P⟩ := hq₀.exists_log_track three_pos
    (hYc _ hw₀N _ (left_mem_Icc.2 he.le)) (hY₀ _ hw₀N hw₀B) (L₀ := (Real.log (e₀ + 1) : ℂ))
    (hlog hd₀.1 (hd₀.2.trans_lt hη₀R₀)).1 (by
      rw [pullTrack_zero, (hlog hd₀.1 (hd₀.2.trans_lt hη₀R₀)).2, hq₀W _ ⟨hd₀.1.le, hd₀.2⟩,
        ← hGl _ ⟨by linarith [he₀.1], by linarith [he₀.2]⟩]
      congr 2
      ring)
  obtain ⟨C, J, c₀, c₂, κ, Λ₀, Λ₂, hC, hc₀w, hw₂c, hcJ, hκ, hCA, hCoff,
    ⟨hΛ₀, hΛ₀w, hΛ₀v, hC₀, hΛ₀im⟩, hΛ₂, hΛ₂w, hΛ₂v, hC₂, hΛ₂im⟩ := harc' (L₀ 3) (by
      obtain ⟨hre, hP⟩ := hL₀P 3 h3
      rw [pullTrack_three, hF0 _ hw₀N hw₀T] at hP
      rw [hP, hq₀.left_inv _ (hq₀.exp_mem hre)])
  obtain ⟨D, χ, η, hDs, hDt, hDv, hDinj, hχc, hχm, hχ0, hχ3, hη, hDC, hχl, hχr⟩ :=
    hC.exists_reparam (show c₀ < c₂ by linarith [hw₀.2]) hcJ
  have hDoff : ∀ r ∈ Ioo (-1 : ℝ) 3, D r ∉ K := fun r hr => by
    rw [hDC r (Ioo_subset_Icc_self hr)]
    exact hCoff _ ⟨hχ0 ▸ hχm hr.1, hχ3 ▸ hχm hr.2⟩
  -- the radial parts
  obtain ⟨ℓ, hℓ, hℓη, hℓκ, hℓe₀, hℓe₂, hℓw₀, hℓw₂⟩ : ∃ ℓ > 0, ℓ ≤ η ∧ ℓ ≤ κ ∧ ℓ ≤ e₀ + 1 ∧
      ℓ ≤ 3 - e₂ ∧ ℓ ≤ w₀ - c₀ ∧ ℓ ≤ c₂ - w₂ :=
    ⟨min (min η κ) (min (min (e₀ + 1) (3 - e₂)) (min (w₀ - c₀) (c₂ - w₂))),
      lt_min (lt_min hη hκ) (lt_min (lt_min hd₀.1 hd₂.1) (lt_min (by linarith) (by linarith))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  set i₀ := -1 + ℓ with hi₀
  set i₂ := 3 - ℓ with hi₂
  have hDW : ∀ r ∈ Icc (-1 : ℝ) i₀, D r = W r := fun r hr => by
    rw [hDC r ⟨hr.1, by linarith [hr.2, he₂.1]⟩, hχl r ⟨hr.1, by linarith [hr.2]⟩,
      hC₀ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, add_sub_cancel_left,
      hq₀W _ ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    simp
  have hDW' : ∀ r ∈ Icc (1 - ℓ) 1, D (2 + r) = W' r := fun r hr => by
    rw [hDC _ ⟨by linarith [hr.1, he₀.1], by linarith [hr.2]⟩,
      hχr _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hC₂ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      show c₂ - (c₂ - (3 - (2 + r))) = 1 - r by ring,
      hq₂W _ ⟨by linarith [hr.2], by linarith [hr.1]⟩]
    simp
  -- the moving middle
  set m : ℝ → ℝ := fun s => 3 * min (2 * s) 1
  have hmI : ∀ s ∈ Icc (0 : ℝ) 1, m s ∈ Icc (0 : ℝ) 3 := fun s hs => by
    constructor <;> simp only [m]
    · have := le_min (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) zero_le_one
      linarith
    · linarith [min_le_right (2 * s) 1]
  have hAu : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * w₀ + u * w₂ ∈ Icc v₀ w₂ := fun u hu =>
    Icc_subset_Icc hw₀.1 le_rfl (segment_mem_Icc hw₀.2.le hu)
  set g : ℝ × ℝ → M := fun p =>
    pullTrack G τ F (m p.1) ((1 - p.2) * e₀ + p.2 * e₂) (A ((1 - p.2) * w₀ + p.2 * w₂))
  have hgc : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_pullTrack hG hτ (heI.trans Ioo_subset_Icc_self) hτI hF hF1
      (isClosed_Icc.prod isClosed_Icc) (by fun_prop) (by fun_prop)
      (hAc.comp (by fun_prop) fun p hp => hAu p.2 hp.2)
      fun p hp => ⟨hmI _ hp.1, segment_mem_Icc he.le hp.2, (hAN _ (hAu _ hp.2)).1⟩
  have hχi : χ i₀ = c₀ + ℓ ∧ χ i₂ = c₂ - ℓ := by
    refine ⟨?_, ?_⟩
    · rw [hχl i₀ ⟨by linarith, by linarith⟩]
      simp [i₀]
    · rw [hχr i₂ ⟨by linarith, by linarith⟩]
      simp [i₂]
  obtain ⟨H, hH, hHS, hH0, hH1, hHend⟩ :=
    (homotopicWithin_radial hq₀ hq₂ (S := S) (hES hq₀ hK₀) (hES hq₂ hK₂)
      (P := fun r => G (0, r)) (g := g) (χ := χ) hℓ hℓκ he hw₀.2.le hℓe₀ hℓe₂
      (hd₀.2.trans_lt hη₀R₀) (hd₂.2.trans_lt hη₀R₂) (by linarith) (by linarith)
      (hG.comp (by fun_prop) fun r hr => ⟨h0I, by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => ⟨hGt _ ⟨h0I, by linarith [hr.1], by linarith [hr.2]⟩,
        hGoff 0 h0I r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩)
      (fun r hr => by
        rw [hq₀W _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          ← hGl _ ⟨by linarith [hr.1], by linarith [hr.2, he₀.2]⟩]
        simp)
      (fun r hr => by
        rw [hq₂W _ ⟨by linarith [hr.2], by linarith [hr.1]⟩,
          ← hGr _ ⟨by linarith [hr.1, he₂.2], by linarith [hr.2]⟩]
        congr 2
        ring)
      (hC.smooth.continuousOn.mono fun u hu =>
        hcJ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => ⟨hC.level _ (hcJ ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        fun hm => (hCoff u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hm).elim⟩)
      hL₀ (fun s hs => (hL₀P s hs).1) hL₀0 hΛ₀w.symm hL₂ (fun s hs => (hL₂P s hs).1) hL₂0
      hΛ₂w.symm hΛ₀ hΛ₀v hC₀ hΛ₀im hΛ₂ hΛ₂v hC₂ hΛ₂im hgc
      (fun p hp => pullTrack_spec (P := fun z => z ∈ S) hGS hτI
        (fun s hs => hFS s hs _ (hAN _ (hAu _ hp.2)).1) (hmI _ hp.1) (segment_mem_Icc he.le hp.2))
      (fun u _ => by norm_num [g, m, pullTrack_zero])
      (fun u hu => by
        simp only [g]
        rw [show m 1 = 3 by norm_num [m], pullTrack_three,
          hF0 _ (hAN _ (hAu u hu)).1 (hAN _ (hAu u hu)).2.1,
          hCA (segment_mem_Icc hw₀.2.le hu)])
      (fun s hs => by rw [← (hL₀P _ (hmI s hs)).2]; simp [g, m])
      (fun s hs => by rw [← (hL₂P _ (hmI s hs)).2]; simp [g, m])
      hχc.continuousOn
      (fun r hr => ⟨hχi.1 ▸ hχm.monotone hr.1, hχi.2 ▸ hχm.monotone hr.2⟩) hχi.1 hχi.2)
      |>.congr_right (k := D) fun r hr => (hDC r ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm
  have hGD : ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ i₀ ∨ i₂ ≤ r → G (0, r) = D r := by
    rintro r hr (h1 | h1)
    · rw [hDW r ⟨hr.1, h1⟩, hGl r ⟨hr.1, by linarith [he₀.2]⟩]
    · have := hDW' (r - 2) ⟨by linarith, by linarith [hr.2]⟩
      rw [add_sub_cancel] at this
      rw [this, ← hGr (r - 2) ⟨by linarith [he₂.2], by linarith [hr.2]⟩, add_sub_cancel]
  set H' : ℝ × ℝ → M := fun z => if z.2 ∈ Icc i₀ i₂ then H z else D z.2
  have hend' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ i₀ ∨ i₂ ≤ r →
      H' (s, r) = D r := by
    intro s hs r hr hor
    by_cases hm : r ∈ Icc i₀ i₂
    · have h2 : r = i₀ ∨ r = i₂ := hor.imp (fun h1 => le_antisymm h1 hm.1) fun h1 =>
        le_antisymm hm.2 h1
      simp only [H', if_pos hm]
      rw [← hGD r hr hor]
      rcases h2 with rfl | rfl
      exacts [(hHend s hs).1, (hHend s hs).2]
    · simp only [H', if_neg hm]
  have h0eq : ∀ r ∈ Icc (-1 : ℝ) 3, H' (0, r) = G (0, r) := fun r hr => by
    by_cases hm : r ∈ Icc i₀ i₂
    · simp only [H', if_pos hm, hH0 r hm]
    · simp only [H', if_neg hm]
      refine (hGD r hr ?_).symm
      rw [mem_Icc, not_and_or, not_le, not_le] at hm
      exact hm.imp le_of_lt le_of_lt
  refine ⟨D, ℓ, H', hℓ, hDs, hDt, hDv, hDinj, hDoff, hDW, hDW', ?_, fun p hp => ?_,
    fun r hr => (h0eq r ⟨hr.1, by linarith [hr.2]⟩).trans (hGl r hr),
    fun r hr => (h0eq _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans (hGr r hr),
    fun r hr => ?_, fun s hs r hr hor => hend' s hs r hr hor, fun s hs r hr hm => ?_⟩
  · set B₀ := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) i₀
    set B₁ := Icc (0 : ℝ) 1 ×ˢ Icc i₀ i₂
    set B₂ := Icc (0 : ℝ) 1 ×ˢ Icc i₂ 3
    have hD2 : ContinuousOn (fun z : ℝ × ℝ => D z.2) univ :=
      (hDs.continuous.comp continuous_snd).continuousOn
    have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3 ⊆ B₀ ∪ B₁ ∪ B₂ := by
      rintro ⟨s, r⟩ ⟨hs, hr⟩
      rcases le_total r i₀ with h1 | h1
      · exact Or.inl (Or.inl ⟨hs, hr.1, h1⟩)
      rcases le_total r i₂ with h2 | h2
      · exact Or.inl (Or.inr ⟨hs, h1, h2⟩)
      · exact Or.inr ⟨hs, h2, hr.2⟩
    have hc0 : IsClosed B₀ := isClosed_Icc.prod isClosed_Icc
    have hc1 : IsClosed B₁ := isClosed_Icc.prod isClosed_Icc
    refine ContinuousOn.mono ((ContinuousOn.union_of_isClosed ?_ ?_ hc0 hc1).union_of_isClosed
      ?_ (hc0.union hc1) (isClosed_Icc.prod isClosed_Icc)) hcov
    · exact (hD2.mono (subset_univ _)).congr fun z hz =>
        hend' z.1 hz.1 z.2 ⟨hz.2.1, by linarith [hz.2.2]⟩ (Or.inl hz.2.2)
    · exact hH.congr fun z hz => by simp only [H', if_pos hz.2]
    · exact (hD2.mono (subset_univ _)).congr fun z hz =>
        hend' z.1 hz.1 z.2 ⟨by linarith [hz.2.1], hz.2.2⟩ (Or.inr hz.2.1)
  · by_cases hm : p.2 ∈ Icc i₀ i₂
    · simp only [H', if_pos hm]
      exact (hHS (x := p) ⟨hp.1, hm⟩).1
    · simp only [H', if_neg hm]
      exact hDt _
  · by_cases hm : r ∈ Icc i₀ i₂
    · simp only [H', if_pos hm, hH1 r hm]
    · simp only [H', if_neg hm]
  · by_cases hm' : r ∈ Icc i₀ i₂
    · simp only [H', if_pos hm'] at hm ⊢
      exact (hHS (x := (s, r)) ⟨hs, hm'⟩).2 hm
    · simp only [H', if_neg hm'] at hm ⊢
      exact (hDoff r hr hm).elim

end Manifold3.SeifertIsotopy
