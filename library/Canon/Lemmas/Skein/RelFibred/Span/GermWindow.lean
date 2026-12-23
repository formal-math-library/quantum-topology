/-
Window surgery for germs of relative framed links.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Skein.RelFibred.Basic
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.Skein.Wall.GermWindow

/-!
# Window surgery for germs of relative framed links

A germ of a relative framed link (`Skein.IsRelLinkParamOn` of width `0`: the conditions of a
parametrisation along the centre lines and on the two end collars of every rectangle) may be
replaced, along a window of parameters of one component which is shorter than a period and lies
between the two collars, by any germ of a band with the same centre line which is given in an
injective local diffeomorphism of `ℝ³` into the manifold.  The germ and the new germ are the two
ends of a jointly smooth family of germs with the same centre lines and the same collars, so
`Skein.Directed.RelSkeinModule.mk_eq_mk_of_germ_family` applies to them.  This is
`Skein.exists_isBandGerm_window_family` for relative framed links.

## Main results

* `Skein.exists_window_rect`: the family of maps of one rectangle.
* `Skein.IsRelLinkParamOn.of_eqOn`: maps with the centre lines and the collars of a germ,
  immersed there, form a germ.
* `Skein.IsRelLinkParamOn.exists_window_family`: the window surgery, for a component given as a
  closed band or a rectangle.
* `Skein.RelFibred.exists_germ_window_family`: the same for the system `Skein.RelFibred.relGerm`
  of the closed bands and the rectangles.

## Proof

For a closed band the family is that of `Skein.exists_window_family`.  A rectangle is defined on
`[0, 1] × [-1, 1]` only; composed with a periodic function of the first parameter and a clamp of
the second, both the identity near the window, it is a smooth map of the plane of period `1`
which agrees with the rectangle on an open set `V` around the window of the centre line.  The
window family `Φ` of this map is slowed down by a bump `κ` of the second parameter, equal to `1`
near `0` and supported where the clamp is the identity: the member `u` of the family of the
rectangle is `Φ (u * κ t) (s, t)` on `V` and the rectangle elsewhere, so that nothing moves off
`V`.  A germ only sees the centre lines, the differentials along them and the collars, none of
which the family changes (`Skein.IsRelLinkParamOn.of_eqOn`).
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

omit [T2Space W] [IsManifold I ∞ W] in
/-- **The family of one rectangle for a window surgery.**  Let `A` be a smooth map of the
rectangle `[0, 1] × [-1, 1]`, immersed along the centre line, `χ` an injective local
diffeomorphism of `ℝ³` into the manifold and `Sg` a smooth map of the plane into `ℝ³` such that
`χ ∘ Sg` is a germ of a band on the centre line of `A` along the window `s₁ ≤ s ≤ s₂` of interior
parameters.  Then there is a family `G u` of maps of the rectangle, jointly smooth, which starts
at `A`, keeps the centre line and the injectivity of the differentials along it, never changes
`A` outside the window, takes new values only in the range of `χ`, and ends at a map equal to
`χ ∘ Sg` on the inner window `s₁' ≤ s ≤ s₂'`, for the widths `|t| ≤ δ'`. -/
theorem exists_window_rect {A : ℝ × ℝ → W}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ A (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I A (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (s, 0)))
    {χ : EuclideanSpace ℝ (Fin 3) → W}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ χ) (hinj : Injective χ)
    {s₁ s₁' s₂' s₂ : ℝ} (h1 : s₁ < s₁') (h12 : s₁' ≤ s₂') (h2 : s₂' < s₂)
    (hs₁ : 0 < s₁) (hs₂ : s₂ < 1)
    {Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ Sg)
    (hcore : ∀ s ∈ Icc s₁ s₂, χ (Sg (s, 0)) = A (s, 0))
    (hSinj : ∀ s ∈ Icc s₁ s₂, Injective (fderiv ℝ Sg (s, 0))) :
    ∃ (G : ℝ → ℝ × ℝ → W) (δ' : ℝ), 0 < δ' ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      G 0 = A ∧ (∀ u s, G u (s, 0) = A (s, 0)) ∧
      (∀ u, ∀ s ∈ Icc (0 : ℝ) 1, Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (G u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (s, 0))) ∧
      (∀ u p, G u p = A p ∨ G u p ∈ range χ) ∧
      (∀ s ∈ Icc s₁' s₂', ∀ t, |t| ≤ δ' → G 1 (s, t) = χ (Sg (s, t))) ∧
      ∀ u s, s ∉ Ioo s₁ s₂ → ∀ t, G u (s, t) = A (s, t) := by
  classical
  obtain ⟨l, q₁, q₂, hl, hlper, hl01, hq₁, hq₁s, hq₂s, hq₂, hlid⟩ :=
    KRel.exists_periodic_eq_id hs₁ hs₂
  obtain ⟨μ, hμ, -, hμid, hμlt⟩ := SmoothReparam.exists_clamp (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  have hμ1 : ∀ t, μ t ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨(abs_lt.1 (hμlt t)).1.le, (abs_lt.1 (hμlt t)).2.le⟩
  obtain ⟨κ, hκ, hκ1, hκ0⟩ := exists_contDiff_bump_Icc (p₁ := (-1 / 4 : ℝ)) (q₁ := -1 / 8)
    (q₂ := 1 / 8) (p₂ := 1 / 4) (by norm_num) (by norm_num)
  have hwinV : Icc s₁ s₂ ⊆ Ioo q₁ q₂ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the open set on which the rectangle is replaced
  set V : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo q₁ q₂ ∧ |p.2| < 1 / 2} with hV
  have hVopen : IsOpen V :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hrect : ∀ p ∈ V, (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 p := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [abs_lt] at ht
    exact prod_mem_nhds (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  -- the rectangle made periodic and extended to the plane
  have hlm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (l p.1, μ p.2) :=
    ((hl.comp contDiff_fst).prodMk (hμ.comp contDiff_snd)).contMDiff
  have hb₀sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => A (l p.1, μ p.2) :=
    hA.comp_contMDiff hlm fun p => ⟨hl01 p.1, hμ1 p.2⟩
  have hb₀V : ∀ p ∈ V, A (l p.1, μ p.2) = A p := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [hlid s hs, hμid t ht.le]
  have hb₀inj : ∀ s ∈ Ioo q₁ q₂, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I
      (fun p : ℝ × ℝ => A (l p.1, μ p.2)) (s, 0)) := by
    intro s hs
    have hsV : ((s, 0) : ℝ × ℝ) ∈ V := ⟨hs, by norm_num⟩
    have hev : (fun p : ℝ × ℝ => A (l p.1, μ p.2)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] A := by
      filter_upwards [hVopen.mem_nhds hsV] with p hp
      exact hb₀V p hp
    rw [hev.mfderiv_eq, ← mfderivWithin_of_mem_nhds (hrect _ hsV)]
    exact hAinj s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨Φ, δ, hδ, hΦsm, hΦper, hΦ0, hΦcore, hΦinj, hΦrange, hΦ1, hΦoff⟩ :=
    exists_window_family hb₀sm (fun s t => by simp only [hlper]) hχ hinj h1 h12 h2
      (by linarith) (fun τ hτ => hb₀inj τ (hwinV hτ)) hS
      (fun τ hτ => (hcore τ hτ).trans (hb₀V (τ, 0) ⟨hwinV hτ, by norm_num⟩).symm) hSinj
  -- over `V` the family changes nothing outside the window
  have hΦV : ∀ u (p : ℝ × ℝ), p ∈ V → p.1 ∉ Ioo s₁ s₂ → Φ u p = A p := by
    intro u p hp hpw
    obtain ⟨s, t⟩ := p
    rw [hΦoff u s (fun z hz => ?_) t]
    · exact hb₀V (s, t) hp
    · have h3 : ((-1 : ℤ) : ℝ) < z := by
        push_cast
        linarith [hz.1, hp.1.2]
      have h4 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        linarith [hz.2, hp.1.1]
      have h5 : -1 < z := by exact_mod_cast h3
      have h6 : z < 1 := by exact_mod_cast h4
      obtain rfl : z = 0 := by omega
      rw [Int.cast_zero, add_zero] at hz
      exact hpw hz
  -- the family, slowed down away from the centre line
  set G : ℝ → ℝ × ℝ → W := fun u p => if p ∈ V then Φ (u * κ p.2) p else A p with hG
  have hGV : ∀ u (p : ℝ × ℝ), p ∈ V → G u p = Φ (u * κ p.2) p := fun u p hp => if_pos hp
  have hGout : ∀ u (p : ℝ × ℝ), p.1 ∉ Ioo s₁ s₂ → G u p = A p := by
    intro u p hp
    by_cases hpV : p ∈ V
    · rw [hGV u p hpV, hΦV _ p hpV hp]
    · exact if_neg hpV
  -- away from the centre line nothing moves
  have hGfar : ∀ u (p : ℝ × ℝ), 1 / 4 ≤ |p.2| → G u p = A p := by
    intro u p hp
    by_cases hpV : p ∈ V
    · have hκp : κ p.2 = 0 := by
        refine hκ0 p.2 fun h => ?_
        have h3 : |p.2| < 1 / 4 := abs_lt.2 ⟨by linarith [h.1], h.2⟩
        linarith
      rw [hGV u p hpV, hκp, mul_zero, hΦ0]
      exact hb₀V p hpV
    · exact if_neg hpV
  -- near the centre line the family is the window family
  have hGnear : ∀ u (p : ℝ × ℝ), p.1 ∈ Ioo q₁ q₂ → |p.2| ≤ 1 / 8 → G u p = Φ u p := by
    intro u p hp ht
    have hκp : κ p.2 = 1 := hκ1 p.2 (by
      rw [abs_le] at ht
      exact ⟨by linarith [ht.1], ht.2⟩)
    rw [hGV u p ⟨hp, by linarith⟩, hκp, mul_one]
  have hfstV : ∀ s ∈ Ioo q₁ q₂, ∀ᶠ p : ℝ × ℝ in 𝓝 ((s, 0) : ℝ × ℝ),
      p.1 ∈ Ioo q₁ q₂ ∧ |p.2| ≤ 1 / 8 := by
    intro s hs
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((s, 0) : ℝ × ℝ), p.1 ∈ Ioo q₁ q₂ :=
      continuousAt_fst.eventually (Ioo_mem_nhds hs.1 hs.2)
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((s, 0) : ℝ × ℝ), |p.2| < 1 / 8 := by
      have hc : ContinuousAt (fun p : ℝ × ℝ => |p.2|) ((s, 0) : ℝ × ℝ) := by fun_prop
      exact hc.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [h3, h4] with p hp hp'
    exact ⟨hp, hp'.le⟩
  refine ⟨G, min δ (1 / 8), lt_min hδ (by norm_num), ?_, ?_, fun u s => ?_, fun u s hs => ?_,
    fun u p => ?_, fun s hs t ht => ?_, fun u s hcond t => hGout u (s, t) hcond⟩
  · -- joint smoothness
    intro q hq
    by_cases hqV : q.2 ∈ V
    · have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2) q := by fun_prop
      have hev : (fun q : ℝ × ℝ × ℝ => G q.1 q.2) =ᶠ[𝓝 q]
          fun q : ℝ × ℝ × ℝ => Φ (q.1 * κ q.2.2) q.2 := by
        filter_upwards [hc.eventually (hVopen.mem_nhds hqV)] with q' hq'
        exact hGV q'.1 q'.2 hq'
      have hre : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1 * κ q.2.2, q.2) : ℝ × ℝ × ℝ) :=
        (contDiff_fst.mul (hκ.comp contDiff_snd.snd)).prodMk contDiff_snd
      have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => Φ (q.1 * κ q.2.2) q.2 :=
        hΦsm.comp hre.contMDiff
      exact ((hsm q).congr_of_eventuallyEq hev).contMDiffWithinAt
    · -- near a point off `V` the family is the rectangle
      have hev : ∀ᶠ q' : ℝ × ℝ × ℝ in 𝓝 q, G q'.1 q'.2 = A q'.2 := by
        by_cases hqs : q.2.1 ∈ Icc s₁ s₂
        · have hqt : 1 / 2 ≤ |q.2.2| := by
            by_contra hlt
            exact hqV ⟨hwinV hqs, not_le.1 hlt⟩
          have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => |q.2.2|) q := by fun_prop
          have h3 : ∀ᶠ q' : ℝ × ℝ × ℝ in 𝓝 q, (1 / 4 : ℝ) < |q'.2.2| :=
            continuousAt_const.eventually_lt hc (by linarith)
          filter_upwards [h3] with q' hq'
          exact hGfar q'.1 q'.2 hq'.le
        · have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q := by fun_prop
          filter_upwards [hc.eventually (isClosed_Icc.isOpen_compl.mem_nhds hqs)] with q' hq'
          exact hGout q'.1 q'.2 fun h => hq' (Ioo_subset_Icc_self h)
      have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
          (fun q : ℝ × ℝ × ℝ => A q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) q :=
        (hA.comp contDiff_snd.contMDiff.contMDiffOn fun q' hq' => hq'.2) q hq
      exact hsm.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  · -- the beginning
    funext p
    by_cases hpV : p ∈ V
    · rw [hGV 0 p hpV, zero_mul, hΦ0]
      exact hb₀V p hpV
    · exact if_neg hpV
  · -- the core
    by_cases hs : s ∈ Ioo q₁ q₂
    · rw [hGnear u (s, 0) hs (by norm_num), hΦcore]
      exact hb₀V (s, 0) ⟨hs, by norm_num⟩
    · exact hGout u (s, 0) fun h => hs (hwinV (Ioo_subset_Icc_self h))
  · -- the differentials along the core
    by_cases hsV : s ∈ Ioo q₁ q₂
    · have hev : G u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Φ u := by
        filter_upwards [hfstV s hsV] with p hp
        exact hGnear u p hp.1 hp.2
      rw [mfderivWithin_of_mem_nhds (hrect _ ⟨hsV, by norm_num⟩), hev.mfderiv_eq]
      exact hΦinj u s (hb₀inj s hsV)
    · have hsw : s ∉ Icc s₁ s₂ := fun h => hsV (hwinV h)
      have hev : G u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] A := by
        filter_upwards [continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hsw)]
          with p hp
        exact hGout u p fun h => hp (Ioo_subset_Icc_self h)
      rw [(hev.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hev.self_of_nhds]
      exact hAinj s hs
  · -- new values lie in the range of `χ`
    by_cases hpV : p ∈ V
    · rw [hGV u p hpV]
      rcases hΦrange (u * κ p.2) p with h | h
      · exact Or.inl (h.trans (hb₀V p hpV))
      · exact Or.inr h
    · exact Or.inl (if_neg hpV)
  · rw [hGnear 1 (s, t) (hwinV ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (ht.trans (min_le_right _ _))]
    exact hΦ1 s hs t (ht.trans (min_le_left _ _))

omit [T2Space W] [IsManifold I ∞ W] in
/-- **Germs with the same centre lines and collars.**  Let `(b, a)` be a germ of a relative
framed link with collars of size `δ ≥ 0`.  Maps `b' i` of the plane, smooth, of period `1`,
immersed along the centre lines and equal to the `b i` there, and maps `a' j`, smooth on the
rectangle, equal to the `a j` on the centre lines and on the collars and immersed there, form a
germ of a relative framed link with the same collars. -/
theorem IsRelLinkParamOn.of_eqOn (h : IsRelLinkParamOn I N ξ δ 0 b a) (hδ : 0 ≤ δ)
    {b' : Fin n → ℝ × ℝ → W} {a' : Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i))
    (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (hbinj : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0)))
    (hbc : ∀ i s, b' i (s, 0) = b i (s, 0))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a' j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hainj : ∀ j, ∀ p ∈ rectNear δ 0, Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a' j) (Icc 0 1 ×ˢ Icc (-1) 1) p))
    (hac : ∀ j, ∀ p ∈ rectNear δ 0, a' j p = a j p) :
    IsRelLinkParamOn I N ξ δ 0 b' a' := by
  have ht0 : ∀ t : ℝ, |t| ≤ 0 → t = 0 := fun t ht => abs_eq_zero.1 (le_antisymm ht (abs_nonneg t))
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ rectNear δ 0 ∧ ((1 : ℝ), t) ∈ rectNear δ 0 :=
    fun t ht => ⟨⟨⟨⟨le_rfl, zero_le_one⟩, ht⟩, Or.inr (Or.inl hδ)⟩,
      ⟨⟨⟨zero_le_one, le_rfl⟩, ht⟩, Or.inr (Or.inr (by simpa using hδ))⟩⟩
  refine ⟨hb, hper, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_,
    ha, hainj, fun j j' p hp p' hp' heq => ?_, fun i j s t ht p hp => ?_, fun j p hp => ?_,
    fun j => ?_, fun i => ?_⟩
  · rw [ht0 t ht]
    exact hbinj i s
  · rw [ht0 t ht, ht0 t' ht', hbc, hbc] at heq
    rw [ht0 t ht, ht0 t' ht']
    exact h.band_injective i j s 0 s' 0 (by simp) (by simp) heq
  · rw [ht0 t ht, hbc]
    exact h.band_mem i s 0 (by simp)
  · rw [hac j p hp, hac j' p' hp'] at heq
    exact h.arc_injective j j' p hp p' hp' heq
  · rw [ht0 t ht, hbc, hac j p hp]
    exact h.band_ne_arc i j s 0 (by simp) p hp
  · rw [hac j p hp]
    exact h.arc_mem j p hp
  · obtain ⟨i, i', hii⟩ := h.ends j
    refine ⟨i, i', fun t ht => ?_⟩
    rw [hac j _ (hend t ht).1, hac j _ (hend t ht).2]
    exact hii t ht
  · obtain ⟨j, hj⟩ := h.surjective i
    refine ⟨j, ?_⟩
    rw [hac j _ (hend 0 (by constructor <;> norm_num)).1,
      hac j _ (hend 0 (by constructor <;> norm_num)).2]
    exact hj

omit [T2Space W] [IsManifold I ∞ W] in
/-- **Window surgery for germs of relative framed links.**  Let `(b, a)` be a germ of a relative
framed link with collars of size `δ ≥ 0`, `χ` an injective local diffeomorphism of `ℝ³` into the
manifold and `Sg` a smooth map of the plane into `ℝ³` such that `χ ∘ Sg` is a germ of a band on
the centre line of the component `k` along the window `s₁ ≤ s ≤ s₂`, shorter than a period and,
for a rectangle, lying between the two collars.  Then there is a jointly smooth family
`(B u, A u)` of germs of relative framed links with the same collars which starts at `(b, a)`,
keeps the centre lines, never changes the germ outside the window, takes new values only in the
range of `χ`, and ends at a germ equal to `χ ∘ Sg` on the inner window `s₁' ≤ s ≤ s₂'`, for the
widths `|t| ≤ δ'`. -/
theorem IsRelLinkParamOn.exists_window_family (h : IsRelLinkParamOn I N ξ δ 0 b a) (hδ : 0 ≤ δ)
    (k : Fin n ⊕ Fin m) {χ : EuclideanSpace ℝ (Fin 3) → W}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ χ) (hinj : Injective χ)
    {s₁ s₁' s₂' s₂ : ℝ} (h1 : s₁ < s₁') (h12 : s₁' ≤ s₂') (h2 : s₂' < s₂) (hlt : s₂ - s₁ < 1)
    (hdom : k.isRight → δ < s₁ ∧ s₂ < 1 - δ)
    {Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ Sg)
    (hcore : ∀ s ∈ Icc s₁ s₂, χ (Sg (s, 0)) = Sum.elim b a k (s, 0))
    (hSinj : ∀ s ∈ Icc s₁ s₂, Injective (fderiv ℝ Sg (s, 0))) :
    ∃ (B : ℝ → Fin n → ℝ × ℝ → W) (A : ℝ → Fin m → ℝ × ℝ → W) (δ' : ℝ), 0 < δ' ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ u, IsRelLinkParamOn I N ξ δ 0 (B u) (A u)) ∧ B 0 = b ∧ A 0 = a ∧
      (∀ u k' s, Sum.elim (B u) (A u) k' (s, 0) = Sum.elim b a k' (s, 0)) ∧
      (∀ u k' p, Sum.elim (B u) (A u) k' p = Sum.elim b a k' p ∨
        Sum.elim (B u) (A u) k' p ∈ range χ) ∧
      (∀ s ∈ Icc s₁' s₂', ∀ t, |t| ≤ δ' → Sum.elim (B 1) (A 1) k (s, t) = χ (Sg (s, t))) ∧
      (∀ u k', k' ≠ k → Sum.elim (B u) (A u) k' = Sum.elim b a k') ∧
      (∀ u i s, (∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) → ∀ t, B u i (s, t) = b i (s, t)) ∧
      ∀ u j s, s ∉ Ioo s₁ s₂ → ∀ t, A u j (s, t) = a j (s, t) := by
  classical
  have ht0 : ∀ t : ℝ, |t| ≤ 0 → t = 0 := fun t ht => abs_eq_zero.1 (le_antisymm ht (abs_nonneg t))
  rcases k with i₀ | j₀
  · -- a closed band
    obtain ⟨Φ, δ', hδ', hΦsm, hΦper, hΦ0, hΦcore, hΦinj, hΦrange, hΦ1, hΦoff⟩ :=
      Skein.exists_window_family (h.contMDiff i₀) (h.periodic i₀) hχ hinj h1 h12 h2 hlt
        (fun τ _ => h.injective_mfderiv i₀ τ 0 (by simp)) hS hcore hSinj
    have hupd : ∀ u i, i ≠ i₀ → update b i₀ (Φ u) i = b i := fun u i hi => update_of_ne hi _ _
    have hupd₀ : ∀ u, update b i₀ (Φ u) i₀ = Φ u := fun u => update_self _ _ _
    refine ⟨fun u => update b i₀ (Φ u), fun _ => a, δ', hδ', fun i => ?_,
      fun j => (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
      fun u => ?_, ?_, rfl, fun u k' s => ?_, fun u k' p => ?_, fun s hs t ht => ?_,
      fun u k' hk => ?_, fun u i s hs t => ?_, fun u j s _ t => rfl⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [hupd₀]
        exact hΦsm
      · simp only [hupd _ i hi]
        exact (h.contMDiff i).comp contDiff_snd.contMDiff
    · refine h.of_eqOn hδ (fun i => ?_) (fun i s t => ?_) (fun i s => ?_) (fun i s => ?_)
        h.contMDiffOn h.injective_mfderivWithin fun j p _ => rfl
      · dsimp only
        by_cases hi : i = i₀
        · subst hi
          rw [hupd₀]
          have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((u, p) : ℝ × ℝ × ℝ) :=
            contDiff_const.prodMk contDiff_id
          exact hΦsm.comp h3.contMDiff
        · rw [hupd u i hi]
          exact h.contMDiff i
      · dsimp only
        by_cases hi : i = i₀
        · subst hi
          rw [hupd₀]
          exact hΦper u s t
        · rw [hupd u i hi]
          exact h.periodic i s t
      · dsimp only
        by_cases hi : i = i₀
        · subst hi
          rw [hupd₀]
          exact hΦinj u s (h.injective_mfderiv i s 0 (by simp))
        · rw [hupd u i hi]
          exact h.injective_mfderiv i s 0 (by simp)
      · dsimp only
        by_cases hi : i = i₀
        · subst hi
          rw [hupd₀]
          exact hΦcore u s
        · rw [hupd u i hi]
    · dsimp only
      rw [hΦ0]
      exact update_eq_self i₀ b
    · rcases k' with i | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [Sum.elim_inl, hupd₀]
          exact hΦcore u s
        · simp only [Sum.elim_inl, hupd u i hi]
      · rfl
    · rcases k' with i | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [Sum.elim_inl, hupd₀]
          exact hΦrange u p
        · simp only [Sum.elim_inl, hupd u i hi, true_or]
      · exact Or.inl rfl
    · simp only [Sum.elim_inl, hupd₀]
      exact hΦ1 s hs t ht
    · rcases k' with i | j
      · have hi : i ≠ i₀ := fun hi => hk (by rw [hi])
        simp only [Sum.elim_inl, hupd u i hi]
      · rfl
    · by_cases hi : i = i₀
      · subst hi
        simp only [hupd₀]
        exact hΦoff u s hs t
      · simp only [hupd u i hi]
  · -- a rectangle
    obtain ⟨hδs₁, hδs₂⟩ := hdom rfl
    have hs₁ : 0 < s₁ := lt_of_le_of_lt hδ hδs₁
    have hs₂ : s₂ < 1 := by linarith
    obtain ⟨G, δ', hδ', hGsm, hG0, hGcore, hGinj, hGrange, hG1, hGoff⟩ :=
      exists_window_rect (h.contMDiffOn j₀)
        (fun s hs => h.injective_mfderivWithin j₀ (s, 0) ⟨⟨hs, by constructor <;> norm_num⟩,
          Or.inl (by simp)⟩) hχ hinj h1 h12 h2 hs₁ hs₂ hS hcore hSinj
    have hupd : ∀ u j, j ≠ j₀ → update a j₀ (G u) j = a j := fun u j hj => update_of_ne hj _ _
    have hupd₀ : ∀ u, update a j₀ (G u) j₀ = G u := fun u => update_self _ _ _
    -- the parameters of the collars lie off the window
    have hcollar : ∀ p ∈ rectNear δ 0, p.2 = 0 ∨ p.1 ∉ Icc s₁ s₂ := by
      rintro p ⟨-, hp | hp | hp⟩
      · exact Or.inl (ht0 _ hp)
      · exact Or.inr fun h' => by linarith [h'.1]
      · exact Or.inr fun h' => by linarith [h'.2]
    refine ⟨fun _ => b, fun u => update a j₀ (G u), δ', hδ',
      fun i => (h.contMDiff i).comp contDiff_snd.contMDiff, fun j => ?_, fun u => ?_, rfl, ?_,
      fun u k' s => ?_, fun u k' p => ?_, fun s hs t ht => ?_, fun u k' hk => ?_,
      fun u i s _ t => rfl, fun u j s hs t => ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [hupd₀]
        exact hGsm
      · simp only [hupd _ j hj]
        exact (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
    · refine h.of_eqOn hδ h.contMDiff h.periodic
        (fun i s => h.injective_mfderiv i s 0 (by simp)) (fun i s => rfl) (fun j => ?_)
        (fun j p hp => ?_) fun j p hp => ?_
      · dsimp only
        by_cases hj : j = j₀
        · subst hj
          rw [hupd₀]
          have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((u, p) : ℝ × ℝ × ℝ) :=
            contDiff_const.prodMk contDiff_id
          exact hGsm.comp h3.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
        · rw [hupd u j hj]
          exact h.contMDiffOn j
      · dsimp only
        by_cases hj : j = j₀
        · subst hj
          rw [hupd₀]
          rcases hcollar p hp with hp0 | hpw
          · obtain ⟨s, t⟩ := p
            obtain rfl : t = 0 := hp0
            exact hGinj u s hp.1.1
          · have hev : G u =ᶠ[𝓝 p] a j := by
              filter_upwards [continuousAt_fst.eventually
                (isClosed_Icc.isOpen_compl.mem_nhds hpw)] with p' hp'
              exact hGoff u p'.1 (fun h' => hp' (Ioo_subset_Icc_self h')) p'.2
            rw [(hev.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hev.self_of_nhds]
            exact h.injective_mfderivWithin j p hp
        · rw [hupd u j hj]
          exact h.injective_mfderivWithin j p hp
      · dsimp only
        by_cases hj : j = j₀
        · subst hj
          rw [hupd₀]
          rcases hcollar p hp with hp0 | hpw
          · obtain ⟨s, t⟩ := p
            obtain rfl : t = 0 := hp0
            exact hGcore u s
          · exact hGoff u p.1 (fun h' => hpw (Ioo_subset_Icc_self h')) p.2
        · rw [hupd u j hj]
    · dsimp only
      rw [hG0]
      exact update_eq_self j₀ a
    · rcases k' with i | j
      · rfl
      · by_cases hj : j = j₀
        · subst hj
          simp only [Sum.elim_inr, hupd₀]
          exact hGcore u s
        · simp only [Sum.elim_inr, hupd u j hj]
    · rcases k' with i | j
      · exact Or.inl rfl
      · by_cases hj : j = j₀
        · subst hj
          simp only [Sum.elim_inr, hupd₀]
          exact hGrange u p
        · simp only [Sum.elim_inr, hupd u j hj, true_or]
    · simp only [Sum.elim_inr, hupd₀]
      exact hG1 s hs t ht
    · rcases k' with i | j
      · rfl
      · have hj : j ≠ j₀ := fun hj => hk (by rw [hj])
        simp only [Sum.elim_inr, hupd u j hj]
    · by_cases hj : j = j₀
      · subst hj
        simp only [hupd₀]
        exact hGoff u s hs t
      · simp only [hupd u j hj]

end Skein

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Window surgery of a germ of a relative framed link.**  Along a window `[α, β]` of
interior parameters of the curve `x₀`, shorter than a period and off the end collars, the germ is
joined by a jointly smooth family of germs, with the same centre lines, to a germ which on the
inner window `[α', β']` is the prescribed germ `ψ ∘ S` for the widths `|t| ≤ ε`; off the window
nothing changes. -/
theorem exists_germ_window_family {N : Set W} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : IsRelLinkParamOn I N ξ δ₀ 0 b a) (x₀ : Fin (n + m))
    {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {α α' β' β : ℝ} (hα : α < α') (hαβ : α' ≤ β') (hβ : β' < β) (hlt : β - α < 1)
    (hwin : relPer n m x₀ = false → δ₀ < α ∧ β < 1 - δ₀)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc α β, ψ (S (τ, 0)) = relGerm b a x₀ (τ, 0))
    (hSinj : ∀ τ ∈ Icc α β, Function.Injective (fderiv ℝ S (τ, 0))) :
    ∃ (B : ℝ → Fin n → ℝ × ℝ → W) (A : ℝ → Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ u, IsRelLinkParamOn I N ξ δ₀ 0 (B u) (A u)) ∧ B 0 = b ∧ A 0 = a ∧
      (∀ u x σ, relGerm (B u) (A u) x (σ, 0) = relGerm b a x (σ, 0)) ∧
      (∀ τ ∈ Icc α' β', ∀ t, |t| ≤ ε → relGerm (B 1) (A 1) x₀ (τ, t) = ψ (S (τ, t))) ∧
      ∀ u x σ t, (x ≠ x₀ ∨ ∀ z : ℤ, σ + (z : ℝ) ∉ Ioo α β) →
        relGerm (B u) (A u) x (σ, t) = relGerm b a x (σ, t) := by
  have hl : ∀ (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (i : Fin n),
      relGerm b a (Fin.castAdd m i) = b i := fun b a i => Fin.addCases_left i
  have hr : ∀ (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m),
      relGerm b a (Fin.natAdd n j) = a j := fun b a j => Fin.addCases_right j
  induction x₀ using Fin.addCases with
  | left i₀ =>
    obtain ⟨B, A, ε, hε, hB, hA, hg, hB0, hA0, hc, -, h1, hne, hoffB, -⟩ :=
      h.exists_window_family hδ₀.le (Sum.inl i₀) hψ hinj hα hαβ hβ hlt (fun hh => by simp at hh)
        hS (fun τ hτ => by rw [hcore τ hτ, hl, Sum.elim_inl]) hSinj
    refine ⟨B, A, ε, hε, hB, hA, hg, hB0, hA0, fun u x σ => ?_, fun τ hτ t ht => ?_,
      fun u x σ t hx => ?_⟩
    · induction x using Fin.addCases with
      | left i => rw [hl, hl]; exact hc u (Sum.inl i) σ
      | right j => rw [hr, hr]; exact hc u (Sum.inr j) σ
    · rw [hl]
      exact h1 τ hτ t ht
    · induction x using Fin.addCases with
      | left i =>
        rw [hl, hl]
        rcases hx with hx | hx
        · exact congrFun (hne u (Sum.inl i) fun hh => hx (by rw [Sum.inl.inj hh])) (σ, t)
        · exact hoffB u i σ hx t
      | right j =>
        rw [hr, hr]
        exact congrFun (hne u (Sum.inr j) Sum.inr_ne_inl) (σ, t)
  | right j₀ =>
    obtain ⟨B, A, ε, hε, hB, hA, hg, hB0, hA0, hc, -, h1, hne, -, hoffA⟩ :=
      h.exists_window_family hδ₀.le (Sum.inr j₀) hψ hinj hα hαβ hβ hlt
        (fun _ => hwin (Fin.addCases_right j₀)) hS
        (fun τ hτ => by rw [hcore τ hτ, hr, Sum.elim_inr]) hSinj
    refine ⟨B, A, ε, hε, hB, hA, hg, hB0, hA0, fun u x σ => ?_, fun τ hτ t ht => ?_,
      fun u x σ t hx => ?_⟩
    · induction x using Fin.addCases with
      | left i => rw [hl, hl]; exact hc u (Sum.inl i) σ
      | right j => rw [hr, hr]; exact hc u (Sum.inr j) σ
    · rw [hr]
      exact h1 τ hτ t ht
    · induction x using Fin.addCases with
      | left i =>
        rw [hl, hl]
        exact congrFun (hne u (Sum.inl i) Sum.inl_ne_inr) (σ, t)
      | right j =>
        rw [hr, hr]
        rcases hx with hx | hx
        · exact congrFun (hne u (Sum.inr j) fun hh => hx (by rw [Sum.inr.inj hh])) (σ, t)
        · exact hoffA u j σ (by simpa using hx 0) t

end Skein.RelFibred
