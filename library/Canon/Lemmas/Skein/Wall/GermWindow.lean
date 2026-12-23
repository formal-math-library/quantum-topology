/-
Window surgery for germs of tangles.
-/
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.Fibred.Shear
import Canon.Lemmas.Skein.RelKauffman.ArcFunction
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Canon.Lemmas.Skein.Wall.Steps

/-!
# Window surgery for germs of tangles

A germ of a tangle (`Skein.KRel.IsTangleGerm`) may be replaced, along a window of interior
parameters of one component shorter than a period, by any germ of a band with the same core
which is given in an injective local diffeomorphism of `ℝ³` into the thickened surface: the new
germ is a framing of the same cores in the same class, and nothing changes outside the window.
This is `Skein.exists_isBandGerm_window_family` for tangles with ends.

## Main results

* `Skein.KRel.exists_periodic_eq_id`: a smooth function of period `1` with values in `[0, 1]`
  which is the identity near a closed interval of `(0, 1)`.
* `Skein.KRel.IsTangleGerm.exists_window_component`: the family of maps of one component.
* `Skein.KRel.IsTangleGerm.exists_window_framingHomotopic`: the window surgery.

## Proof

For a closed component the family is that of `Skein.exists_window_family`.  An arc is first
made periodic: composed with a periodic function of the parameter which is the identity near
the window, it is a smooth map of the plane of period `1`, to which `Skein.exists_window_family`
applies; the family so obtained is used near the window and the arc elsewhere.  The other
components do not move, and every member of the family is a germ of a tangle by
`Skein.KRel.IsTangleGerm.of_sameCores`: new values are taken only in the range of the local
diffeomorphism, which consists of interior points.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace Skein.KRel

/-- A smooth function of period `1` with values in `[0, 1]` which is the identity on an open
interval around the closed interval `[s₁, s₂]` of `(0, 1)`. -/
theorem exists_periodic_eq_id {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h1 : s₂ < 1) :
    ∃ (l : ℝ → ℝ) (q₁ q₂ : ℝ), ContDiff ℝ ∞ l ∧ (∀ s, l (s + 1) = l s) ∧
      (∀ s, l s ∈ Icc (0 : ℝ) 1) ∧ 0 < q₁ ∧ q₁ < s₁ ∧ s₂ < q₂ ∧ q₂ < 1 ∧
      ∀ s ∈ Ioo q₁ q₂, l s = s := by
  obtain ⟨f, hf, hf0, hf1, hfone, hfl, hfr⟩ := Fibred.exists_contDiff_cutoff
    (a₁ := s₁ / 3) (a₂ := 2 * s₁ / 3) (b₂ := s₂ + (1 - s₂) / 3) (b₁ := s₂ + 2 * (1 - s₂) / 3)
    (by linarith) (by linarith)
  -- the periodisation of `f x * (x - 1 / 2)`
  obtain ⟨μ, hμ, hμper, hμeq, hμ0⟩ := RelKauffmanCylinder.exists_periodic_eq_of_eq_zero
    (f := fun x : ℝ => f x * (x - 1 / 2)) (a := s₁ / 3) (L := s₂ + 2 * (1 - s₂) / 3 - s₁ / 3)
    (hf.mul (contDiff_id.sub contDiff_const)) (by linarith) (by
      rintro s (hs | hs)
      · show f s * (s - 1 / 2) = 0
        rw [hfl s hs, zero_mul]
      · show f s * (s - 1 / 2) = 0
        rw [hfr s (by linarith), zero_mul])
  refine ⟨fun s => 1 / 2 + μ s, 2 * s₁ / 3, s₂ + (1 - s₂) / 3, contDiff_const.add hμ,
    fun s => by simp only [hμper], fun s => ?_, by linarith, by linarith, by linarith, by linarith,
    fun s hs => ?_⟩
  · by_cases hex : ∃ z : ℤ, s₁ / 3 < s + z ∧ s + z < s₁ / 3 + (s₂ + 2 * (1 - s₂) / 3 - s₁ / 3)
    · obtain ⟨z, hz1, hz2⟩ := hex
      show 1 / 2 + μ s ∈ Icc (0 : ℝ) 1
      rw [hμeq s z hz1.le hz2.le]
      have h3 := hf0 (s + z)
      have h4 := hf1 (s + z)
      constructor
      · nlinarith
      · nlinarith
    · show 1 / 2 + μ s ∈ Icc (0 : ℝ) 1
      rw [hμ0 s fun z hz1 hz2 => hex ⟨z, hz1, hz2⟩]
      constructor <;> norm_num
  · have h := hμeq s 0 (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
    simp only [Int.cast_zero, add_zero] at h
    show 1 / 2 + μ s = s
    rw [h, hfone s hs.1.le hs.2.le]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The family of one component for a window surgery.**  Let `(c, a)` be a germ of a tangle,
`χ` an injective local diffeomorphism of `ℝ³` into the thickened surface and `Sg` a smooth map
of the plane into `ℝ³` such that `χ ∘ Sg` is a germ of a band on the core of the component `k`
along the window `s₁ ≤ s ≤ s₂` of interior parameters, shorter than a period.  Then there is a
family `G u` of maps of the strip of the component `k`, jointly smooth, periodic for a closed
component, which starts at the component `k` of the germ, keeps its core and the injectivity of
the differentials along it, never changes the component outside the window, takes new values
only in the range of `χ`, and ends at a map equal to `χ ∘ Sg` on the inner window
`s₁' ≤ s ≤ s₂'`, for the widths `|t| ≤ δ`. -/
theorem IsTangleGerm.exists_window_component (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m)
    {χ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ χ)
    (hinj : Injective χ) {s₁ s₁' s₂' s₂ : ℝ} (h1 : s₁ < s₁') (h12 : s₁' ≤ s₂') (h2 : s₂' < s₂)
    (hlt : s₂ - s₁ < 1) (hdom : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    {Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ Sg)
    (hcore : ∀ s ∈ Icc s₁ s₂, χ (Sg (s, 0)) = core c a k s)
    (hSinj : ∀ s ∈ Icc s₁ s₂, Injective (fderiv ℝ Sg (s, 0))) :
    ∃ (G : ℝ → ℝ × ℝ → S × ℝ) (δ : ℝ), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
        (univ ×ˢ (coreDom k ×ˢ univ)) ∧
      (k.isLeft → ∀ u s t, G u (s + 1, t) = G u (s, t)) ∧ G 0 = Sum.elim c a k ∧
      (∀ u, ∀ s ∈ coreDom k, G u (s, 0) = core c a k s) ∧
      (∀ u, ∀ s ∈ coreDom k, Injective
        (modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (G u) (coreDom k ×ˢ univ) (s, 0))) ∧
      (∀ u p, G u p = Sum.elim c a k p ∨ G u p ∈ range χ) ∧
      (∀ s ∈ Icc s₁' s₂', ∀ t, |t| ≤ δ → G 1 (s, t) = χ (Sg (s, t))) ∧
      ∀ u s, (∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) → ∀ t, G u (s, t) = Sum.elim c a k (s, t) := by
  classical
  rcases k with i | j
  · -- a closed component
    obtain ⟨Φ, δ, hδ, hΦsm, hΦper, hΦ0, hΦcore, hΦinj, hΦrange, hΦ1, hΦoff⟩ :=
      exists_window_family (hg.closed.1 i) (hg.closed.2.1 i) hχ hinj h1 h12 h2 hlt
        (fun τ _ => hg.closed.2.2.1 i τ) hS hcore hSinj
    refine ⟨Φ, δ, hδ, hΦsm.contMDiffOn, fun _ => hΦper, hΦ0, fun u s _ => hΦcore u s,
      fun u s _ => ?_, hΦrange, hΦ1, hΦoff⟩
    rw [modelDerivWithin, coreDom_inl, univ_prod_univ, mfderivWithin_univ]
    exact hΦinj u s (hg.closed.2.2.1 i s)
  · -- an arc: the window lies in `(0, 1)`
    have hsub : Icc s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := by
      have h := hdom
      rw [coreDom_inr, interior_Icc] at h
      exact h
    have hs₁ : 0 < s₁ := (hsub ⟨le_rfl, by linarith⟩).1
    have hs₂ : s₂ < 1 := (hsub ⟨by linarith, le_rfl⟩).2
    obtain ⟨l, q₁, q₂, hl, hlper, hl01, hq₁, hq₁s, hq₂s, hq₂, hlid⟩ :=
      exists_periodic_eq_id hs₁ hs₂
    have hwinV : Icc s₁ s₂ ⊆ Ioo q₁ q₂ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hstrip : ∀ s ∈ Ioo q₁ q₂,
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 ((s, 0) : ℝ × ℝ) := fun s hs =>
      prod_mem_nhds (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])) Filter.univ_mem
    have hfstV : ∀ s ∈ Ioo q₁ q₂, ∀ᶠ p : ℝ × ℝ in 𝓝 ((s, 0) : ℝ × ℝ), p.1 ∈ Ioo q₁ q₂ :=
      fun s hs => continuousAt_fst.eventually (Ioo_mem_nhds hs.1 hs.2)
    -- the arc made periodic
    have hlm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (l p.1, p.2) :=
      ((hl.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    have hb₀sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ => a j (l p.1, p.2) :=
      (hg.contMDiffOn j).comp_contMDiff hlm fun p => ⟨hl01 p.1, mem_univ _⟩
    have hb₀V : ∀ p : ℝ × ℝ, p.1 ∈ Ioo q₁ q₂ → a j (l p.1, p.2) = a j p := by
      intro p hp
      rw [hlid p.1 hp]
    have hb₀inj : ∀ s ∈ Ioo q₁ q₂, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun p : ℝ × ℝ => a j (l p.1, p.2)) (s, 0)) := by
      intro s hs
      have hev : (fun p : ℝ × ℝ => a j (l p.1, p.2)) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] a j := by
        filter_upwards [hfstV s hs] with p hp
        exact hb₀V p hp
      rw [hev.mfderiv_eq, ← mfderivWithin_of_mem_nhds (hstrip s hs)]
      exact hg.injective_mfderivWithin j s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨Φ, δ, hδ, hΦsm, hΦper, hΦ0, hΦcore, hΦinj, hΦrange, hΦ1, hΦoff⟩ :=
      exists_window_family hb₀sm (fun s t => by simp only [hlper]) hχ hinj h1 h12 h2 hlt
        (fun τ hτ => hb₀inj τ (hwinV hτ)) hS
        (fun τ hτ => (hcore τ hτ).trans (hb₀V (τ, 0) (hwinV hτ)).symm) hSinj
    -- over `(q₁, q₂)` the family changes nothing outside the window
    have hΦV : ∀ u (p : ℝ × ℝ), p.1 ∈ Ioo q₁ q₂ → p.1 ∉ Ioo s₁ s₂ → Φ u p = a j p := by
      intro u p hp hpw
      obtain ⟨s, t⟩ := p
      rw [hΦoff u s (fun z hz => ?_) t]
      · exact hb₀V (s, t) hp
      · have h3 : ((-1 : ℤ) : ℝ) < z := by
          push_cast
          linarith [hz.1, hp.2]
        have h4 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          linarith [hz.2, hp.1]
        have h5 : -1 < z := by exact_mod_cast h3
        have h6 : z < 1 := by exact_mod_cast h4
        obtain rfl : z = 0 := by omega
        rw [Int.cast_zero, add_zero] at hz
        exact hpw hz
    set G : ℝ → ℝ × ℝ → S × ℝ := fun u p => if p.1 ∈ Ioo q₁ q₂ then Φ u p else a j p with hG
    have hGV : ∀ u (p : ℝ × ℝ), p.1 ∈ Ioo q₁ q₂ → G u p = Φ u p := fun u p hp => if_pos hp
    have hGout : ∀ u (p : ℝ × ℝ), p.1 ∉ Ioo s₁ s₂ → G u p = a j p := by
      intro u p hp
      by_cases hV : p.1 ∈ Ioo q₁ q₂
      · rw [hGV u p hV, hΦV u p hV hp]
      · exact if_neg hV
    refine ⟨G, δ, hδ, ?_, fun h => absurd h (by simp), ?_, fun u s hs => ?_, fun u s hs => ?_,
      fun u p => ?_, fun s hs t ht => ?_, fun u s hcond t => ?_⟩
    · -- joint smoothness
      intro q hq
      have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) q := by fun_prop
      by_cases hqV : q.2.1 ∈ Ioo q₁ q₂
      · have hev : (fun q : ℝ × ℝ × ℝ => G q.1 q.2) =ᶠ[𝓝 q] fun q : ℝ × ℝ × ℝ => Φ q.1 q.2 := by
          filter_upwards [hc.eventually (Ioo_mem_nhds hqV.1 hqV.2)] with q' hq'
          exact hGV q'.1 q'.2 hq'
        exact ((hΦsm q).congr_of_eventuallyEq hev).contMDiffWithinAt
      · have hqw : q.2.1 ∉ Icc s₁ s₂ := fun h => hqV (hwinV h)
        have hev : (fun q : ℝ × ℝ × ℝ => G q.1 q.2) =ᶠ[𝓝 q] fun q : ℝ × ℝ × ℝ => a j q.2 := by
          filter_upwards [hc.eventually (isClosed_Icc.isOpen_compl.mem_nhds hqw)] with q' hq'
          exact hGout q'.1 q'.2 fun h => hq' (Ioo_subset_Icc_self h)
        have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
            (fun q : ℝ × ℝ × ℝ => a j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) q :=
          ((hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q' hq' => hq'.2) q hq
        exact hsm.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    · -- the beginning
      funext p
      by_cases hV : p.1 ∈ Ioo q₁ q₂
      · rw [hGV 0 p hV, hΦ0]
        exact hb₀V p hV
      · exact if_neg hV
    · -- the core
      by_cases hV : s ∈ Ioo q₁ q₂
      · rw [hGV u (s, 0) hV, hΦcore]
        exact hb₀V (s, 0) hV
      · exact if_neg hV
    · -- the differentials along the core
      show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (G u)
        (Icc (0 : ℝ) 1 ×ˢ univ) (s, 0))
      by_cases hV : s ∈ Ioo q₁ q₂
      · have hev : G u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] Φ u := by
          filter_upwards [hfstV s hV] with p hp
          exact hGV u p hp
        rw [mfderivWithin_of_mem_nhds (hstrip s hV), hev.mfderiv_eq]
        exact hΦinj u s (hb₀inj s hV)
      · have hsw : s ∉ Icc s₁ s₂ := fun h => hV (hwinV h)
        have hev : G u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] a j := by
          filter_upwards [continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hsw)]
            with p hp
          exact hGout u p fun h => hp (Ioo_subset_Icc_self h)
        rw [(hev.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hev.self_of_nhds]
        exact hg.injective_mfderivWithin j s hs
    · -- new values lie in the range of `χ`
      by_cases hV : p.1 ∈ Ioo q₁ q₂
      · rw [hGV u p hV]
        rcases hΦrange u p with h | h
        · exact Or.inl (h.trans (hb₀V p hV))
        · exact Or.inr h
      · exact Or.inl (if_neg hV)
    · rw [hGV 1 (s, t) (hwinV ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      exact hΦ1 s hs t ht
    · exact hGout u (s, t) fun h => hcond 0 (by simpa using h)

/-- **Window surgery for germs of tangles.**  Let `(c, a)` be a germ of a tangle, `χ` an
injective local diffeomorphism of `ℝ³` into the thickened surface and `Sg` a smooth map of the
plane into `ℝ³` such that `χ ∘ Sg` is a germ of a band on the core of the component `k` along
the window `s₁ ≤ s ≤ s₂` of interior parameters, shorter than a period.  Then there is a germ of
a tangle `(c', a')`, a framing of the same cores in the class of `(c, a)`, which is `χ ∘ Sg` on
the inner window `s₁' ≤ s ≤ s₂'` for the widths `|t| ≤ δ`, and is `(c, a)` outside the
window. -/
theorem IsTangleGerm.exists_window_framingHomotopic [IsManifold I ∞ S]
    (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {χ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ χ)
    (hinj : Injective χ) {s₁ s₁' s₂' s₂ : ℝ} (h1 : s₁ < s₁') (h12 : s₁' ≤ s₂') (h2 : s₂' < s₂)
    (hlt : s₂ - s₁ < 1) (hdom : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    {Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ Sg)
    (hcore : ∀ s ∈ Icc s₁ s₂, χ (Sg (s, 0)) = core c a k s)
    (hSinj : ∀ s ∈ Icc s₁ s₂, Injective (fderiv ℝ Sg (s, 0))) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (δ : ℝ), 0 < δ ∧
      FramingHomotopic I X c c' a a' ∧
      (∀ s ∈ Icc s₁' s₂', ∀ t : ℝ, |t| ≤ δ → Sum.elim c' a' k (s, t) = χ (Sg (s, t))) ∧
      ∀ (k' : Fin n ⊕ Fin m) (s : ℝ), (k' ≠ k ∨ ∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) →
        ∀ t, Sum.elim c' a' k' (s, t) = Sum.elim c a k' (s, t) := by
  classical
  obtain ⟨G, δ, hδ, hGsm, hGper, hG0, hGcore, hGinj, hGrange, hG1, hGoff⟩ :=
    hg.exists_window_component k hχ hinj h1 h12 h2 hlt hdom hS hcore hSinj
  -- the points of the range of `χ` are interior points
  have hint : ∀ x, χ x ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    intro x hx
    have h3 : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (χ x) :=
      ((hχ x).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h3 hx
  have hel : ∀ f : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ,
      Sum.elim (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) = f := fun f =>
    Sum.elim_comp_inl_inr f
  have hcoref : ∀ (f : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ) (k' : Fin n ⊕ Fin m) (s : ℝ),
      core (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) k' s = f k' (s, 0) := by
    intro f k' s
    rcases k' with i | j <;> rfl
  have hsum : ∀ k', ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k')
      (coreDom k' ×ˢ univ) := IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c a) hg
  have hinjsum : ∀ k', ∀ s ∈ coreDom (n := n) (m := m) k', Injective
      (modelDerivWithin (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k') (coreDom k' ×ˢ univ) (s, 0)) := by
    intro k' s hs
    rcases k' with i | j
    · rw [modelDerivWithin, coreDom_inl, univ_prod_univ, mfderivWithin_univ]
      exact hg.closed.2.2.1 i s
    · exact hg.injective_mfderivWithin j s hs
  -- the family: the component `k` moves, the others do not
  set γ : ℝ → Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ := fun u k' =>
    if k' = k then G u else Sum.elim c a k' with hγ
  have hγk : ∀ u, γ u k = G u := fun u => if_pos rfl
  have hγne : ∀ u k', k' ≠ k → γ u k' = Sum.elim c a k' := fun u k' h => if_neg h
  have hγ0 : γ 0 = Sum.elim c a := by
    funext k'
    by_cases hk : k' = k
    · rw [hk, hγk, hG0]
    · exact hγne 0 k' hk
  have hγcore : ∀ u k', ∀ s ∈ coreDom (n := n) (m := m) k', γ u k' (s, 0) = core c a k' s := by
    intro u k' s hs
    by_cases hk : k' = k
    · rw [hk, hγk]
      exact hGcore u s (hk ▸ hs)
    · rw [hγne u k' hk]
      rcases k' with i | j <;> rfl
  have hγoff : ∀ u k' s, (k' ≠ k ∨ ∀ z : ℤ, s + (z : ℝ) ∉ Ioo s₁ s₂) →
      ∀ t, γ u k' (s, t) = Sum.elim c a k' (s, t) := by
    intro u k' s hcond t
    by_cases hk : k' = k
    · rw [hk, hγk]
      exact hGoff u s (hcond.resolve_left fun h => h hk) t
    · rw [hγne u k' hk]
  -- the ends of the arcs do not move
  have hγend : ∀ u j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, γ u (Sum.inr j) (t, s) = a j (t, s) := by
    intro u j t ht s
    refine hγoff u (Sum.inr j) t ?_ s
    by_cases hk : Sum.inr j = k
    · right
      intro z hz
      have hsub : Ioo s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := by
        have h := hdom
        rw [← hk, coreDom_inr, interior_Icc] at h
        exact Ioo_subset_Icc_self.trans h
      have h3 := hsub hz
      rcases ht with rfl | rfl
      · have h4 : ((0 : ℤ) : ℝ) < z := by
          push_cast
          linarith [h3.1]
        have h5 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast
          linarith [h3.2]
        have h6 : 0 < z := by exact_mod_cast h4
        have h7 : z < 1 := by exact_mod_cast h5
        omega
      · have h4 : ((-1 : ℤ) : ℝ) < z := by
          push_cast
          linarith [h3.1]
        have h5 : (z : ℝ) < ((0 : ℤ) : ℝ) := by
          push_cast
          linarith [h3.2]
        have h6 : -1 < z := by exact_mod_cast h4
        have h7 : z < 0 := by exact_mod_cast h5
        omega
    · exact Or.inl hk
  have hγsm : ∀ k', ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => γ q.1 k' q.2) (univ ×ˢ (coreDom k' ×ˢ univ)) := by
    intro k'
    by_cases hk : k' = k
    · have e : (fun q : ℝ × ℝ × ℝ => γ q.1 k' q.2) = fun q : ℝ × ℝ × ℝ => G q.1 q.2 := by
        funext q
        rw [hk, hγk]
      rw [e, hk]
      exact hGsm
    · have e : (fun q : ℝ × ℝ × ℝ => γ q.1 k' q.2) =
          fun q : ℝ × ℝ × ℝ => Sum.elim c a k' q.2 := by
        funext q
        rw [hγne _ k' hk]
      rw [e]
      exact (hsum k').comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  -- every member of the family is a germ of a tangle
  have hgerm : ∀ u, IsTangleGerm I X (fun i => γ u (Sum.inl i)) fun j => γ u (Sum.inr j) := by
    intro u
    refine hg.of_sameCores (γ := γ u) (fun k' => ?_) (fun i s t => ?_) (hγcore u)
      (fun k' s hs => ?_) (fun j t ht s => ?_) (fun j t ht s => ?_) (fun j t ht => ?_)
    · have hslice : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
        (contDiff_const.prodMk contDiff_id).contMDiff
      exact (hγsm k').comp hslice.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
    · by_cases hk : Sum.inl i = k
      · rw [hk, hγk]
        exact hGper (by rw [← hk]; rfl) u s t
      · rw [hγne u _ hk]
        exact hg.closed.2.1 i s t
    · by_cases hk : k' = k
      · rw [hk, hγk]
        exact hGinj u s (hk ▸ hs)
      · rw [hγne u k' hk]
        exact hinjsum k' s hs
    · by_cases hk : Sum.inr j = k
      · rcases hGrange u (t, s) with heq | ⟨x, hx⟩
        · rw [hk, hγk, heq, ← hk]
          exact hg.mem_boundary_iff j t ht s
        · constructor
          · intro hb
            rw [hk, hγk, ← hx] at hb
            exact absurd hb (hint x)
          · intro h01
            rw [hγend u j t h01 s]
            exact (hg.mem_boundary_iff j t ht s).2 h01
      · rw [hγne u _ hk]
        exact hg.mem_boundary_iff j t ht s
    · rw [hγend u j t ht s, hγend u j t ht 0]
      exact (hg.end_vertical j t ht s).1
    · have e : (fun s => (γ u (Sum.inr j) (t, s)).2) = fun s => (a j (t, s)).2 := by
        funext s
        rw [hγend u j t ht s]
      rw [e]
      exact hg.end_upward j t ht
  refine ⟨fun i => γ 1 (Sum.inl i), fun j => γ 1 (Sum.inr j), δ, hδ,
    ⟨fun u i => γ u (Sum.inl i), fun u j => γ u (Sum.inr j),
      ⟨fun i => ?_, fun j => hγsm (Sum.inr j), fun u _ => hgerm u⟩, ?_, ?_, rfl, rfl,
      fun u _ k' s hs => ?_⟩, fun s hs t ht => ?_, fun k' s hcond t => ?_⟩
  · have h := hγsm (Sum.inl i)
    rw [coreDom_inl, univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at h
    exact h
  · funext i
    show γ 0 (Sum.inl i) = c i
    rw [hγ0]
    rfl
  · funext j
    show γ 0 (Sum.inr j) = a j
    rw [hγ0]
    rfl
  · rw [hcoref (γ u) k' s]
    exact hγcore u k' s hs
  · rw [hel (γ 1), hγk]
    exact hG1 s hs t ht
  · rw [hel (γ 1)]
    exact hγoff 1 k' s hcond t

end Skein.KRel
