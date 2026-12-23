/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Skein.Wall.GermWindow
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinWall
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# The vertical ribbon along a flat strand beside the wall

Let `(c, a)` be a germ of a tangle with cores in good position with respect to a wall, one of
whose cores runs, along an arc of parameters, in a plane `x = xa` of a wall chart beside the
wall.  A vertical realisation of the germ is changed along this arc only, by a window surgery:
the new framing, in the class of the given one, is the exact vertical ribbon along the strand
near a parameter of the arc, and its thin bands still cross the wall vertically and
transversally, with distinct heights, because the thin bands over the arc do not meet the wall.
This is the first half of the model of the cup move.

## Main results

* `Skein.KRel.eventually_forall_add_int_notMem_Icc`: a real number none of whose translates by
  integers lies in a compact interval has a neighbourhood of such numbers.
* `Skein.IsVerticalCrossing.of_eventually_eq`: crossing the wall vertically and transversally
  is a property of the band near the transversal, and passes to thinner bands.
* `Skein.KRel.IsWallChart.exists_flatStrand_thinBand`: the vertical ribbon along a flat strand.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **Vertical crossings are local and pass to thinner bands.**  Let the band `b` cross the wall
vertically and transversally at the parameter `(s, w t)`, where `0 < w ≤ 1` and `|t| ≤ 1`.  A
band `b'` which, for the parameters `s'` near `s`, is the band `b` made thinner by the factor
`w` crosses the wall vertically and transversally at the parameter `(s, t)`. -/
theorem IsVerticalCrossing.of_eventually_eq {W : Set S} {b b' : ℝ × ℝ → S × ℝ} {s t w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : IsVerticalCrossing I W b (s, w * t))
    (hb : ∀ᶠ s' in 𝓝 s, ∀ τ ∈ Icc (-1 : ℝ) 1, b' (s', τ) = b (s', w * τ)) :
    IsVerticalCrossing I W b' (s, t) := by
  obtain ⟨h1, h2, U, hU, φ, hφ, hWU, d, hd, hder⟩ := h
  have hmaps : MapsTo (fun τ : ℝ => w * τ) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro τ hτ
    have : |w * τ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_of_le_one_right hw.le (abs_le.2 hτ)).trans hw1
    exact abs_le.1 this
  have hs : ∀ τ ∈ Icc (-1 : ℝ) 1, b' (s, τ) = b (s, w * τ) := hb.self_of_nhds
  refine ⟨fun τ hτ => ?_, ?_, U, ?_, φ, hφ, hWU, d, hd, ?_⟩
  · change (b' (s, τ)).1 = (b' (s, t)).1
    rw [hs τ hτ, hs t ht]
    exact h1 (w * τ) (hmaps hτ)
  · have hmono := h2.comp ((strictMono_mul_left_of_pos hw).strictMonoOn _) hmaps
    exact hmono.congr fun τ hτ => by
      change (b (s, w * τ)).2 = (b' (s, τ)).2
      rw [hs τ hτ]
  · change U ∈ 𝓝 (b' (s, t)).1
    rw [hs t ht]
    exact hU
  · refine hder.congr_of_eventuallyEq ?_
    filter_upwards [hb] with s' hs'
    change φ (b' (s', t)).1 = φ (b (s', w * t)).1
    rw [hs' t ht]

namespace KRel

/-- A real number none of whose translates by integers lies in a compact interval has a
neighbourhood of such numbers. -/
theorem eventually_forall_add_int_notMem_Icc {s₁ s₂ s : ℝ}
    (h : ∀ z : ℤ, s + (z : ℝ) ∉ Icc s₁ s₂) :
    ∀ᶠ s' : ℝ in 𝓝 s, ∀ z : ℤ, s' + (z : ℝ) ∉ Icc s₁ s₂ := by
  -- finitely many translates come near the interval
  have hfin : {z : ℤ | s + (z : ℝ) ∈ Icc (s₁ - 1) (s₂ + 1)}.Finite := by
    refine (Set.finite_Icc ⌈s₁ - 1 - s⌉ ⌊s₂ + 1 - s⌋).subset fun z hz => ⟨?_, ?_⟩
    · exact Int.ceil_le.2 (by linarith [hz.1])
    · exact Int.le_floor.2 (by linarith [hz.2])
  have h1 : ∀ᶠ s' : ℝ in 𝓝 s, ∀ z ∈ {z : ℤ | s + (z : ℝ) ∈ Icc (s₁ - 1) (s₂ + 1)},
      s' + (z : ℝ) ∉ Icc s₁ s₂ := by
    refine hfin.eventually_all.2 fun z _ => ?_
    have hc : ContinuousAt (fun s' : ℝ => s' + (z : ℝ)) s :=
      (continuous_id.add continuous_const).continuousAt
    exact hc.eventually (isClosed_Icc.isOpen_compl.mem_nhds (h z))
  have h2 : ∀ᶠ s' : ℝ in 𝓝 s, |s' - s| < 1 := by
    filter_upwards [Metric.ball_mem_nhds s one_pos] with s' hs'
    simpa [Real.dist_eq] using hs'
  filter_upwards [h1, h2] with s' hs1 hs2 z hz
  by_cases hzm : s + (z : ℝ) ∈ Icc (s₁ - 1) (s₂ + 1)
  · exact hs1 z hzm hz
  · have h3 := abs_lt.1 hs2
    exact hzm ⟨by linarith [hz.1], by linarith [hz.2]⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

/-- **The vertical ribbon along a flat strand.**  Let `(c, a)` be a germ of a tangle with cores
in good position, whose core of the component `k` is, along the arc `s₁ ≤ s ≤ s₂` of interior
parameters, the curve `s ↦ (xa, Ys s, h (Ys s))` of the wall chart, in the plane `x = xa` beside
the wall, with `Ys' ≠ 0`.  Then there are a framing `(c', a')` of the same cores in the class of
`(c, a)`, a radius `r` and a width `w₁` such that

* near the parameter `sc` the band is the exact vertical ribbon along the strand:
  `(s, t) ↦ (xa, Ys s, h (Ys s) + t)` for `|s - sc| ≤ r`, `|t| ≤ w₁`;
* for every width `0 < w ≤ w₁` the thin bands of `(c', a')` are a tangle which crosses the wall
  vertically and transversally, with distinct heights over each component of the wall.

The hypothesis `hfrme` is the existence of vertical realisations of germs with cores in good
position. -/
theorem IsWallChart.exists_flatStrand_thinBand [T2Space S] (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k : Fin n ⊕ Fin m} {s₁ s₂ sc : ℝ} (hsc : sc ∈ Ioo s₁ s₂) (hlt : s₂ - s₁ < 1)
    (hI : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    {xa : ℝ} (hxa : xa ≠ 0) {Ys h : ℝ → ℝ} (hYs : ContDiff ℝ ∞ Ys)
    (hYs' : ∀ s ∈ Icc s₁ s₂, deriv Ys s ≠ 0) (hh : ContDiff ℝ ∞ h)
    (hflat : ∀ s ∈ Icc s₁ s₂, core c a k s = ψ !₂[xa, Ys s, h (Ys s)]) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (r w₁ : ℝ), 0 < r ∧ 0 < w₁ ∧
      Icc (sc - r) (sc + r) ⊆ Ioo s₁ s₂ ∧
      FramingHomotopic I (I.boundary S) c c' a a' ∧
      (∀ s ∈ Icc (sc - r) (sc + r), ∀ t : ℝ, |t| ≤ w₁ →
        Sum.elim c' a' k (s, t) = ψ !₂[xa, Ys s, h (Ys s) + t]) ∧
      ∀ w : ℝ, 0 < w → w ≤ w₁ →
        IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a') ∧
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w c' i) p) ∧
        (∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w a' j) p) ∧
        ∀ p ∈ bandSystemSet (thinBand w c') (thinBand w a'),
          ∀ q ∈ bandSystemSet (thinBand w c') (thinBand w a'), p.1 ∈ W → q.1 ∈ W →
          connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  -- a vertical realisation of the germ
  obtain ⟨T, c₁, a₁, w₀, hw₀, hfr₁, -, hT, hcl₁, har₁, hht₁⟩ := hfrme hg hgood fun _ _ => 1
  have hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁ := hfr₁.isTangleGerm_right
  have hcore₁ : SameCores c₁ c a₁ a := hfr₁.sameCores
  have hIdom : Icc s₁ s₂ ⊆ coreDom (n := n) (m := m) k := hI.trans interior_subset
  have hT1 : T.1.1 = bandSystemSet (thinBand w₀ c₁) (thinBand w₀ a₁) := by rw [hT]
  -- the vertical ribbon along the strand, in the wall chart
  set Sg : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[xa, Ys p.1, h (Ys p.1) + p.2]
    with hSg
  have hSgs : ContDiff ℝ ∞ Sg :=
    contDiff_vec3 contDiff_const (hYs.comp contDiff_fst)
      ((hh.comp (hYs.comp contDiff_fst)).add contDiff_snd)
  have hSinj : ∀ s ∈ Icc s₁ s₂, Injective (fderiv ℝ Sg (s, 0)) := by
    intro s hs
    have hd : HasFDerivAt Sg (fderiv ℝ Sg (s, 0)) (s, 0) :=
      (hSgs.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => Ys p.1)
        ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ Sg (s, 0))) (s, 0) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
        (s, 0) hd
    have h1' : HasFDerivAt (fun p : ℝ × ℝ => Ys p.1)
        (deriv Ys s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Ys) (f := Prod.fst) (s, 0)
        (hYs.differentiable (by simp)).differentiableAt.hasDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => h (Ys p.1) + p.2)
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ Sg (s, 0))) (s, 0) :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
        (s, 0) hd
    have h2' : HasFDerivAt (fun p : ℝ × ℝ => h (Ys p.1) + p.2)
        (deriv (h ∘ Ys) s • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, 0) :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := h ∘ Ys) (f := Prod.fst) (s, 0)
        ((hh.comp hYs).differentiable (by simp)).differentiableAt.hasDerivAt
        hasFDerivAt_fst).add hasFDerivAt_snd
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h1.unique h1')
    have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (h2.unique h2')
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, smul_apply,
      ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul] at e1 e2
    have hv1 : v.1 = 0 := (mul_eq_zero.1 e1.symm).resolve_left (hYs' s hs)
    rw [hv1, mul_zero, zero_add] at e2
    exact Prod.ext hv1 e2.symm
  -- the window surgery
  set r : ℝ := min (sc - s₁) (s₂ - sc) / 2 with hr
  have hm : 0 < min (sc - s₁) (s₂ - sc) := lt_min (sub_pos.2 hsc.1) (sub_pos.2 hsc.2)
  have hr0 : 0 < r := half_pos hm
  have hr1 : s₁ < sc - r := by
    have := min_le_left (sc - s₁) (s₂ - sc)
    linarith
  have hr2 : sc + r < s₂ := by
    have := min_le_right (sc - s₁) (s₂ - sc)
    linarith
  obtain ⟨c', a', δ, hδ, hfr', hrib, hout⟩ :=
    hg₁.exists_window_framingHomotopic k hψ.isFibreChart.isLocalDiffeomorph
      hψ.isFibreChart.injective hr1 (by linarith : sc - r ≤ sc + r) hr2 hlt hI hSgs
      (fun s hs => by
        rw [hcore₁ k s (hIdom hs), hflat s hs]
        simp [hSg]) hSinj
  have hg' : IsTangleGerm I (I.boundary S) c' a' := hfr'.isTangleGerm_right
  have hcore' : SameCores c' c₁ a' a₁ := hfr'.sameCores
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the thin bands are tangles
  obtain ⟨ε₁, hε₁, htan⟩ := hg'.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  -- the thin transversals over the window do not meet the wall
  obtain ⟨ε₂, hε₂, hoff⟩ := IsTangleGermFamily.exists_pos_forall_notMem_wall hW.isClosed
    hg'.isTangleGermFamily_const (K := fun k' => if k' = k then Icc s₁ s₂ else ∅)
    (fun k' => by
      split_ifs
      · exact isCompact_Icc
      · exact isCompact_empty)
    (fun k' => by
      split_ifs with hk
      · rw [hk]
        exact hIdom
      · exact empty_subset _)
    (fun u _ k' s hs => by
      split_ifs at hs with hk
      · subst hk
        rw [hcore' k' s (hIdom hs), hcore₁ k' s (hIdom hs), hflat s hs, hψ.isFibreChart.proj,
          hψ.symm_mem_wall_iff]
        simpa using hxa
      · exact absurd hs (notMem_empty s))
  -- a transversal which meets the wall lies where the bands were not changed
  have key : ∀ (k' : Fin n ⊕ Fin m) (s τ : ℝ), (k'.isRight → s ∈ Icc (0 : ℝ) 1) → |τ| ≤ ε₂ →
      (Sum.elim c' a' k' (s, τ)).1 ∈ W →
      ∀ᶠ s' in 𝓝 s, ∀ t, Sum.elim c' a' k' (s', t) = Sum.elim c₁ a₁ k' (s', t) := by
    intro k' s τ hs hτ hmem
    by_cases hk : k' = k
    · have hno : ∀ z : ℤ, s + z ∉ Icc s₁ s₂ := by
        intro z hz
        have hper : Sum.elim c' a' k' (s, τ) = Sum.elim c' a' k' (s + z, τ) := by
          rcases k' with i | j
          · exact (apply_add_int_of_periodic (hg'.closed.2.1 i) z s τ).symm
          · have hz01 : s + z ∈ Ioo (0 : ℝ) 1 := by
              have h3 := hI hz
              rwa [← hk, coreDom_inr, interior_Icc] at h3
            have hs01 := hs rfl
            have hz0 : z = 0 := by
              have h3 : (z : ℝ) < 1 := by linarith [hz01.2, hs01.1]
              have h4 : (-1 : ℝ) < z := by linarith [hz01.1, hs01.2]
              have h5 : z < 1 := by exact_mod_cast h3
              have h6 : -1 < z := by exact_mod_cast h4
              omega
            rw [hz0]
            simp
        rw [hper] at hmem
        exact hoff 0 h01 k' (s + z) (by rw [if_pos hk]; exact hz) τ hτ hmem
      filter_upwards [eventually_forall_add_int_notMem_Icc hno] with s' hs' t
      exact hout k' s' (Or.inr fun z hz => hs' z (Ioo_subset_Icc_self hz)) t
    · exact Filter.Eventually.of_forall fun s' t => hout k' s' (Or.inl hk) t
  set w₁ : ℝ := min (min δ ε₁) (min ε₂ w₀) with hw₁
  refine ⟨c', a', r, w₁, hr0, lt_min (lt_min hδ hε₁) (lt_min hε₂ hw₀),
    fun s hs => ⟨hr1.trans_le hs.1, hs.2.trans_lt hr2⟩, hfr₁.trans hfr',
    fun s hs t ht => hrib s hs t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))),
    fun w hw hww => ?_⟩
  have hwε₁ : w ≤ ε₁ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwε₂ : w ≤ ε₂ := hww.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hww₀ : w ≤ w₀ := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq : 0 < w / w₀ := div_pos hw hw₀
  have hq1 : w / w₀ ≤ 1 := (div_le_one hw₀).2 hww₀
  have hmul : ∀ t : ℝ, w₀ * (w / w₀ * t) = w * t := fun t => by
    field_simp
  have hqmem : ∀ t ∈ Icc (-1 : ℝ) 1, w / w₀ * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have : |w / w₀ * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hq]
      exact (mul_le_of_le_one_right hq.le (abs_le.2 ht)).trans hq1
    exact abs_le.1 this
  have hloc : ∀ (k' : Fin n ⊕ Fin m) (s t : ℝ), (k'.isRight → s ∈ Icc (0 : ℝ) 1) →
      t ∈ Icc (-1 : ℝ) 1 → (Sum.elim c' a' k' (s, w * t)).1 ∈ W →
      ∀ᶠ s' in 𝓝 s, ∀ t', Sum.elim c' a' k' (s', t') = Sum.elim c₁ a₁ k' (s', t') := by
    intro k' s t hs ht hmem
    refine key k' s (w * t) hs ?_ hmem
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le (abs_le.2 ht)).trans hwε₂
  refine ⟨htan 0 h01 w hw hwε₁, fun i p hp hpW => ?_, fun j p hp hpW => ?_,
    fun p hp q hq' hpW hqW hcomp hheight => ?_⟩
  · -- the closed bands
    obtain ⟨s, t⟩ := p
    rw [thinBand_apply] at hpW
    have hev := hloc (Sum.inl i) s t (fun h => by simp at h) hp hpW
    have hself : c' i (s, w * t) = c₁ i (s, w * t) := hev.self_of_nhds (w * t)
    refine IsVerticalCrossing.of_eventually_eq hq hq1 hp
      (hcl₁ i (s, w / w₀ * t) (hqmem t hp) ?_) ?_
    · rw [thinBand_apply, hmul, ← hself]
      exact hpW
    · filter_upwards [hev] with s' hs' τ _
      rw [thinBand_apply, thinBand_apply, hmul]
      exact hs' (w * τ)
  · -- the bands with ends
    obtain ⟨s, t⟩ := p
    rw [thinBand_apply] at hpW
    have hev := hloc (Sum.inr j) s t (fun _ => hp.1) hp.2 hpW
    have hself : a' j (s, w * t) = a₁ j (s, w * t) := hev.self_of_nhds (w * t)
    refine IsVerticalCrossing.of_eventually_eq hq hq1 hp.2
      (har₁ j (s, w / w₀ * t) ⟨hp.1, hqmem t hp.2⟩ ?_) ?_
    · rw [thinBand_apply, hmul, ← hself]
      exact hpW
    · filter_upwards [hev] with s' hs' τ _
      rw [thinBand_apply, thinBand_apply, hmul]
      exact hs' (w * τ)
  · -- the heights: the points over the wall are points of the realisation
    have hsub : ∀ x ∈ bandSystemSet (thinBand w c') (thinBand w a'), x.1 ∈ W →
        x ∈ bandSystemSet (thinBand w₀ c₁) (thinBand w₀ a₁) := by
      rintro x (⟨i, s, t, ht, rfl⟩ | hx) hxW
      · rw [thinBand_apply] at hxW
        have hself : c' i (s, w * t) = c₁ i (s, w * t) :=
          (hloc (Sum.inl i) s t (fun h => by simp at h) (abs_le.1 ht) hxW).self_of_nhds (w * t)
        refine Or.inl ⟨i, s, w / w₀ * t, abs_le.2 (hqmem t (abs_le.1 ht)), ?_⟩
        rw [thinBand_apply, thinBand_apply, hmul, hself]
      · obtain ⟨j, ⟨s, t⟩, hst, rfl⟩ := mem_iUnion.1 hx
        rw [thinBand_apply] at hxW
        have hself : a' j (s, w * t) = a₁ j (s, w * t) :=
          (hloc (Sum.inr j) s t (fun _ => hst.1) hst.2 hxW).self_of_nhds (w * t)
        refine Or.inr (mem_iUnion.2 ⟨j, (s, w / w₀ * t), ⟨hst.1, hqmem t hst.2⟩, ?_⟩)
        rw [thinBand_apply, thinBand_apply, hmul, hself]
    exact hht₁ p (hT1 ▸ hsub p hp hpW) q (hT1 ▸ hsub q hq' hqW) hpW hqW hcomp hheight

end KRel

end Skein
