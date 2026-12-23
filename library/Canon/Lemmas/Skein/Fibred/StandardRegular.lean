/-
The standard crossing and its standard smoothings, in a fibre chart, are regular over the square.
-/
import Canon.Lemmas.Skein.Fibred.StripTwist
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.Skein.Pictures

/-!
# The standard germs are regular over their square

A band germ which is in standard position over a square of a fibre chart is regular over this
square (`Skein.Fibred.IsRegularGermOver`): the shadows of its cores are regular there, and it has
no vertical point there.  This file proves it for the standard crossing
(`Skein.Fibred.IsCrossingGerm`) and for the standard smoothings
(`Skein.Fibred.IsSmoothingGerm`).

The cores are read in the one fibre chart `ψ` of the standard position, which is enough by
`Skein.Fibred.isRegularOver_of_exists_isFibreChart`.  A point of a core whose shadow lies over
the square is a point `ψ q` with `q` over the square.  For a smoothing these `q` lie on arcs in
the plane of height `0`, so two points of cores with the same shadow coincide: the shadows have
no double point over the square, and their velocity does not vanish because the twist function
does not.  For the crossing every such point lies on the upper or on the lower strand, and near
it the shadow of the core runs along the first or the second axis at constant nonzero speed; two
points of the same strand with the same shadow coincide, so a double point of the shadows is
the meeting point of the two axes, where the velocities are independent, and there is no triple
point.

## Main results

* `Skein.Fibred.IsFibreChart.exists_eq_of_proj_mem_square`: the points of `M` over a square of
  the base chart, in the fibre chart.
* `Skein.Fibred.IsFibreChart.apply_eq_of_proj_eq`: points of a fibre chart with the same shadow
  have the same horizontal coordinates.
* `Skein.Fibred.IsFibreChart.forall_deriv_twistDet_ne_zero`: a band germ whose twist function in
  one fibre chart has no zero over a set has no vertical point over it.
* `Skein.Fibred.IsSmoothingGerm.isRegularGermOver`: a standard smoothing is regular over its
  square.
* `Skein.Fibred.IsCrossingGerm.isRegularGermOver`: a standard crossing is regular over its
  square.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Points over a square of a fibre chart -/

/-- An interior point of `M` whose shadow lies over the open square of half side `ρ` of the base
chart is a point of the fibre chart with horizontal coordinates in the square. -/
theorem IsFibreChart.exists_eq_of_proj_mem_square {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {x : M} (hx : I.IsInteriorPoint x) {ρ : ℝ}
    (hW : p x ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) :
    ∃ q : EuclideanSpace ℝ (Fin 3), |q 0| < ρ ∧ |q 1| < ρ ∧ x = ψ q := by
  obtain ⟨hsrc, hsq⟩ := hψ.mem_symm_image_iff.1 hW
  obtain ⟨q, rfl⟩ := hψ.mem_range x hx hsrc
  rw [hψ.chart_proj] at hsq
  refine ⟨q, ?_, ?_, rfl⟩
  · have := hsq.1
    rwa [Reidemeister.shadowL_apply_zero] at this
  · have := hsq.2
    rwa [Reidemeister.shadowL_apply_one] at this

/-- Two points of a fibre chart with the same shadow have the same horizontal coordinates. -/
theorem IsFibreChart.apply_eq_of_proj_eq {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {q q' : EuclideanSpace ℝ (Fin 3)} (h : p (ψ q) = p (ψ q')) :
    q 0 = q' 0 ∧ q 1 = q' 1 := by
  have h1 : Reidemeister.shadowL q = Reidemeister.shadowL q' := by
    rw [← hψ.chart_proj q, ← hψ.chart_proj q', h]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp only [Reidemeister.shadowL_apply_zero, Reidemeister.shadowL_apply_one] at h0 h1'
  exact ⟨h0, h1'⟩

/-- The vertical points of a band germ whose twist function in one fibre chart has no zero over
the subset `W` of the surface: the second clause of regularity over `W` holds. -/
theorem IsFibreChart.forall_deriv_twistDet_ne_zero {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {W : Set F} (hW : W ⊆ e.source)
    (hne : ∀ i s, p (g i (s, 0)) ∈ W → twistDet p e g i s ≠ 0) :
    ∀ e' ψ', IsFibreChart o p e' ψ' → ∀ i s, p (g i (s, 0)) ∈ W → p (g i (s, 0)) ∈ e'.source →
      twistDet p e' g i s = 0 → deriv (twistDet p e' g i) s ≠ 0 := by
  intro e' ψ' h' i s hsW hsrc' h0
  have hint := hg.2.2.2.2 i s
  exact absurd (h'.twistDet_eq_zero_of_twistDet_eq_zero hψ hg.1 i (h'.mem_range _ hint hsrc')
    (hψ.mem_range _ hint (hW hsW)) h0) (hne i s hsW)

/-! ### The standard smoothings -/

/-- **A standard smoothing is regular over its square.**  If over the open square of half side
`ρ` of a fibre chart the cores of the band germ `g'` are the arcs of the `0`-smoothing or of the
`∞`-smoothing of the standard crossing and `g'` is not vertical there, then over this square the
shadows of the cores of `g'` are regular, without double points, and `g'` has no vertical
point. -/
theorem IsSmoothingGerm.isRegularGermOver {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ : ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M}
    {g' : Fin n' → ℝ × ℝ → M} (h : IsSmoothingGerm p e ψ ρ C g g') (hg' : IsBandGerm I g') :
    IsRegularGermOver o p g' (e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) := by
  have hWsrc : e.symm '' {v : EuclideanSpace ℝ (Fin 2) | |v 0| < ρ ∧ |v 1| < ρ} ⊆ e.source :=
    fun y hy => (hψ.mem_symm_image_iff.1 hy).1
  have hflat : ∀ q ∈ C, q 2 = 0 := by
    intro q hq
    rcases hC with rfl | rfl
    · exact hq.1
    · exact hq.1
  -- the core points over the square
  have key : ∀ i s, p (g' i (s, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} →
      ∃ q : EuclideanSpace ℝ (Fin 3), q ∈ C ∧ g' i (s, 0) = ψ q ∧ twistDet p e g' i s ≠ 0 := by
    intro i s hs
    obtain ⟨q, h0, h1, hq⟩ := hψ.exists_eq_of_proj_mem_square (hg'.2.2.2.2 i s) hs
    exact ⟨q, h.arc i s q h0 h1 hq, hq, h.twist i s q h0 h1 hq⟩
  -- two core points over the square with the same shadow coincide
  have same : ∀ i j s s', p (g' i (s, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} →
      p (g' i (s, 0)) = p (g' j (s', 0)) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' hs hss'
    obtain ⟨q, hqC, hq, -⟩ := key i s hs
    obtain ⟨q', hqC', hq', -⟩ := key j s' (hss' ▸ hs)
    rw [hq, hq'] at hss'
    obtain ⟨e0, e1⟩ := hψ.apply_eq_of_proj_eq hss'
    have hqq : q = q' := by
      ext k
      fin_cases k
      · exact e0
      · exact e1
      · change q 2 = q' 2
        rw [hflat q hqC, hflat q' hqC']
    exact hg'.2.2.2.1 i j s s' (by rw [hq, hq', hqq])
  refine ⟨isRegularOver_of_exists_isFibreChart hg'.isCoreSystem ?_ ?_ ?_,
    hψ.forall_deriv_twistDet_ne_zero hg' hWsrc fun i s hs => ?_⟩
  · intro i s hs
    obtain ⟨q, -, -, htw⟩ := key i s hs
    refine ⟨e, ψ, hψ, hWsrc hs, fun h0 => htw ?_⟩
    change planeDet (deriv (fun s => e (p (g' i (s, 0)))) s) _ = 0
    rw [h0]
    simp [planeDet]
  · intro i j s s' hs hss' hne
    exact absurd (same i j s s' hs hss') hne
  · intro i j k s s' s'' hs hss' _
    exact Or.inl (same i j s s' hs hss')
  · obtain ⟨q, -, -, htw⟩ := key i s hs
    exact htw

/-! ### The standard crossing -/

/-- The velocity of the affine curve `s ↦ u + s • v` of the plane. -/
theorem deriv_add_smul_plane (u v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    deriv (fun s' : ℝ => u + s' • v) s = v := by
  have hd : HasDerivAt (fun s' : ℝ => u + s' • v) ((1 : ℝ) • v) s :=
    ((hasDerivAt_id s).smul_const v).const_add u
  rw [hd.deriv, one_smul]

/-- **A standard crossing is regular over its square.**  If over the open square of half side
`ρ` of a fibre chart the band germ `g` is the standard crossing, then over this square the
shadows of its cores are regular, with the crossing point as their only double point, and `g`
has no vertical point. -/
theorem IsCrossingGerm.isRegularGermOver {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} (h : IsCrossingGerm o p e ψ ρ g)
    (hg : IsBandGerm I g) :
    IsRegularGermOver o p g (e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) := by
  have hψ := h.chart
  have hWsrc : e.symm '' {v : EuclideanSpace ℝ (Fin 2) | |v 0| < ρ ∧ |v 1| < ρ} ⊆ e.source :=
    fun y hy => (hψ.mem_symm_image_iff.1 hy).1
  -- the local form of a core over the square: its strand, its point and its shadow velocity
  have key : ∀ i s, p (g i (s, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} →
      ∃ (b : Bool) (t w : ℝ), w ≠ 0 ∧
        g i (s, 0) = ψ (cond b (overStrip (t, 0)) (underStrip (t, 0))) ∧
        deriv (fun s => e (p (g i (s, 0)))) s =
          cond b (!₂[w, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, w] ∧
        twistDet p e g i s ≠ 0 := by
    intro i s hs
    obtain ⟨q, h0, h1, hq⟩ := hψ.exists_eq_of_proj_mem_square (hg.2.2.2.2 i s) hs
    obtain ⟨σ, a, w, ε, hσ, hw, -, hev⟩ := h.strip i s q h0 h1 hq
    have hcont : Filter.Tendsto (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
      (Continuous.prodMk continuous_id continuous_const).tendsto s
    have hev' : ∀ᶠ s' in 𝓝 s, g i (s', 0) = ψ (σ (a + w * s', 0)) := by
      filter_upwards [hcont.eventually hev] with s' hs'
      rw [hs', mul_zero]
    have hsh : (fun s' => e (p (g i (s', 0)))) =ᶠ[𝓝 s]
        fun s' => Reidemeister.shadowL (σ (a + w * s', 0)) := by
      filter_upwards [hev'] with s' hs'
      rw [hs', hψ.chart_proj]
    rcases hσ with rfl | rfl
    · refine ⟨true, a + w * s, w, hw, hev'.self_of_nhds, ?_, h.twistDet_ne_zero h0 h1 hq⟩
      rw [hsh.deriv_eq]
      have hfun : (fun s' : ℝ => Reidemeister.shadowL (overStrip (a + w * s', 0))) =
          fun s' => (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) + s' • !₂[w, 0] := by
        funext s'
        ext k
        fin_cases k
        · simp [overStrip_apply_zero]
          ring
        · simp [overStrip_apply_one]
      rw [hfun, deriv_add_smul_plane]
      rfl
    · refine ⟨false, a + w * s, w, hw, hev'.self_of_nhds, ?_, h.twistDet_ne_zero h0 h1 hq⟩
      rw [hsh.deriv_eq]
      have hfun : (fun s' : ℝ => Reidemeister.shadowL (underStrip (a + w * s', 0))) =
          fun s' => (!₂[0, a] : EuclideanSpace ℝ (Fin 2)) + s' • !₂[0, w] := by
        funext s'
        ext k
        fin_cases k
        · simp [underStrip_apply_zero]
        · simp [underStrip_apply_one]
          ring
      rw [hfun, deriv_add_smul_plane]
      rfl
  -- two core points on the same strand with the same shadow coincide
  have same : ∀ i j s s' (b : Bool) (t t' : ℝ),
      g i (s, 0) = ψ (cond b (overStrip (t, 0)) (underStrip (t, 0))) →
      g j (s', 0) = ψ (cond b (overStrip (t', 0)) (underStrip (t', 0))) →
      p (g i (s, 0)) = p (g j (s', 0)) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' b t t' hq hq' hss'
    have hss'' := hss'
    rw [hq, hq'] at hss''
    obtain ⟨e0, e1⟩ := hψ.apply_eq_of_proj_eq hss''
    have htt : t = t' := by
      cases b
      · simpa [underStrip_apply_one] using e1
      · simpa [overStrip_apply_zero] using e0
    exact hg.2.2.2.1 i j s s' (by rw [hq, hq', htt])
  refine ⟨isRegularOver_of_exists_isFibreChart hg.isCoreSystem ?_ ?_ ?_,
    hψ.forall_deriv_twistDet_ne_zero hg hWsrc fun i s hs => ?_⟩
  · intro i s hs
    obtain ⟨b, t, w, hw, -, hd, -⟩ := key i s hs
    refine ⟨e, ψ, hψ, hWsrc hs, ?_⟩
    rw [hd]
    intro h0
    cases b
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simp at h1
      exact hw h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      simp at h1
      exact hw h1
  · intro i j s s' hs hss' hne
    obtain ⟨b, t, w, hw, hq, hd, -⟩ := key i s hs
    obtain ⟨b', t', w', hw', hq', hd', -⟩ := key j s' (hss' ▸ hs)
    refine ⟨e, ψ, hψ, hWsrc hs, ?_⟩
    rw [hd, hd']
    by_cases hbb : b = b'
    · subst hbb
      exact absurd (same i j s s' b t t' hq hq' hss') hne
    · rw [LinearIndependent.pair_iff]
      intro x y hxy
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
      cases b <;> cases b'
      · exact absurd rfl hbb
      · simp at h0 h1
        exact ⟨h1.resolve_right hw, h0.resolve_right hw'⟩
      · simp at h0 h1
        exact ⟨h0.resolve_right hw, h1.resolve_right hw'⟩
      · exact absurd rfl hbb
  · intro i j k s s' s'' hs hss' hs's''
    obtain ⟨b₁, t₁, w₁, -, hq₁, -, -⟩ := key i s hs
    obtain ⟨b₂, t₂, w₂, -, hq₂, -, -⟩ := key j s' (hss' ▸ hs)
    obtain ⟨b₃, t₃, w₃, -, hq₃, -, -⟩ := key k s'' (hs's'' ▸ hss' ▸ hs)
    by_cases h12 : b₁ = b₂
    · subst h12
      exact Or.inl (same i j s s' b₁ t₁ t₂ hq₁ hq₂ hss')
    by_cases h23 : b₂ = b₃
    · subst h23
      exact Or.inr (Or.inl (same j k s' s'' b₂ t₂ t₃ hq₂ hq₃ hs's''))
    have h13 : b₁ = b₃ := by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all
    subst h13
    exact Or.inr (Or.inr (same i k s s'' b₁ t₁ t₃ hq₁ hq₃ (hss'.trans hs's'')))
  · obtain ⟨b, t, w, -, -, -, htw⟩ := key i s hs
    exact htw

end Skein.Fibred
