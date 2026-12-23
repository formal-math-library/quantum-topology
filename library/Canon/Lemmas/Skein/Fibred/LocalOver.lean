/-
Invariance in one fibre chart for diagrams with ends: the transfer from closed shadow diagrams.
-/
import Canon.Lemmas.Skein.Fibred.ChartShrink
import Canon.Lemmas.Skein.Fibred.GermPosition
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.LocalInvariance
import Canon.Lemmas.Skein.Fibred.ShadowOver
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.SurfaceDiagram.LocalEq

/-!
# Invariance in one fibre chart, for diagrams which are shadows over a part of the surface

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  The
class of the shadow diagram of a closed band germ, corrected by the half-twist number, does not
change along a family of band germs which moves only over the unit disc of a fibre chart, if the
two ends of the family are regular.  For links with ends the closed germs at hand show the link
only over a part `U` of the surface: they are regular over `U` only, and the diagrams that
matter, with arcs ending on the boundary of the surface, are shadow diagrams over `U` only.
This file carries the invariance over to this situation.

The two ends of the family are put in general position by a diffeomorphism of `M` which fixes
the points over a closed disc `Q` of the chart with `K ⊆ interior Q ⊆ Q ⊆ U`, where `K` is the
closed unit disc.  The closed shadow diagrams of the new ends agree with the given diagrams over
the interior of `Q`, which is the domain of a fibre chart with the same closed unit disc
(`Skein.Fibred.IsFibreChart.exists_shrink`), and the local form of the invariance of closed
shadows in this chart (`Skein.SurfaceDiagram.LocalEq`) gives the relation between the classes
of the given diagrams.  The half-twist numbers of the new ends are the numbers over `K`, which
are those of the given ends, plus the numbers over the complement of `K`, where the two ends
are the same germs.

## Main results

* `Skein.Fibred.IsHalfTwistNumberOver.unique`, `Skein.Fibred.IsHalfTwistNumber.exists_add_compl`,
  `Skein.Fibred.IsHalfTwistNumberOver.congr_of_eventually`: the half-twist number over a set is
  unique, additive in the set, and depends only on the germs of the band at the parameters near
  those over the set.
* `Skein.Fibred.IsShadowDiagram.agreeOn_of_isShadowDiagramOver`: a closed shadow diagram agrees
  over an open set with the diagrams which are shadows over this set of the same curves.
* `Skein.Fibred.IsGermFamily.mk_eq_zpow_smul_mk_of_local`: invariance in one fibre chart for
  diagrams which are shadows over a neighbourhood of the closed unit disc of the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

variable {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

/-! ### Half-twist numbers over a part of the surface -/

/-- A band germ has at most one half-twist number over a given set. -/
theorem IsHalfTwistNumberOver.unique {g : Fin n → ℝ × ℝ → M} {K : Set F} {h h' : ℤ}
    (hh : IsHalfTwistNumberOver o p g K h) (hh' : IsHalfTwistNumberOver o p g K h') : h = h' := by
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  obtain ⟨V', σ', hV', hσ', rfl⟩ := hh'
  have hVV : V = V' := Finset.ext fun x => (hV x).trans (hV' x).symm
  subst hVV
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨e, ψ, hψ, hsrc, -⟩ := ((hV x).1 hx).2.1
  rw [hσ x hx e ψ hψ hsrc, hσ' x hx e ψ hψ hsrc]

/-- The half-twist number of a band germ is the sum of its half-twist numbers over a set and
over the complement of the set. -/
theorem IsHalfTwistNumber.exists_add_compl {g : Fin n → ℝ × ℝ → M} {h : ℤ}
    (hh : IsHalfTwistNumber o p g h) (K : Set F) :
    ∃ a b : ℤ, IsHalfTwistNumberOver o p g K a ∧ IsHalfTwistNumberOver o p g Kᶜ b ∧
      h = a + b := by
  classical
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  refine ⟨∑ x ∈ V with p (g x.1 (x.2, 0)) ∈ K, σ x, ∑ x ∈ V with ¬ p (g x.1 (x.2, 0)) ∈ K, σ x,
    ⟨_, σ, fun x => ?_, fun x hx => hσ x (Finset.mem_filter.1 hx).1, rfl⟩,
    ⟨_, σ, fun x => ?_, fun x hx => hσ x (Finset.mem_filter.1 hx).1, rfl⟩,
    (Finset.sum_filter_add_sum_filter_not V _ σ).symm⟩
  · rw [Finset.mem_filter, hV x, and_assoc]
  · rw [Finset.mem_filter, hV x, and_assoc]
    rfl

/-- **The half-twist number over a set depends only on the germs along the fibres at the
parameters near those whose core point lies over the set.** -/
theorem IsHalfTwistNumberOver.congr_of_eventually {g g' : Fin n → ℝ × ℝ → M} {K : Set F}
    {h : ℤ} (hh : IsHalfTwistNumberOver o p g K h)
    (hgg : ∀ i s, p (g i (s, 0)) ∈ K →
      ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g' i (s', t) = g i (s', t))
    (hK : ∀ i s, p (g' i (s, 0)) ∈ K → p (g i (s, 0)) ∈ K) :
    IsHalfTwistNumberOver o p g' K h := by
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  have hpt : ∀ i s, p (g i (s, 0)) ∈ K → g' i (s, 0) = g i (s, 0) := fun i s h =>
    (hgg i s h).self_of_nhds.self_of_nhds
  refine ⟨V, σ, fun x => ?_, fun x hx e ψ hψ hsrc => ?_, rfl⟩
  · rw [hV x]
    constructor
    · rintro ⟨hx, hv, hxK⟩
      exact ⟨hx, (isVerticalAt_iff_of_eventually_eventually_eq (hgg x.1 x.2 hxK)).2 hv,
        hpt x.1 x.2 hxK ▸ hxK⟩
    · rintro ⟨hx, hv, hxK⟩
      have hxK' := hK x.1 x.2 hxK
      exact ⟨hx, (isVerticalAt_iff_of_eventually_eventually_eq (hgg x.1 x.2 hxK')).1 hv, hxK'⟩
  · have hxK := ((hV x).1 hx).2.2
    rw [twistSign_eq_of_eventually_eventually_eq (hgg x.1 x.2 hxK)]
    exact hσ x hx e ψ hψ (hpt x.1 x.2 hxK ▸ hsrc)

/-! ### Shadow diagrams which agree over a part of the surface -/

variable [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **A closed shadow diagram agrees with a shadow diagram over an open set.**  Let `c'` be a
core system with regular shadows and `c` a core system which is the same as `c'` over the open
subset `Ω` of the surface.  Then the shadow diagram of `c'` agrees over `Ω` with every diagram
of a marked surface which over a set containing `Ω` is a shadow diagram of `c`. -/
theorem IsShadowDiagram.agreeOn_of_isShadowDiagramOver [T2Space F] (hp : IsSmoothlyFibred o p)
    {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hreg' : IsRegularOver o p c' univ) {D' : SurfaceDiagram (∅ : Set F)}
    (hD' : IsShadowDiagram o p c' D') {Ω U : Set F} (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U) {B : Set F}
    {D : SurfaceDiagram B} (hD : IsShadowDiagramOver o p c U D)
    (hcc : ∀ i s, p (c i s) ∈ Ω → c' i s = c i s)
    (hcc' : ∀ i s, p (c' i s) ∈ Ω → c' i s = c i s) : D'.AgreeOn Ω D := by
  -- over `Ω` the two systems have the same shadows, which are the curves of `D`
  have hsh : {y | ∃ i s, p (c' i s) = y} ∩ Ω = {y | ∃ i s, p (c i s) = y} ∩ Ω := by
    ext y
    constructor
    · rintro ⟨⟨i, s, rfl⟩, hy⟩
      exact ⟨⟨i, s, by rw [hcc' i s hy]⟩, hy⟩
    · rintro ⟨⟨i, s, rfl⟩, hy⟩
      exact ⟨⟨i, s, by rw [hcc i s hy]⟩, hy⟩
  have hDΩ : D.carrier ∩ Ω = {y | ∃ i s, p (c' i s) = y} ∩ Ω := by
    rw [hsh]
    ext y
    constructor
    · rintro ⟨hy, hyΩ⟩
      have h1 : y ∈ {y | ∃ i s, p (c i s) = y} ∩ U := hD.1 ▸ (⟨hy, hΩU hyΩ⟩ : y ∈ D.carrier ∩ U)
      exact ⟨h1.1, hyΩ⟩
    · rintro ⟨hy, hyΩ⟩
      have h1 : y ∈ D.carrier ∩ U :=
        hD.1.symm ▸ (⟨hy, hΩU hyΩ⟩ : y ∈ {y | ∃ i s, p (c i s) = y} ∩ U)
      exact ⟨h1.1, hyΩ⟩
  -- near a parameter with shadow in `Ω` the two systems are the same curve
  have hev : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) k r, p (c k r) ∈ Ω →
      (fun t => e (p (c' k t))) =ᶠ[𝓝 r] fun t => e (p (c k t)) := by
    intro e k r hr
    have hcont : ContinuousAt (fun t => p (c k t)) r :=
      ContinuousAt.comp (g := p) (hp.1.continuousAt (hc.2.2.2.2 k r))
        (hc.1 k).continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hΩ.mem_nhds hr)] with t ht
    simp only [hcc k t ht]
  -- the marks at a double point of the shadows, the upper branch first
  have key : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M), IsFibreChart o p e ψ → ∀ i j s s',
      p (c' i s) ∈ Ω → p (c' i s) = p (c' j s') → p (c' i s) ∈ e.source →
      ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → chartHeight ψ (c' j s') < chartHeight ψ (c' i s) →
      D'.mark (p (c' i s)) = D.mark (p (c' i s)) := by
    intro e ψ hψ i j s s' hq heq hsrc hne hlt
    have hx : c' i s = c i s := hcc' i s hq
    have hx' : c' j s' = c j s' := hcc' j s' (heq ▸ hq)
    obtain ⟨η₁, hη₁, hm'⟩ := hD'.2 e ψ hψ i j s s' heq hsrc hne hlt
    obtain ⟨η₂, hη₂, hm⟩ := hD.2 e ψ hψ i j s s' (by rw [← hx, ← hx', heq])
      (by rw [← hx]; exact hsrc) (by rw [← hx]; exact hΩU hq) hne
      (by rw [← hx, ← hx']; exact hlt)
    obtain ⟨η₃, hη₃, hloc⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e
      (hev e i s (hx ▸ hq)) (hev e j s' (hx' ▸ heq ▸ hq))
    have hpos : 0 < min (min η₁ η₂) η₃ / 2 := half_pos (lt_min (lt_min hη₁ hη₂) hη₃)
    have hlt' : min (min η₁ η₂) η₃ / 2 < min (min η₁ η₂) η₃ :=
      half_lt_self (lt_min (lt_min hη₁ hη₂) hη₃)
    rw [hm' _ ⟨hpos, hlt'.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
      hloc _ (hlt'.le.trans (min_le_right _ _))]
    have h2 := hm _ ⟨hpos, hlt'.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    rw [← hx] at h2
    exact h2.symm
  intro q hq
  refine ⟨?_, ?_⟩
  · rw [hD'.1]
    constructor
    · intro h1
      have h2 : q ∈ D.carrier ∩ Ω := hDΩ.symm ▸ (⟨h1, hq⟩ : q ∈ {y | ∃ i s, p (c' i s) = y} ∩ Ω)
      exact h2.1
    · intro h1
      have h2 : q ∈ {y | ∃ i s, p (c' i s) = y} ∩ Ω := hDΩ ▸ (⟨h1, hq⟩ : q ∈ D.carrier ∩ Ω)
      exact h2.1
  · by_cases hy : q ∈ crossingSet p c'
    · obtain ⟨i, j, s, s', rfl, hj, hne⟩ := hy
      obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 (c' i s) (hc'.2.2.2.2 i s)
      have hsrc' : p (c' j s') ∈ e.source := hj ▸ hsrc
      have hxr : c' i s ∈ range ψ := hψ.mem_range _ (hc'.2.2.2.2 i s) hsrc
      have hxr' : c' j s' ∈ range ψ := hψ.mem_range _ (hc'.2.2.2.2 j s') hsrc'
      have hne' : c' i s ≠ c' j s' := fun h => hne (hc'.2.2.2.1 i j s s' h)
      rcases lt_or_gt_of_ne (hψ.chartHeight_ne hxr hxr' hj.symm hne') with hlt | hgt
      · have hne'' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
          rintro ⟨rfl, k, rfl⟩
          exact hne ⟨rfl, -k, by push_cast; ring⟩
        have := key e ψ hψ j i s' s (hj ▸ hq) hj hsrc' hne'' hlt
        rwa [hj] at this
      · exact key e ψ hψ i j s s' hq hj.symm hsrc hne hgt
    · rw [hD'.mark_eq_of_isArcAt]
      · refine (D.mark_eq q fun hcr => ?_).symm
        have hcr' : IsCrossingAt {y | ∃ i s, p (c' i s) = y} q (D.mark q) :=
          (isCrossingAt_congr hΩ hq hDΩ _).1 hcr
        obtain ⟨i, s, rfl⟩ := hcr'.mem
        exact not_isCrossingAt_of_isArcAt (hreg'.isArcAt_shadow hp hc' hy) _ hcr'
      · rintro ⟨i, s, rfl⟩
        exact hreg'.isArcAt_shadow hp hc' hy


/-! ### Invariance in one fibre chart, for diagrams with ends -/

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **Invariance in one fibre chart for shadows over a part of the surface.**  Let a smooth
family of band germs move only over the closed unit disc `K` of the base chart of a fibre chart,
and let its two ends be regular over an open set `U` containing `K`.  Let `E₀` and `E₁` be
diagrams of the marked surface `(F, B)` which over `U` are shadow diagrams of the cores of the
two ends and which agree outside `K`, and let `k₀`, `k₁` be the half-twist numbers over `K` of
the two ends.  Then `k₁ = k₀ + 2 m` and the class of `E₀` is `(-A³) ^ m` times the class of
`E₁`, for some integer `m`. -/
theorem IsGermFamily.mk_eq_zpow_smul_mk_of_local [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e 1 G)
    {U : Set F} (hU : IsOpen U) (hKU : e.symm '' Metric.closedBall 0 1 ⊆ U)
    (h0 : IsRegularGermOver o p (G 0) U) (h1 : IsRegularGermOver o p (G 1) U)
    {E₀ E₁ : SurfaceDiagram B}
    (hE₀ : IsShadowDiagramOver o p (fun i s => G 0 i (s, 0)) U E₀)
    (hE₁ : IsShadowDiagramOver o p (fun i s => G 1 i (s, 0)) U E₁)
    (hoff : E₀.AgreeOn (e.symm '' Metric.closedBall 0 1)ᶜ E₁) {k₀ k₁ : ℤ}
    (hk₀ : IsHalfTwistNumberOver o p (G 0) (e.symm '' Metric.closedBall 0 1) k₀)
    (hk₁ : IsHalfTwistNumberOver o p (G 1) (e.symm '' Metric.closedBall 0 1) k₁) :
    ∃ m : ℤ, k₁ = k₀ + 2 * m ∧
      LoopSkein.mk T R A E₀ = (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk T R A E₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a larger closed disc `Q` of the chart inside `U`
  obtain ⟨ρ, hρ, hQU⟩ : ∃ ρ : ℝ, 1 < ρ ∧ e.symm '' Metric.closedBall 0 ρ ⊆ U := by
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      |>.exists_cthickening_subset_open (hU.preimage hψ.continuous_symm) (image_subset_iff.1 hKU)
    rw [cthickening_closedBall hδ.le zero_le_one] at hδU
    exact ⟨δ + 1, by linarith, image_subset_iff.2 hδU⟩
  set K : Set F := e.symm '' Metric.closedBall 0 1 with hK
  set Q : Set F := e.symm '' Metric.closedBall 0 ρ with hQdef
  have hKc : IsClosed K := (hψ.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
  have hQc : IsClosed Q := (hψ.isCompact_symm_image (isCompact_closedBall 0 ρ)).isClosed
  have hKQ : K ⊆ Q := image_mono (Metric.closedBall_subset_closedBall hρ.le)
  -- general position of the two ends, by a diffeomorphism which fixes the points over `Q`
  obtain ⟨Ψ, -, -, hΨQ, -, hreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp
    (ι := Fin 2) (n := fun _ => n) (g := ![G 0, G 1])
    (fun j => by fin_cases j; exacts [hG.2 0 h01, hG.2 1 h11]) hQc hU hQU
    (fun j => by fin_cases j; exacts [h0, h1]) (κ := Empty)
    (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim)
  have hfix : ∀ x, p x ∈ Q → Ψ 1 x = x := hΨQ 1
  have hfix' : ∀ x, p (Ψ 1 x) ∈ Q → Ψ 1 x = x := fun x hx =>
    (Ψ 1).injective (hΨQ 1 (Ψ 1 x) hx)
  set G' : ℝ → Fin n → ℝ × ℝ → M := fun u i q => Ψ 1 (G u i q) with hG'def
  have hG' : IsGermFamily I G' := hG.comp_diffeomorph (Ψ 1)
  have hr0 : IsRegularGerm o p (G' 0) := hreg 0
  have hr1 : IsRegularGerm o p (G' 1) := hreg 1
  have hloc' : IsLocalFamily p e 1 G' := by
    intro i s
    rcases hloc i s with h | h
    · exact Or.inl fun u hu => (h u hu).mono fun t ht => congrArg (Ψ 1) ht
    · refine Or.inr fun u hu => ?_
      have h2 : G' u i (s, 0) = G u i (s, 0) := hfix _ (hKQ (h u hu))
      rw [h2]
      exact h u hu
  -- the fibre chart over the open disc of radius `ρ`
  obtain ⟨e₁, ψ₁, hψ₁, hsrc₁, hK₁⟩ := hψ.exists_shrink hρ
  have hloc₁ : IsLocalFamily p e₁ 1 G' := hloc'.of_symm_image_eq hK₁
  have hΩQ : e₁.source ⊆ Q := by
    rw [hsrc₁]
    exact image_mono Metric.ball_subset_closedBall
  have hKΩ : K ⊆ e₁.source := by
    rw [hsrc₁]
    exact image_mono (Metric.closedBall_subset_ball hρ)
  -- the closed diagrams and the half-twist numbers of the two ends in general position
  obtain ⟨D₀, hD₀⟩ := exists_isShadowDiagram hp hr0.1.isCoreSystem hr0.2.1
  obtain ⟨D₁, hD₁⟩ := exists_isShadowDiagram hp hr1.1.isCoreSystem hr1.2.1
  obtain ⟨a₀, ha₀⟩ := hr0.exists_isHalfTwistNumber hp
  obtain ⟨a₁, ha₁⟩ := hr1.exists_isHalfTwistNumber hp
  obtain ⟨m, hm, hLE⟩ := IsGermFamily.localEq_of_local (T := T) (R := R) (A := A) hp hT hB hψ₁
    hG' hloc₁ hr0 hr1 hD₀ hD₁ ha₀ ha₁
  refine ⟨m, ?_, ?_⟩
  · -- the half-twist numbers
    have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, p (G u i (s, 0)) ∈ e₁.source →
        ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), G' u i (s', t) = G u i (s', t) := by
      intro u hu i s hs
      have hcont : ContinuousAt (fun q : ℝ × ℝ => p (G u i q)) (s, 0) :=
        ContinuousAt.comp (g := p) (hp.1.continuousAt ((hG.2 u hu).2.2.2.2 i s))
          ((hG.2 u hu).1 i).continuous.continuousAt
      have h2 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), G' u i q = G u i q := by
        filter_upwards [hcont.preimage_mem_nhds (e₁.open_source.mem_nhds hs)] with q hq
        exact hfix _ (hΩQ hq)
      exact h2.curry_nhds
    have hback : ∀ u i s, p (G' u i (s, 0)) ∈ K → p (G u i (s, 0)) ∈ K := by
      intro u i s h
      have h2 : G' u i (s, 0) = G u i (s, 0) := hfix' _ (hKQ h)
      rwa [h2] at h
    have hk₀' : IsHalfTwistNumberOver o p (G' 0) K k₀ :=
      hk₀.congr_of_eventually (fun i s h => hgerm 0 h01 i s (hKΩ h)) (hback 0)
    have hk₁' : IsHalfTwistNumberOver o p (G' 1) K k₁ :=
      hk₁.congr_of_eventually (fun i s h => hgerm 1 h11 i s (hKΩ h)) (hback 1)
    obtain ⟨b₀, c₀, hb₀, hc₀, rfl⟩ := ha₀.exists_add_compl K
    obtain ⟨b₁, c₁, hb₁, hc₁, rfl⟩ := ha₁.exists_add_compl K
    have e0 : b₀ = k₀ := hb₀.unique hk₀'
    have e1 : b₁ = k₁ := hb₁.unique hk₁'
    -- away from the disc the two ends are the same germs
    have hstat : ∀ i s, p (G' 0 i (s, 0)) ∈ Kᶜ →
        ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), G' 1 i (s', t) = G' 0 i (s', t) := by
      intro i s hs
      have hcont : ContinuousAt (fun s' : ℝ => p (G' 0 i (s', 0))) s :=
        ContinuousAt.comp (g := p) (hp.1.continuousAt (hr0.1.2.2.2.2 i s))
          (hr0.1.isCoreSystem.1 i).continuous.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hs)] with s' hs'
      rcases hloc' i s' with h | h
      · exact h 1 h11
      · exact absurd (h 0 h01) hs'
    have hcompl : ∀ i s, p (G' 1 i (s, 0)) ∈ Kᶜ → p (G' 0 i (s, 0)) ∈ Kᶜ := by
      intro i s hs
      rcases hloc' i s with h | h
      · rwa [(h 1 h11).self_of_nhds] at hs
      · exact absurd (h 1 h11) hs
    have e2 : c₁ = c₀ := hc₁.unique (hc₀.congr_of_eventually hstat hcompl)
    rw [← e0, ← e1]
    omega
  · -- the classes of the diagrams
    refine hLE.2 E₀ E₁ ?_ ?_ (hoff.mono (compl_subset_compl.2 hKΩ))
    · exact hD₀.agreeOn_of_isShadowDiagramOver hp (hG.2 0 h01).isCoreSystem hr0.1.isCoreSystem
        hr0.2.1 e₁.open_source (hΩQ.trans hQU) hE₀ (fun i s h => hfix _ (hΩQ h))
        (fun i s h => hfix' _ (hΩQ h))
    · exact hD₁.agreeOn_of_isShadowDiagramOver hp (hG.2 1 h11).isCoreSystem hr1.1.isCoreSystem
        hr1.2.1 e₁.open_source (hΩQ.trans hQU) hE₁ (fun i s h => hfix _ (hΩQ h))
        (fun i s h => hfix' _ (hΩQ h))

end Skein.Fibred
