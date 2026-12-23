/-
The image of the shadow diagram of a core system under a diffeomorphism of the surface which
carries a family of regular shadows.
-/
import Canon.Lemmas.Skein.Fibred.ShadowTrack
import Canon.Lemmas.Skein.Fibred.ShadowUnique

/-!
# Diffeomorphisms which carry regular shadows carry their diagrams

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface and `C v`
a smooth family of core systems of `M` with regular shadows whose double points are at the same
parameters at all times between `u₀` and `u₁`.  A diffeomorphism of the surface which maps the
shadow of every point of `C u₀` to the shadow of the corresponding point of `C u₁` maps a shadow
diagram of `C u₀` to a shadow diagram of `C u₁`
(`Skein.Fibred.IsShadowDiagram.isImage_of_family`).

Along the family the upper branch of a double point stays the upper one and the determinant of
the velocities of the two branches keeps its sign, because the difference of the heights and
the determinant are continuous in the time and do not vanish.  The diffeomorphism carries
corner coordinates of a double point of the time `u₁` back to corner coordinates of the time
`u₀`, in a chart composed with the diffeomorphism; corner coordinates for the same curves in two
charts have the same signs, so the marked pairs of corners correspond.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

variable {C : ℝ → Fin n → ℝ → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A continuous function without zeros on an interval has the same sign at its two ends. -/
theorem sign_eq_of_continuousOn_uIcc {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    (hne : ∀ v ∈ uIcc a b, g v ≠ 0) : SignType.sign (g b) = SignType.sign (g a) := by
  have key : ∀ f : ℝ → ℝ, ContinuousOn f (uIcc a b) → (∀ v ∈ uIcc a b, f v ≠ 0) → 0 < f a →
      0 < f b := by
    intro f hf hfne ha
    by_contra hb
    have h0 : (0 : ℝ) ∈ uIcc (f a) (f b) := by
      rw [uIcc_of_ge ((not_lt.1 hb).trans ha.le)]
      exact ⟨not_lt.1 hb, ha.le⟩
    obtain ⟨v, hv, hv0⟩ := intermediate_value_uIcc hf h0
    exact hfne v hv hv0
  rcases lt_trichotomy (g a) 0 with h | h | h
  · have h1 := key (fun v => -g v) hg.neg (fun v hv => neg_ne_zero.2 (hne v hv)) (neg_pos.2 h)
    rw [sign_neg h, sign_neg (neg_pos.1 h1)]
  · exact absurd h (hne a left_mem_uIcc)
  · rw [sign_pos h, sign_pos (key g hg hne h)]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The velocity at a fixed parameter of the shadows of a smooth family of curves, read in the
base chart of a fibre chart, depends continuously on the time, at the times at which the point
of this parameter lies in the interior of `M` and its shadow in the domain of the chart. -/
theorem IsFibreChart.continuousOn_deriv_shadow_family (hψ : IsFibreChart o p e ψ) {i : Fin n}
    (hCsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {S : Set ℝ} {s : ℝ}
    (hint : ∀ v ∈ S, I.IsInteriorPoint (C v i s)) (hsrc : ∀ v ∈ S, p (C v i s) ∈ e.source) :
    ContinuousOn (fun v => deriv (fun r => e (p (C v i r))) s) S := by
  have h1 : ∀ v ∈ S, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => e (p (C q.1 i q.2))) (v, s) := fun v hv =>
    hψ.contDiffAt_shadow_family hCsm (hint v hv) (hsrc v hv)
  have h2 : ContinuousOn
      (fun v : ℝ => fderiv ℝ (fun q : ℝ × ℝ => e (p (C q.1 i q.2))) (v, s) (0, 1)) S := by
    intro v hv
    have h3 : ContinuousAt (fderiv ℝ (fun q : ℝ × ℝ => e (p (C q.1 i q.2)))) (v, s) :=
      ((h1 v hv).fderiv_right (m := 0) (by simp)).continuousAt
    have h4 : ContinuousAt
        (fun v' : ℝ => fderiv ℝ (fun q : ℝ × ℝ => e (p (C q.1 i q.2))) (v', s)) v :=
      ContinuousAt.comp (f := fun v' : ℝ => (v', s)) h3 (by fun_prop)
    exact (h4.clm_apply continuousAt_const).continuousWithinAt
  exact h2.congr fun v hv => deriv_eq_fderiv_apply_snd ((h1 v hv).differentiableAt (by simp))

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **The order of the heights over a double point is kept in time.**  Let two different
parameter points of a smooth family of core systems have the same shadow at all times between
`u₀` and `u₁`, in the domain of the base chart of a fibre chart.  If the first point is the
upper one at the time `u₀`, it is the upper one at the time `u₁`. -/
theorem IsFibreChart.chartHeight_lt_of_family (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {u₀ u₁ : ℝ}
    (hcore : ∀ v ∈ uIcc u₀ u₁, IsCoreSystem I (C v)) {i j : Fin n} {s t : ℝ}
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k))
    (hsrc : ∀ v ∈ uIcc u₀ u₁, p (C v i s) ∈ e.source)
    (hsame : ∀ v ∈ uIcc u₀ u₁, p (C v i s) = p (C v j t))
    (hup : chartHeight ψ (C u₀ j t) < chartHeight ψ (C u₀ i s)) :
    chartHeight ψ (C u₁ j t) < chartHeight ψ (C u₁ i s) := by
  have hx : ∀ v ∈ uIcc u₀ u₁, C v i s ∈ range ψ := fun v hv =>
    hψ.mem_range _ ((hcore v hv).2.2.2.2 i s) (hsrc v hv)
  have hx' : ∀ v ∈ uIcc u₀ u₁, C v j t ∈ range ψ := fun v hv =>
    hψ.mem_range _ ((hcore v hv).2.2.2.2 j t) (hsame v hv ▸ hsrc v hv)
  -- the height of a point of the family is continuous in the time
  have hcont : ∀ (k : Fin n) (r : ℝ), (∀ v ∈ uIcc u₀ u₁, C v k r ∈ range ψ) →
      ContinuousOn (fun v => chartHeight ψ (C v k r)) (uIcc u₀ u₁) := by
    intro k r hr
    have h1 : ContinuousOn (fun v => fibreInv ψ (C v k r) 2) (uIcc u₀ u₁) := by
      intro v hv
      have h2 : ContinuousAt (fun y : ℝ × ℝ => fibreInv ψ (C y.1 k y.2)) (v, r) :=
        (hψ.contDiffAt_fibreInv_comp (hCsm k) (x := (v, r)) (hr v hv)).continuousAt
      have h3 : ContinuousAt (fun v' : ℝ => fibreInv ψ (C v' k r)) v :=
        ContinuousAt.comp (f := fun v' : ℝ => (v', r)) h2 (by fun_prop)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
        h3).continuousWithinAt
    exact h1.congr fun v hv => hψ.chartHeight_eq (hr v hv)
  have hg : ContinuousOn (fun v => chartHeight ψ (C v i s) - chartHeight ψ (C v j t))
      (uIcc u₀ u₁) := (hcont i s hx).sub (hcont j t hx')
  have hgne : ∀ v ∈ uIcc u₀ u₁, chartHeight ψ (C v i s) - chartHeight ψ (C v j t) ≠ 0 := by
    intro v hv
    refine sub_ne_zero.2 (hψ.chartHeight_ne (hx v hv) (hx' v hv) (hsame v hv) fun h => ?_)
    exact hne ((hcore v hv).2.2.2.1 i j s t h)
  have hsign := sign_eq_of_continuousOn_uIcc hg hgne
  rw [sign_pos (sub_pos.2 hup), sign_eq_one_iff] at hsign
  exact sub_pos.1 hsign

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **The sense of a double point is kept in time.**  Let two different parameter points of a
smooth family of core systems with regular shadows have the same shadow at all times between
`u₀` and `u₁`, in the domain of the base chart of a fibre chart.  Then the determinants of the
velocities of the two shadows at the times `u₀` and `u₁` have the same sign. -/
theorem IsFibreChart.sign_planeDet_family_eq (hψ : IsFibreChart o p e ψ)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {u₀ u₁ : ℝ}
    (hcore : ∀ v ∈ uIcc u₀ u₁, IsCoreSystem I (C v))
    (hreg : ∀ v ∈ uIcc u₀ u₁, IsRegularOver o p (C v) univ) {i j : Fin n} {s t : ℝ}
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k))
    (hsrc : ∀ v ∈ uIcc u₀ u₁, p (C v i s) ∈ e.source)
    (hsame : ∀ v ∈ uIcc u₀ u₁, p (C v i s) = p (C v j t)) :
    SignType.sign (planeDet (deriv (fun r => e (p (C u₁ i r))) s)
        (deriv (fun r => e (p (C u₁ j r))) t)) =
      SignType.sign (planeDet (deriv (fun r => e (p (C u₀ i r))) s)
        (deriv (fun r => e (p (C u₀ j r))) t)) := by
  have h1 : ContinuousOn (fun v => deriv (fun r => e (p (C v i r))) s) (uIcc u₀ u₁) :=
    hψ.continuousOn_deriv_shadow_family (hCsm i) (fun v hv => (hcore v hv).2.2.2.2 i s) hsrc
  have h2 : ContinuousOn (fun v => deriv (fun r => e (p (C v j r))) t) (uIcc u₀ u₁) :=
    hψ.continuousOn_deriv_shadow_family (hCsm j) (fun v hv => (hcore v hv).2.2.2.2 j t)
      fun v hv => hsame v hv ▸ hsrc v hv
  have h3 : ContinuousOn (fun v => planeDet (deriv (fun r => e (p (C v i r))) s)
      (deriv (fun r => e (p (C v j r))) t)) (uIcc u₀ u₁) :=
    continuous_planeDet.comp_continuousOn (h1.prodMk h2)
  exact sign_eq_of_continuousOn_uIcc h3 fun v hv =>
    planeDet_ne_zero_of_linearIndependent
      ((hreg v hv).2.1 e ψ hψ i j s t (mem_univ _) (hsrc v hv) (hsame v hv) hne)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Corner coordinates at the image of a point under a homeomorphism of the surface, pulled
back by the homeomorphism, are corner coordinates at the point for the same plane curves, read
in the pulled back chart. -/
theorem IsCrossingChart.comp_homeomorph
    {e κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} (φ : F ≃ₜ F) {y : F}
    (hκ : IsCrossingChart e γ₁ γ₂ s₁ s₂ (φ y) κ) :
    IsCrossingChart (φ.toOpenPartialHomeomorph ≫ₕ e) γ₁ γ₂ s₁ s₂ y
      (φ.toOpenPartialHomeomorph ≫ₕ κ) := by
  have hsrc : ∀ (κ' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (q : F),
      q ∈ (φ.toOpenPartialHomeomorph ≫ₕ κ').source ↔ φ q ∈ κ'.source := by
    intro κ' q
    simp
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  exact ⟨(hsrc κ y).2 hκ.mem_source, hκ.apply_self,
    fun q hq => (hsrc e q).2 (hκ.source_subset ((hsrc κ q).1 hq)),
    fun q hq => hκ.apply_eq (φ q) ((hsrc κ q).1 hq),
    r, hr, fun x h0 h1 q hq hx => huniq x h0 h1 (φ q) ((hsrc κ q).1 hq) hx⟩

/-- **The mark of a shadow diagram in corner coordinates.**  At a double point of a core system
with regular shadows whose first parameter point is the upper one in a fibre chart, there are
corner coordinates for the two branches read in the base chart, the upper branch first, such
that the marked pair of corners of a shadow diagram is the set on which the product of the two
coordinates has the sign of the determinant of the two velocities. -/
theorem IsShadowDiagram.exists_isCrossingChart_mark [IsManifold (𝓡∂ 2) ∞ F]
    (hp : IsSmoothlyFibred o p)
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) (hψ : IsFibreChart o p e ψ)
    {i j : Fin n} {s t : ℝ} (hij : p (c i s) = p (c j t)) (hs : p (c i s) ∈ e.source)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k))
    (hup : chartHeight ψ (c j t) < chartHeight ψ (c i s)) :
    ∃ κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsCrossingChart e (fun r => e (p (c i r))) (fun r => e (p (c j r))) s t (p (c i s)) κ ∧
      D.mark (p (c i s)) = ((fun q => 0 < κ q 0 * (planeDet (deriv (fun r => e (p (c i r))) s)
        (deriv (fun r => e (p (c j r))) t) * κ q 1) : F → Prop) :
          Filter.Germ (𝓝 (p (c i s))) Prop) := by
  have hs' : p (c j t) ∈ e.source := hij ▸ hs
  have hγ : e (p (c i s)) = (fun r => e (p (c j r))) t := by
    show e (p (c i s)) = e (p (c j t))
    rw [hij]
  obtain ⟨κ, hκ, -⟩ := exists_isCrossingChart (hp.2 e ψ hψ)
    (hψ.eventually_contDiffAt_comp_core hp.1 hc hs)
    (hψ.eventually_contDiffAt_comp_core hp.1 hc hs') hs hγ
    (planeDet_ne_zero_of_linearIndependent (hreg.2.1 e ψ hψ i j s t (mem_univ _) hs hij hne))
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ i j s t hij hs hne hup
  obtain ⟨η₁, hη₁, hgerm⟩ := hκ.exists_eventuallyEq
  refine ⟨κ, hκ, ?_⟩
  have hpos : 0 < min η₀ η₁ / 2 := half_pos (lt_min hη₀ hη₁)
  have hlt : min η₀ η₁ / 2 < min η₀ η₁ := half_lt_self (lt_min hη₀ hη₁)
  rw [hm _ ⟨hpos, hlt.trans_le (min_le_left _ _)⟩, germ_eq_iff]
  filter_upwards [hgerm _ hpos (hlt.le.trans (min_le_right _ _)) fun x => 0 < x 0 *
    (planeDet (deriv (fun r => e (p (c i r))) s) (deriv (fun r => e (p (c j r))) t) * x 1)]
    with q hq
  rw [mem_cornerSet_iff]
  exact Iff.of_eq hq

/-- **The diffeomorphism carries the mark at a double point.**  In the situation of
`IsShadowDiagram.isImage_of_family`, at a double point whose first parameter point is the upper
one at the time `u₀` in a fibre chart containing the double point at all times: if a set
represents the mark of the second diagram at the image of the double point, its preimage
represents the mark of the first diagram at the double point. -/
theorem IsShadowDiagram.mark_eq_preimage_of_family [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hp : IsSmoothlyFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {u₀ u₁ : ℝ}
    (hcore : ∀ v ∈ uIcc u₀ u₁, IsCoreSystem I (C v))
    (hreg : ∀ v ∈ uIcc u₀ u₁, IsRegularOver o p (C v) univ)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ i s, φ (p (C u₀ i s)) = p (C u₁ i s))
    {D₀ D₁ : SurfaceDiagram (∅ : Set F)} (hD₀ : IsShadowDiagram o p (C u₀) D₀)
    (hD₁ : IsShadowDiagram o p (C u₁) D₁) (hψ : IsFibreChart o p e ψ) {i j : Fin n} {s t : ℝ}
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k))
    (hsrc : ∀ v ∈ uIcc u₀ u₁, p (C v i s) ∈ e.source)
    (hsame : ∀ v ∈ uIcc u₀ u₁, p (C v i s) = p (C v j t))
    (hup : chartHeight ψ (C u₀ j t) < chartHeight ψ (C u₀ i s)) {y : F}
    (hy : p (C u₀ i s) = y) {N : Set F}
    (hN : D₁.mark (φ y) = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ y)) Prop)) :
    D₀.mark y = ((fun q => φ q ∈ N : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
  subst hy
  have h0 : u₀ ∈ uIcc u₀ u₁ := left_mem_uIcc
  have h1 : u₁ ∈ uIcc u₀ u₁ := right_mem_uIcc
  have hup₁ := hψ.chartHeight_lt_of_family hCsm hcore hne hsrc hsame hup
  have hsign := hψ.sign_planeDet_family_eq hCsm hcore hreg hne hsrc hsame
  obtain ⟨κ₀, hκ₀, hm₀⟩ := hD₀.exists_isCrossingChart_mark hp (hcore u₀ h0) (hreg u₀ h0) hψ
    (hsame u₀ h0) (hsrc u₀ h0) hne hup
  obtain ⟨κ₁, hκ₁, hm₁⟩ := hD₁.exists_isCrossingChart_mark hp (hcore u₁ h1) (hreg u₁ h1) hψ
    (hsame u₁ h1) (hsrc u₁ h1) hne hup₁
  rw [← hφ i s] at hκ₁ hm₁
  -- the corner coordinates of the time `u₁`, pulled back, are corner coordinates at `u₀`
  have hκ' := hκ₁.comp_homeomorph φ.toHomeomorph
  have hfi : (fun r => e (p (C u₁ i r))) =
      fun r => (φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e) (p (C u₀ i r)) :=
    funext fun r => by
      show e (p (C u₁ i r)) = e (φ (p (C u₀ i r)))
      rw [hφ]
  have hfj : (fun r => e (p (C u₁ j r))) =
      fun r => (φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e) (p (C u₀ j r)) :=
    funext fun r => by
      show e (p (C u₁ j r)) = e (φ (p (C u₀ j r)))
      rw [hφ]
  rw [hfi, hfj] at hκ'
  have hsg := IsCrossingChart.eventually_sign_eq (α := fun r => p (C u₀ i r))
    (β := fun r => p (C u₀ j r)) (hp.1.continuous_comp_core (hcore u₀ h0) i).continuousAt
    (hp.1.continuous_comp_core (hcore u₀ h0) j).continuousAt (hsame u₀ h0) hκ₀ hκ'
  have hN' := φ.continuous.continuousAt.eventually (germ_eq_iff.1 (hN.symm.trans hm₁))
  rw [hm₀, germ_eq_iff]
  filter_upwards [hsg, hN'] with q hq hqN
  rw [hqN]
  exact mul_mul_pos_iff_of_sign_eq (hq 0).symm (hq 1).symm hsign.symm

/-- **A diffeomorphism which carries regular shadows with frozen double points carries the
shadow diagram.**  Let `C v` be a smooth family of core systems with regular shadows, for the
times `v` between `u₀` and `u₁`, whose double points are at the same parameters at all these
times, each double point staying in the domain of one fibre chart.  If a diffeomorphism of the
surface maps the shadow of every point of `C u₀` to the shadow of the corresponding point of
`C u₁`, then it maps a shadow diagram of `C u₀` to a shadow diagram of `C u₁`. -/
theorem IsShadowDiagram.isImage_of_family [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hp : IsSmoothlyFibred o p)
    (hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) {u₀ u₁ : ℝ}
    (hcore : ∀ v ∈ uIcc u₀ u₁, IsCoreSystem I (C v))
    (hreg : ∀ v ∈ uIcc u₀ u₁, IsRegularOver o p (C v) univ)
    (hconst : ∀ v ∈ uIcc u₀ u₁, ∀ i j s t,
      p (C v i s) = p (C v j t) ↔ p (C u₀ i s) = p (C u₀ j t))
    (hchart : ∀ i j s t, IsDoublePoint p (C u₀) i j s t → ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧
      ∀ v ∈ uIcc u₀ u₁, p (C v i s) ∈ e₁.source)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (hφ : ∀ i s, φ (p (C u₀ i s)) = p (C u₁ i s))
    {D₀ D₁ : SurfaceDiagram (∅ : Set F)} (hD₀ : IsShadowDiagram o p (C u₀) D₀)
    (hD₁ : IsShadowDiagram o p (C u₁) D₁) : IsImage φ D₀ D₁ := by
  have h0 : u₀ ∈ uIcc u₀ u₁ := left_mem_uIcc
  have h1 : u₁ ∈ uIcc u₀ u₁ := right_mem_uIcc
  refine ⟨?_, fun y N hN => ?_⟩
  · rw [hD₀.1, hD₁.1]
    ext z
    constructor
    · rintro ⟨y, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, (hφ i s).symm⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨p (C u₀ i s), ⟨i, s, rfl⟩, hφ i s⟩
  by_cases hy : y ∈ crossingSet p (C u₀)
  · -- a double point
    obtain ⟨i, j, s, t, hi, hj, hne⟩ := hy
    have hij : p (C u₀ i s) = p (C u₀ j t) := hi.trans hj.symm
    obtain ⟨e₁, ψ₁, hψ₁, hsrc⟩ := hchart i j s t ⟨hij, hne⟩
    have hsame : ∀ v ∈ uIcc u₀ u₁, p (C v i s) = p (C v j t) := fun v hv =>
      (hconst v hv i j s t).2 hij
    have hne' : ¬ (j = i ∧ ∃ k : ℤ, s = t + k) := by
      rintro ⟨rfl, k, rfl⟩
      exact hne ⟨rfl, -k, by push_cast; ring⟩
    have hx : C u₀ i s ∈ range ψ₁ :=
      hψ₁.mem_range _ ((hcore u₀ h0).2.2.2.2 i s) (hsrc u₀ h0)
    have hx' : C u₀ j t ∈ range ψ₁ :=
      hψ₁.mem_range _ ((hcore u₀ h0).2.2.2.2 j t) (hij ▸ hsrc u₀ h0)
    have hxne : C u₀ i s ≠ C u₀ j t := fun h => hne ((hcore u₀ h0).2.2.2.1 i j s t h)
    rcases lt_or_gt_of_ne (hψ₁.chartHeight_ne hx hx' hij hxne) with hlt | hgt
    · exact hD₀.mark_eq_preimage_of_family hp hCsm hcore hreg φ hφ hD₁ hψ₁ hne'
        (fun v hv => hsame v hv ▸ hsrc v hv) (fun v hv => (hsame v hv).symm) hlt hj hN
    · exact hD₀.mark_eq_preimage_of_family hp hCsm hcore hreg φ hφ hD₁ hψ₁ hne hsrc hsame hgt
        hi hN
  · -- not a double point: nothing is marked
    have hy₁ : φ y ∉ crossingSet p (C u₁) := by
      rintro ⟨i, j, s, t, hi, hj, hne⟩
      exact hy ⟨i, j, s, t, φ.injective ((hφ i s).trans hi), φ.injective ((hφ j t).trans hj),
        hne⟩
    have hm₀ : D₀.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
      refine hD₀.mark_eq_of_isArcAt ?_
      rintro ⟨i, s, rfl⟩
      exact (hreg u₀ h0).isArcAt_shadow hp (hcore u₀ h0) hy
    have hm₁ : D₁.mark (φ y) = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 (φ y)) Prop) := by
      refine hD₁.mark_eq_of_isArcAt ?_
      rintro ⟨i, s, hs⟩
      rw [← hs] at hy₁ ⊢
      exact (hreg u₁ h1).isArcAt_shadow hp (hcore u₁ h1) hy₁
    rw [hm₀, germ_eq_iff]
    exact φ.continuous.continuousAt.eventually (germ_eq_iff.1 (hm₁.symm.trans hN))

end Skein.Fibred
