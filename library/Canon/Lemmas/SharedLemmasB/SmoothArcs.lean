/-
A path between boundary points that runs along smooth arcs of a surface can be made smooth.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowArc
import Canon.Lemmas.SurfaceDiagram.SmoothStrands

/-!
# Smooth parametrisations of arcs

A continuous path on a surface from one boundary point to another, which near each of its parameters
runs injectively along a smooth arc, and at its two ends along the end of a smooth arc that leaves
the boundary, need not be smooth, but a change of parameter makes it a smooth immersion which is
transverse to the boundary at its ends.  The path may cross itself.

## Main result

* `SharedLemmasB.exists_smooth_parametrisation`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SharedLemmasB

open Skein.SurfaceDiagram Skein.RelFibred

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K : Set F}
  {g : ℝ → F} {s : ℝ}

/-- The coordinate given by a chart of the half-plane, off the boundary. -/
private theorem isCoordinateAt_of_halfChart {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : IsSmoothChart (𝓡∂ 2) e) (hK : ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 1 = 0))
    (hg : ContinuousAt g s) (hs : g s ∈ e.source) (hgK : ∀ᶠ u in 𝓝 s, g u ∈ K)
    (h0 : 0 < (e (g s)).1 0) : IsCoordinateAt g (fun u => (e (g u)).1 0) s := by
  have hax : ∀ q ∈ e.source, q ∈ K → halfPoint ((e q).1 0) 0 = e q := fun q hq hqK => by
    refine Subtype.ext ?_
    rw [halfPoint_val, max_eq_left (e q).2]
    ext i
    fin_cases i
    exacts [rfl, ((hK q hq).1 hqK).symm]
  refine ⟨fun x => e.symm (halfPoint x 0), fun q => (e q).1 0, ?_, ?_, ?_⟩
  · have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : ℝ => (x, (0 : ℝ)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun x : ℝ => halfPoint x 0) ((e (g s)).1 0) :=
      ContMDiffAt.comp (f := fun x : ℝ => (x, (0 : ℝ))) ((e (g s)).1 0)
        (contMDiffAt_halfPoint (q := ((e (g s)).1 0, 0)) h0) h2.contMDiffAt
    refine ContMDiffAt.comp ((e (g s)).1 0) ?_ h1
    rw [hax _ hs hgK.self_of_nhds]
    exact he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  · have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q => (e q).1) (g s) :=
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).contMDiffAt.comp (g s)
        (he.1.contMDiffAt (e.open_source.mem_nhds hs))
    exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff
      |>.contMDiffAt.comp _ h1
  · filter_upwards [hgK, hg.preimage_mem_nhds (e.open_source.mem_nhds hs)] with u hu hu'
    exact ⟨by rw [hax _ hu' hu, e.left_inv hu'], rfl⟩

/-- Near its first point the path has a coordinate which increases with the parameter. -/
private theorem exists_end_window {O : Set ℝ} (hO : O ∈ 𝓝[≥] 0) (hg : ContinuousOn g O)
    (hi : InjOn g O) (hgK : MapsTo g O K) (h : IsEndAt K (g 0)) :
    ∃ (δ : ℝ) (e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)), 0 < δ ∧ δ ≤ 1 / 4 ∧
      Icc 0 δ ⊆ O ∧ IsSmoothChart (𝓡∂ 2) e ∧ (∀ q ∈ e.source, (q ∈ K ↔ (e q).1 1 = 0)) ∧
      (e (g 0)).1 0 = 0 ∧ (∀ u ∈ Icc 0 δ, g u ∈ e.source) ∧
      ContinuousOn (fun u => (e (g u)).1 0) (Icc 0 δ) ∧
      StrictMonoOn (fun u => (e (g u)).1 0) (Icc 0 δ) := by
  obtain ⟨e, he, h0e, he0, hK⟩ := isEndAt_iff.1 h
  obtain ⟨δ₀, hδ₀, hsub⟩ := (nhdsGE_basis (0 : ℝ)).mem_iff.1 (inter_mem hO
    (((hg 0 (mem_of_mem_nhdsWithin self_mem_Ici hO)).mono_of_mem_nhdsWithin hO)
      |>.preimage_mem_nhdsWithin (e.open_source.mem_nhds h0e)))
  set δ := min (δ₀ / 2) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hI : ∀ u ∈ Icc 0 δ, u ∈ O ∧ g u ∈ e.source := fun u hu =>
    hsub ⟨hu.1, by linarith [hu.2, min_le_left (δ₀ / 2) (1 / 4)]⟩
  have hs : ∀ u ∈ Icc 0 δ, g u ∈ e.source := fun u hu => (hI u hu).2
  have hval : (e (g 0)).1 0 = 0 := by rw [he0]; rfl
  have hc : ContinuousOn (fun u => (e (g u)).1 0) (Icc 0 δ) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (e.continuousOn.comp
        (hg.mono fun u hu => (hI u hu).1) hs))
  have hi' : InjOn (fun u => (e (g u)).1 0) (Icc 0 δ) := fun u hu v hv huv => by
    refine hi (hI u hu).1 (hI v hv).1 (e.injOn (hs u hu) (hs v hv) (Subtype.ext ?_))
    ext i
    fin_cases i
    exacts [huv, ((hK _ (hs u hu)).1 (hgK (hI u hu).1)).trans
      ((hK _ (hs v hv)).1 (hgK (hI v hv).1)).symm]
  refine ⟨δ, e, hδ0, min_le_right _ _, fun u hu => (hI u hu).1, he, hK, hval, hs, hc, ?_⟩
  refine (hc.strictMonoOn_of_injOn_Icc' hδ0.le hi').resolve_right fun hm => ?_
  have h1 := hm (left_mem_Icc.2 hδ0.le) (right_mem_Icc.2 hδ0.le) hδ0
  simp only [hval] at h1
  exact absurd (e (g δ)).2 (not_le.2 h1)

/-- At an end the arc is smooth and leaves the boundary transversally when its depth in a chart
of the half-plane is smooth with derivative different from zero. -/
private theorem contMDiffWithinAt_end {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : IsSmoothChart (𝓡∂ 2) e) (hK : ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 1 = 0)) {γ : ℝ → F}
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hγ : ContinuousWithinAt γ (Icc 0 1) x)
    (hγK : ∀ᶠ u in 𝓝[Icc 0 1] x, γ u ∈ K) (hs : γ x ∈ e.source) (h0 : (e (γ x)).1 0 = 0)
    {θ : ℝ → ℝ} (hθ : ContDiffAt ℝ ∞ θ x) (hθ' : deriv θ x ≠ 0)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ e.source → (e (γ u)).1 0 = θ u) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) x ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) x (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (γ x) := by
  have hsrc : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] x, u ∈ Icc (0 : ℝ) 1 ∧ γ u ∈ e.source ∧
      (e (γ u)).1 = (!₂[θ u, 0] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [eventually_mem_nhdsWithin,
      hγ.preimage_mem_nhdsWithin (e.open_source.mem_nhds hs), hγK] with u hu hus huK
    refine ⟨hu, hus, ?_⟩
    ext i
    fin_cases i
    exacts [h u hu hus, (hK _ hus).1 huK]
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u => e (γ u)) (Icc 0 1) x := by
    rw [Skein.HalfPlaneBand.contMDiffWithinAt_halfSpace_iff]
    have h2 : ContDiffAt ℝ ∞ (fun u => (!₂[θ u, 0] : EuclideanSpace ℝ (Fin 2))) x := by
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      exacts [hθ, contDiffAt_const]
    exact h2.contDiffWithinAt.congr_of_eventuallyEq
      (hsrc.mono fun u hu => hu.2.2) (hsrc.self_of_nhdsWithin hx).2.2
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) x :=
    ((he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))).comp_contMDiffWithinAt x
      h1).congr_of_eventuallyEq (hsrc.mono fun u hu => (e.left_inv hu.2.1).symm)
        (e.left_inv hs).symm
  refine ⟨h2, mfderivWithin_notMem_boundaryTangentSpace_of_chart he hx
    (h2.mdifferentiableWithinAt (by simp)) (hθ.differentiableAt (by simp)).hasDerivAt hθ'
    ((h x hx hs).symm.trans h0) (hsrc.mono fun u hu => ?_)⟩
  have h3 : 0 ≤ θ u := h u hu.1 hu.2.1 ▸ (e (γ u)).2
  have h4 : halfPoint (θ u) 0 = e (γ u) := Subtype.ext (by
    rw [halfPoint_val, max_eq_left h3, hu.2.2])
  exact ⟨h3, h4 ▸ e.map_source hu.2.1, by rw [h4, e.left_inv hu.2.1]⟩

/-- **A path that runs along smooth arcs can be made smooth.**  Let `g` be a continuous path on
`[0, 1]` in the surface which near each of its parameters is injective and runs in a set that near
the point `g t` is a smooth arc, for `0 < t < 1`, and a smooth end of an arc on the boundary, for
`t = 0` and `t = 1`.  After an increasing change of parameter the path is smooth, with nowhere
vanishing velocity, and transverse to the boundary at both ends. -/
theorem exists_smooth_parametrisation (hg : ContinuousOn g (Icc 0 1))
    (harc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ K, IsArcAt K (g t) ∧ ∃ O ∈ 𝓝 t, InjOn g O ∧ MapsTo g O K)
    (h0 : ∃ K, IsEndAt K (g 0) ∧ ∃ O ∈ 𝓝[≥] (0 : ℝ), InjOn g O ∧ MapsTo g O K)
    (h1 : ∃ K, IsEndAt K (g 1) ∧ ∃ O ∈ 𝓝[≤] (1 : ℝ), InjOn g O ∧ MapsTo g O K) :
    ∃ τ : ℝ ≃ₜ ℝ, StrictMono τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) (Icc 0 1) t ≠ 0) ∧
      ∀ e ∈ ({0, 1} : Set ℝ),
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) (Icc 0 1) e (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2) (g (τ e)) := by
  -- coordinates near the points inside
  have hwindow : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      Icc (t - δ) (t + δ) ⊆ Ioo 0 1 ∧ ContinuousOn r (Icc (t - δ) (t + δ)) ∧
      StrictMonoOn r (Icc (t - δ) (t + δ)) ∧
      ∀ s ∈ Ioo (t - δ) (t + δ), IsCoordinateAt g r s := fun t ht => by
    obtain ⟨K, hK, O, hO, hi, hm⟩ := harc t ht
    obtain ⟨δ, r, h2, h3, h4, h5⟩ := exists_window (inter_mem hO (Ioo_mem_nhds ht.1 ht.2))
      (hg.mono fun u hu => Ioo_subset_Icc_self hu.2) (hi.mono inter_subset_left)
      (hm.mono_left inter_subset_left) hK
    exact ⟨δ, r, h2, h3, h4.trans inter_subset_right, h5⟩
  choose! δ' r' hδ' hδ4' hsub' hc' hm' hr' using hwindow
  -- coordinates near the two ends
  obtain ⟨K₀, hK₀', O₀, hO₀, hi₀, hm₀⟩ := h0
  obtain ⟨δ₀, e₀, hδ₀, hδ₀4, hδO₀, he₀, hK₀, ha0, ha, hac, ham⟩ :=
    exists_end_window (O := O₀ ∩ Icc 0 1) (inter_mem hO₀ (Icc_mem_nhdsGE zero_lt_one))
      (hg.mono inter_subset_right) (hi₀.mono inter_subset_left)
      (hm₀.mono_left inter_subset_left) hK₀'
  obtain ⟨K₁, hK₁', O₁, hO₁, hi₁, hm₁⟩ := h1
  obtain ⟨δ₁, e₁, hδ₁, hδ₁4, hδO₁, he₁, hK₁, hb0, hb, hbc, hbm⟩ :=
    exists_end_window (g := fun u => g (1 - u)) (O := (1 - ·) ⁻¹' (O₁ ∩ Icc 0 1)) (K := K₁)
      (by
        have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝[≥] 0) (𝓝[≤] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).mono_left
              nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun u hu => by simpa using hu)
        exact h2 (inter_mem hO₁ (Icc_mem_nhdsLE zero_lt_one)))
      (hg.comp (by fun_prop) fun u hu => hu.2)
      (fun u hu v hv huv => by linarith [hi₁ hu.1 hv.1 huv])
      (fun u hu => hm₁ hu.1) (by simpa using hK₁')
  set a : ℝ → ℝ := fun u => (e₀ (g u)).1 0
  set b : ℝ → ℝ := fun u => (e₁ (g (1 - u))).1 0
  obtain ⟨η, hη, hη₀, hη₁⟩ : ∃ η, 0 < η ∧ η ≤ δ₀ ∧ η ≤ δ₁ :=
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, min_le_right _ _⟩
  -- the two ends together: the path is closed up
  set ρ : ℝ → ℝ := fun u => a (max u 0) - b (max (-u) 0)
  have hρa : ∀ u, 0 ≤ u → ρ u = a u := fun u hu => by
    simp only [ρ, max_eq_left hu, max_eq_right (neg_nonpos.2 hu)]
    rw [show b 0 = 0 from hb0, sub_zero]
  have hρb : ∀ u, u ≤ 0 → ρ u = -b (-u) := fun u hu => by
    simp only [ρ, max_eq_right hu, max_eq_left (neg_nonneg.2 hu)]
    rw [show a 0 = 0 from ha0, zero_sub]
  have hpos : ∀ u ∈ Icc (-η) η, max u 0 ∈ Icc 0 δ₀ := fun u hu =>
    ⟨le_max_right _ _, max_le (hu.2.trans hη₀) hδ₀.le⟩
  have hneg : ∀ u ∈ Icc (-η) η, max (-u) 0 ∈ Icc 0 δ₁ := fun u hu =>
    ⟨le_max_right _ _, max_le ((neg_le.1 hu.1).trans hη₁) hδ₁.le⟩
  have hρc : ContinuousOn ρ (Icc (-η) η) :=
    (hac.comp (by fun_prop) hpos).sub (hbc.comp (by fun_prop) hneg)
  have hρm : StrictMonoOn ρ (Icc (-η) η) := fun u hu v hv huv => by
    have h2 := ham.monotoneOn (hpos u hu) (hpos v hv) (max_le_max huv.le le_rfl)
    have h3 := hbm.monotoneOn (hneg v hv) (hneg u hu) (max_le_max (neg_le_neg huv.le) le_rfl)
    have h4 : a (max u 0) < a (max v 0) ∨ b (max (-v) 0) < b (max (-u) 0) := by
      rcases lt_or_ge 0 v with h | h
      · exact Or.inl (ham (hpos u hu) (hpos v hv) (by
          rw [max_eq_left h.le]
          exact max_lt huv h))
      · exact Or.inr (hbm (hneg v hv) (hneg u hu) (by
          rw [max_eq_left (neg_nonneg.2 h), max_eq_left (neg_nonneg.2 (huv.le.trans h))]
          exact neg_lt_neg huv))
    simp only [ρ]
    rcases h4 with h4 | h4 <;> linarith
  -- the coordinates of the closed path
  set H : ℝ → F := fun u => g (Int.fract u)
  have hHper : ∀ (u : ℝ) (m : ℤ), H (u + m) = H u := fun u m => by
    simp only [H, Int.fract_add_intCast]
  have hH : ∀ u ∈ Ioo (0 : ℝ) 1, g =ᶠ[𝓝 u] H := fun u hu => by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    simp only [H, Int.fract_eq_self.2 ⟨hv.1.le, hv.2⟩]
  have hcont : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt g u := fun u hu =>
    hg.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hbs : ∀ s, b (-s) = (e₁ (g (s + 1))).1 0 := fun s => by
    simp only [b, sub_neg_eq_add, add_comm]
  have hρcoord : ∀ s ∈ Ioo (-η) η, s ≠ 0 → IsCoordinateAt H ρ s := fun s hs hs0 => by
    rcases hs0.lt_or_gt with h | h
    · have hs1 : s + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      have hs2 : -s ∈ Icc 0 δ₁ := ⟨by linarith, by linarith [hs.1]⟩
      have h2 := (isCoordinateAt_of_halfChart he₁ hK₁ (hcont _ hs1) (by
        have := hb _ hs2
        rwa [sub_neg_eq_add, add_comm] at this) (by
        filter_upwards [Ioo_mem_nhds (show 1 - δ₁ < s + 1 by linarith [hs.1]) hs1.2] with u hu
        have h2 := hδO₁ (show 1 - u ∈ Icc 0 δ₁ from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        simpa using hm₁ h2.1) (by
        rw [← hbs, ← show b 0 = 0 from hb0]
        exact hbm (left_mem_Icc.2 hδ₁.le) hs2 (by linarith))).neg.comp
          (σ := fun u => u + 1) (x := s) (by fun_prop) rfl
      refine h2.congr ?_ ?_
      · filter_upwards [(continuous_add_const (1 : ℝ)).tendsto s |>.eventually (hH _ hs1)] with u hu
        rw [hu]
        exact_mod_cast hHper u 1
      · filter_upwards [Iio_mem_nhds h] with u hu
        rw [hρb u (le_of_lt hu), hbs]
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨h, by linarith [hs.2]⟩
      have hs2 : s ∈ Icc 0 δ₀ := ⟨h.le, by linarith [hs.2]⟩
      refine (isCoordinateAt_of_halfChart he₀ hK₀ (hcont _ hs1) (ha _ hs2)
        (mem_of_superset (Icc_mem_nhds h (hs.2.trans_le hη₀)) fun u hu => hm₀ (hδO₀ hu).1)
        (ha0.symm.trans_lt (ham (left_mem_Icc.2 hδ₀.le) hs2 h))).congr (hH _ hs1) ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact (hρa u (le_of_lt hu)).symm
  -- the windows
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ : ℝ → ℝ, δ 0 = η ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t = δ' t :=
    ⟨Function.update δ' 0 η, Function.update_self _ _ _,
      fun t ht => Function.update_of_ne ht.1.ne' _ _⟩
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ → ℝ → ℝ, r 0 = ρ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, r t = r' t :=
    ⟨Function.update r' 0 ρ, Function.update_self _ _ _,
      fun t ht => Function.update_of_ne ht.1.ne' _ _⟩
  have hcase : ∀ t ∈ Ico (0 : ℝ) 1, t = 0 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ht.1.eq_or_lt.imp Eq.symm fun h => ⟨h, ht.2⟩
  have hwin : ∀ t ∈ Ioo (0 : ℝ) 1, Icc (t - δ t) (t + δ t) ⊆ Ioo 0 1 := fun t ht => by
    rw [hδ1 t ht]
    exact hsub' t ht
  have hwin0 : Icc (0 - δ 0) (0 + δ 0) = Icc (-η) η := by rw [hδ0, zero_sub, zero_add]
  have hint : ∀ t ∈ Ico (0 : ℝ) 1, ∀ m : ℤ, (m : ℝ) ∈ Ioo (t - δ t) (t + δ t) →
      t = 0 ∧ m = 0 := fun t ht m hm => by
    rcases hcase t ht with rfl | ht'
    · rw [hδ0] at hm
      have h2 : (-1 : ℝ) < m := by linarith [hm.1]
      have h3 : (m : ℝ) < 1 := by linarith [hm.2]
      have h2' : -1 < m := by exact_mod_cast h2
      have h3' : m < 1 := by exact_mod_cast h3
      exact ⟨rfl, by omega⟩
    · obtain ⟨h2, h3⟩ := hwin t ht' (Ioo_subset_Icc_self hm)
      have h2' : 0 < m := by exact_mod_cast h2
      have h3' : m < 1 := by exact_mod_cast h3
      omega
  have hcoord : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ioo (t - δ t) (t + δ t), s ≠ 0 →
      IsCoordinateAt H (r t) s := fun t ht s hs hs0 => by
    rcases hcase t ht with rfl | ht'
    · rw [hr0]
      rw [hδ0, zero_sub, zero_add] at hs
      exact hρcoord s hs hs0
    · have h2 := hwin t ht' (Ioo_subset_Icc_self hs)
      rw [hδ1 t ht'] at hs
      rw [hr1 t ht']
      exact (hr' t ht' s hs).congr (hH s h2) EventuallyEq.rfl
  obtain ⟨τ, hτ, hτ0, hτper, hτr⟩ := Real.exists_periodic_reparam r δ (fun t ht => by
      rcases hcase t ht with rfl | ht'
      · exact hδ0 ▸ ⟨hη, hη₀.trans hδ₀4⟩
      · exact hδ1 t ht' ▸ ⟨hδ' t ht', hδ4' t ht'⟩) (fun t ht => by
      rcases hcase t ht with rfl | ht'
      · rwa [hr0, hwin0]
      · rw [hr1 t ht', hδ1 t ht']
        exact hc' t ht') (fun t ht => by
      rcases hcase t ht with rfl | ht'
      · rwa [hr0, hwin0]
      · rw [hr1 t ht', hδ1 t ht']
        exact hm' t ht') (fun t ht t' ht' s hs m hsm => by
      by_cases hs0 : s = 0
      · subst hs0
        obtain ⟨rfl, -⟩ := hint t ht 0 (by simpa using hs)
        rw [zero_add] at hsm
        obtain ⟨rfl, rfl⟩ := hint t' ht' m hsm
        exact ⟨id, contDiffAt_id, by simp⟩
      · have h2 : s + m ≠ 0 := fun h => by
          have h3 : s = ((-m : ℤ) : ℝ) := by
            push_cast
            linarith
          obtain ⟨-, h4⟩ := hint t ht (-m) (h3 ▸ hs)
          rw [h4, Int.cast_zero] at h3
          exact hs0 h3
        refine (hcoord t ht s hs hs0).exists_transition
          (((hcoord t' ht' _ hsm h2).comp (σ := fun u => u + m) (x := s) (by fun_prop) rfl).congr
            (Eventually.of_forall fun u => hHper u m) EventuallyEq.rfl))
  have hτ1 : τ 1 = 1 := by simpa [hτ0] using hτper 0 1
  have hτI : ∀ x ∈ Icc (0 : ℝ) 1, τ x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hτ0 ▸ hτ.monotone hx.1, hτ1 ▸ hτ.monotone hx.2⟩
  have hγc : ContinuousOn (fun t => g (τ t)) (Icc 0 1) := hg.comp τ.continuous.continuousOn hτI
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the points inside
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) x ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) (Icc 0 1) x ≠ 0 := fun x hx => by
    obtain ⟨t, ht, k, hk, hsm, hd⟩ := hτr x
    have hx' : τ x ∈ Ioo (0 : ℝ) 1 := ⟨hτ0 ▸ hτ hx.1, hτ1 ▸ hτ hx.2⟩
    have h2 : τ x + k ≠ 0 := fun h => by
      have h3 : (0 : ℝ) < (-k : ℤ) := by
        push_cast
        linarith [hx'.1]
      have h4 : ((-k : ℤ) : ℝ) < 1 := by
        push_cast
        linarith [hx'.2]
      have h3' : 0 < -k := by exact_mod_cast h3
      have h4' : -k < 1 := by exact_mod_cast h4
      omega
    refine (((hcoord t ht _ hk h2).comp (σ := fun y => τ y + k) (x := x) (by fun_prop) rfl).congr
      (g' := fun y => g (τ y)) ?_ EventuallyEq.rfl).contMDiffAt hsm hd.ne'
        (uniqueDiffOn_Icc zero_lt_one x (Ioo_subset_Icc_self hx))
    filter_upwards [(τ.continuous.tendsto x).eventually (hH _ hx')] with y hy
    rw [hHper, hy]
  -- the first end
  have hfirst : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) (Icc 0 1) 0 ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) (Icc 0 1) 0 (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (g (τ 0)) := by
    obtain ⟨t, ht, k, hk, hsm, hd⟩ := hτr 0
    rw [hτ0, zero_add] at hk
    obtain ⟨rfl, rfl⟩ := hint t ht k hk
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] 0, g (τ u) ∈ K₀ := by
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((τ.continuous.tendsto 0).eventually (Iio_mem_nhds (hτ0.trans_lt hδ₀)))] with u hu hu'
      exact hm₀ (hδO₀ ⟨(hτI u hu).1, le_of_lt hu'⟩).1
    refine contMDiffWithinAt_end he₀ hK₀ h00 (hγc 0 h00) hev
      (hτ0.symm ▸ ha 0 (left_mem_Icc.2 hδ₀.le)) (hτ0.symm ▸ ha0) hsm hd.ne' fun u hu _ => ?_
    rw [hr0, Int.cast_zero, add_zero]
    exact (hρa _ (hτI u hu).1).symm
  -- the second end
  have hsecond : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => g (τ t)) (Icc 0 1) 1 ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => g (τ t)) (Icc 0 1) 1 (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (g (τ 1)) := by
    obtain ⟨t, ht, k, hk, hsm, hd⟩ := hτr 1
    obtain ⟨rfl, hk0⟩ := hint t ht (1 + k) (by
      push_cast
      rwa [hτ1] at hk)
    obtain rfl : k = -1 := by omega
    have hg1 : g (τ 1) ∈ e₁.source := by
      have := hb 0 (left_mem_Icc.2 hδ₁.le)
      rwa [sub_zero, ← hτ1] at this
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] 1, g (τ u) ∈ K₁ := by
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((τ.continuous.tendsto 1).eventually
          (Ioi_mem_nhds (show 1 - δ₁ < τ 1 by linarith)))] with u hu hu'
      have h2 := hδO₁ (show 1 - τ u ∈ Icc 0 δ₁ from
        ⟨by linarith [(hτI u hu).2], by linarith⟩)
      simpa using hm₁ h2.1
    refine contMDiffWithinAt_end he₁ hK₁ h11 (hγc 1 h11) hev hg1 ?_ hsm.neg ?_ fun u hu _ => ?_
    · have := hb0
      rwa [sub_zero, ← hτ1] at this
    · rw [deriv.fun_neg]
      exact neg_ne_zero.2 hd.ne'
    · have h2 : τ u + ((-1 : ℤ) : ℝ) ≤ 0 := by
        push_cast
        linarith [(hτI u hu).2]
      rw [hr0, hρb _ h2, neg_neg, hbs]
      simp
  refine ⟨τ, hτ, hτ0, hτ1, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rcases hx.1.eq_or_lt with rfl | h
    · exact hfirst.1
    · rcases hx.2.eq_or_lt with rfl | h'
      · exact hsecond.1
      · exact (hin x ⟨h, h'⟩).1.contMDiffWithinAt
  · rcases hx.1.eq_or_lt with rfl | h
    · exact fun h => hfirst.2 (by rw [h]; exact zero_mem _)
    · rcases hx.2.eq_or_lt with rfl | h'
      · exact fun h => hsecond.2 (by rw [h]; exact zero_mem _)
      · exact (hin x ⟨h, h'⟩).2
  · rintro e (rfl | rfl)
    exacts [hfirst.2, hsecond.2]

end SharedLemmasB
