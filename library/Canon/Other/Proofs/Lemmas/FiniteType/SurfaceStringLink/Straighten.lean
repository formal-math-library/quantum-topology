import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Blend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# String links made straight at the bottom

Close to height zero every arc stays in a coordinate disc about its point and rises. Pulling the
shadow to the point and the height to the parameter there, uniformly for a family over a compact
interval of times, gives a path of families that ends with arcs straight near the bottom.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}

/-- A smooth one-parameter family of string links on the points `x`. -/
structure IsLinkFamily (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) [IsManifold I ∞ S]
    (x : Fin n → S) (Ψ : Fin n → ℝ × ℝ → S × unitInterval) : Prop where
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞ (Ψ i) (univ ×ˢ Icc 0 1)
  link : ∀ u, IsProperLinkFamily (surfaceCylinderModel I) (fun i : Fin 0 => i.elim0)
    fun i t => Ψ i (u, t)
  start : ∀ i u, Ψ i (u, 0) = (x i, 0)
  finish : ∀ i u, Ψ i (u, 1) = (x i, 1)

namespace IsLinkFamily

variable {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}

/-- Each member of a family has a profile. -/
lemma profile (hΨ : IsLinkFamily I x Ψ) (hx : ∀ i, I.IsInteriorPoint (x i)) (u : ℝ) :
    IsProfile I x (fun i t => (Ψ i (u, t)).1) fun i t => ((Ψ i (u, t)).2 : ℝ) :=
  isProfile_of_isProperLinkFamily hx (hΨ.link u) (fun i => hΨ.start i u) fun i => hΨ.finish i u

/-- The rate of the height of a family along the arcs. -/
lemma exists_rate (hΨ : IsLinkFamily I x Ψ) (i : Fin n) :
    ∃ D : ℝ × ℝ → ℝ, ContinuousOn D (univ ×ˢ Icc 0 1) ∧ ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t => ((Ψ i (u, t)).2 : ℝ)) (Icc 0 1) t = D (u, t) := by
  set g := fun q : ℝ × ℝ => ((Ψ i q).2 : ℝ)
  set A : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hg : ContDiffOn ℝ ∞ g A := (contMDiffOn_cylinder_iff.1 (hΨ.smooth i)).2
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  refine ⟨fun q => fderivWithin ℝ g A q (0, 1),
    (hg.continuousOn_fderivWithin hA (by simp)).clm_apply continuousOn_const, fun u t ht => ?_⟩
  have h2 : HasDerivWithinAt (fun t : ℝ => (u, t)) (0, 1) (Icc 0 1) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) u).prodMk (hasDerivWithinAt_id t _)
  exact (((hg.differentiableOn (by simp) (u, t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
    ).comp_hasDerivWithinAt t h2 fun y hy => ⟨mem_univ _, hy⟩).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)

end IsLinkFamily

/-- The arcs of a family near height zero: uniformly in the time, the height rises at a positive
rate, the shadow stays in a disc of a chart about the end point, the discs of different points
are disjoint, and the arcs are lower than all their later parts. -/
theorem exists_bottom_bounds {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}
    (hΨ : IsLinkFamily I x Ψ)
    (hK : ∀ u, ∃ v ∈ Icc (0 : ℝ) 1, ∀ i t, Ψ i (u, t) = Ψ i (v, t))
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (c r : Fin n → ℝ) (ε₀ ε : ℝ), 0 < ε ∧ ε < ε₀ ∧ ε₀ < 1 / 2 ∧ ε₀ ≤ ρ ∧ (∀ i, 0 < c i) ∧
      (∀ i, 0 < r i) ∧
      (∀ i, Metric.ball (extChartAt I (x i) (x i)) (r i) ⊆ (extChartAt I (x i)).target ∧
        ∀ y ∈ Metric.ball (extChartAt I (x i) (x i)) (r i),
          I.IsInteriorPoint ((extChartAt I (x i)).symm y)) ∧
      (∀ i j, i ≠ j → Disjoint
        ((extChartAt I (x i)).symm '' Metric.ball (extChartAt I (x i) (x i)) (r i))
        ((extChartAt I (x j)).symm '' Metric.ball (extChartAt I (x j) (x j)) (r j))) ∧
      (∀ i u, ∀ s ∈ Icc (0 : ℝ) ε₀,
        c i ≤ derivWithin (fun t => ((Ψ i (u, t)).2 : ℝ)) (Icc 0 1) s ∧
        (Ψ i (u, s)).1 ∈ (extChartAt I (x i)).source ∧
        extChartAt I (x i) (Ψ i (u, s)).1 ∈ Metric.ball (extChartAt I (x i) (x i)) (r i)) ∧
      ∀ i j u, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc ε₀ 1,
        ((Ψ i (u, s)).2 : ℝ) < (Ψ j (u, t)).2 := by
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range x).t2_separation
  have hr : ∀ i, ∃ r > (0 : ℝ),
      (Metric.ball (extChartAt I (x i) (x i)) r ⊆ (extChartAt I (x i)).target ∧
        ∀ y ∈ Metric.ball (extChartAt I (x i) (x i)) r,
          I.IsInteriorPoint ((extChartAt I (x i)).symm y)) ∧
      (extChartAt I (x i)).symm '' Metric.ball (extChartAt I (x i) (x i)) r ⊆ U (x i) := fun i => by
    set e := extChartAt I (x i)
    have hint : interior (range I) ∈ 𝓝 (e (x i)) := isOpen_interior.mem_nhds (hx i)
    have ht : e.target ∈ 𝓝 (e (x i)) := by
      have := extChartAt_target_mem_nhdsWithin (I := I) (x i)
      rwa [nhdsWithin_eq_nhds.2 (mem_of_superset hint interior_subset)] at this
    have hs : e.symm ⁻¹' (U (x i) ∩ I.interior S) ∈ 𝓝 (e (x i)) := by
      refine (continuousAt_extChartAt_symm (x i)).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact ((hU (x i)).2.inter (I.isOpen_interior (n := ∞) (by simp))).mem_nhds
        ⟨(hU (x i)).1, hx i⟩
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hs)
    exact ⟨r, hr0, ⟨fun y hy => (hr hy).1, fun y hy => (hr hy).2.2⟩,
      image_subset_iff.2 fun y hy => (hr hy).2.1⟩
  choose r hr0 hrt hrU using hr
  choose D hD hD' using hΨ.exists_rate
  have hDpos : ∀ i, ∀ u, 0 < D i (u, 0) := fun i u => by
    rw [← hD' i u 0 (by simp)]
    exact (hΨ.profile hx u).height_deriv_zero_pos i
  have hc : ∀ i, ∃ c > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, c < D i (u, 0) := fun i => by
    have hcont : ContinuousOn (fun u => D i (u, 0)) (Icc (0 : ℝ) 1) :=
      (hD i).comp (continuousOn_id.prodMk continuousOn_const) fun u _ => ⟨mem_univ _, by simp⟩
    obtain ⟨u₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
    exact ⟨D i (u₀, 0) / 2, by linarith [hDpos i u₀],
      fun u hu => by linarith [isMinOn_iff.1 hmin u hu, hDpos i u₀]⟩
  choose c hc0 hc using hc
  have hA : ∀ {u : ℝ}, (u, (0 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := fun {u} =>
    ⟨mem_univ _, by simp⟩
  -- near height zero the rate and the shadow are controlled
  have hnear : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 →
      c i < D i (u, s) ∧ (Ψ i (u, s)).1 ∈ (extChartAt I (x i)).source ∧
        extChartAt I (x i) (Ψ i (u, s)).1 ∈
          Metric.ball (extChartAt I (x i) (x i)) (r i) := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hsw : Tendsto (fun z : ℝ × ℝ => (z.2, z.1)) (𝓝 ((0 : ℝ), u)) (𝓝 (u, 0)) :=
      (continuous_snd.prodMk continuous_fst).tendsto _
    have hp : ContinuousWithinAt (fun q => (Ψ i q).1) (univ ×ˢ Icc 0 1) (u, 0) :=
      (contMDiffOn_cylinder_iff.1 (hΨ.smooth i)).1.continuousOn _ hA
    have hV : (extChartAt I (x i)).source ∩ extChartAt I (x i) ⁻¹'
        Metric.ball (extChartAt I (x i) (x i)) (r i) ∈ 𝓝 (Ψ i (u, 0)).1 := by
      rw [hΨ.start]
      exact inter_mem (extChartAt_source_mem_nhds _)
        ((continuousAt_extChartAt _).preimage_mem_nhds (Metric.ball_mem_nhds _ (hr0 i)))
    have h1 : ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 1] (u, 0), c i < D i q :=
      ((hD i) _ hA).eventually (lt_mem_nhds (hc i u hu))
    have h2 := h1.and (hp.eventually hV)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [hsw.eventually h2] with z hz hs
    obtain ⟨a, b, b'⟩ := hz ⟨mem_univ _, hs⟩
    exact ⟨a, b, b'⟩
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hnear)
  set ε₀ := min (min (d / 2) (1 / 4)) ρ
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by linarith) (by norm_num)) hρ
  have hε₀d : ∀ s ∈ Icc (0 : ℝ) ε₀, dist s 0 < d ∧ s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    have := hs.2.trans ((min_le_left _ _).trans (min_le_left (d / 2) (1 / 4)))
    have := hs.2.trans ((min_le_left _ _).trans (min_le_right (d / 2) (1 / 4)))
    refine ⟨?_, hs.1, by linarith⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith
  -- the bottom is lower than the rest
  have hlow : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc ε₀ 1, q.2 ∈ Icc (0 : ℝ) 1 →
      s ∈ Icc (0 : ℝ) 1 → ∀ i j, ((Ψ i (q.1, s)).2 : ℝ) < (Ψ j q).2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := hq
    have hqI : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hε₀.le.trans hq2.1, hq2.2⟩
    have hpos : ∀ j, 0 < ((Ψ j q).2 : ℝ) := fun j => by
      rcases eq_or_lt_of_le hq2.2 with h | h
      · rw [← Prod.mk.eta (p := q), h, hΨ.finish]; simp
      · exact ((hΨ.profile hx q.1).height_mem j q.2 ⟨hε₀.trans_le hq2.1, h⟩).1
    have hh : ∀ i, ContinuousOn (fun q => ((Ψ i q).2 : ℝ)) (univ ×ˢ Icc 0 1) := fun i =>
      (contMDiffOn_cylinder_iff.1 (hΨ.smooth i)).2.continuousOn
    have ha : ∀ i j, ∀ᶠ z in 𝓝[{z : ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2 ∈ Icc (0 : ℝ) 1}]
        ((0 : ℝ), q), ((Ψ i (z.2.1, z.1)).2 : ℝ) < (Ψ j z.2).2 := fun i j => by
      have c1 : ContinuousWithinAt (fun z : ℝ × ℝ × ℝ =>
          ((Ψ j z.2).2 : ℝ) - (Ψ i (z.2.1, z.1)).2)
          {z : ℝ × ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2.2 ∈ Icc (0 : ℝ) 1} ((0 : ℝ), q) :=
        (((hh j).comp continuous_snd.continuousOn fun z hz => ⟨mem_univ _, hz.2⟩).sub
          ((hh i).comp (f := fun z : ℝ × ℝ × ℝ => (z.2.1, z.1))
            ((continuous_snd.fst).prodMk continuous_fst).continuousOn
            fun z hz => ⟨mem_univ _, hz.1⟩)) _ ⟨by simp, hqI⟩
      have h0 : 0 < ((Ψ j q).2 : ℝ) - (Ψ i (q.1, 0)).2 := by simpa [hΨ.start] using hpos j
      filter_upwards [c1.eventually (lt_mem_nhds h0)] with z hz using sub_pos.1 hz
    have hb := eventually_all.2 fun i => eventually_all.2 fun j => ha i j
    rw [eventually_nhdsWithin_iff] at hb
    filter_upwards [hb] with z hz hz2 hs i j
    exact hz ⟨hs, hz2⟩ i j
  obtain ⟨d', hd0', hd''⟩ := Metric.eventually_nhds_iff.1 hlow
  refine ⟨c, r, ε₀, min (d' / 2) (ε₀ / 2), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith),
    ((min_le_left _ _).trans (min_le_right (d / 2) (1 / 4))).trans_lt (by norm_num),
    min_le_right _ _,
    hc0, hr0, hrt, fun i j hij => ?_, fun i u s hs => ?_, fun i j u s hs t ht => ?_⟩
  · exact (hUd (mem_range_self i) (mem_range_self j) fun e => hij (hxi e)).mono (hrU i) (hrU j)
  · obtain ⟨v, hv, hΨv⟩ := hK u
    obtain ⟨hsd, hsI⟩ := hε₀d s hs
    obtain ⟨a, b, b'⟩ := hd' hsd i v hv hsI
    simp only [hΨv]
    exact ⟨(hD' i v s hsI).symm ▸ a.le, b, b'⟩
  · obtain ⟨v, hv, hΨv⟩ := hK u
    have h1 := hs.2.trans (min_le_left _ _)
    have h2 := hs.2.trans (min_le_right _ _)
    simp only [hΨv]
    refine hd'' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith) (v, t) ⟨hv, ht⟩
      ⟨hε₀.le.trans ht.1, ht.2⟩ ⟨hs.1, ?_⟩ i j
    linarith [(min_le_left _ _ : ε₀ ≤ _).trans (min_le_right (d / 2) (1 / 4 : ℝ))]

/-- A family over a compact interval of times is joined through families to one whose arcs are
straight over their points near height zero; nothing changes above half the parameter, a change
takes place only at parameters up to a given `ρ` and below the heights that the arcs have there,
and arcs that are straight near zero stay so. -/
theorem exists_straightBottom {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}
    (hΨ : IsLinkFamily I x Ψ)
    (hK : ∀ u, ∃ v ∈ Icc (0 : ℝ) 1, ∀ i t, Ψ i (u, t) = Ψ i (v, t))
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Φ : Fin n → (ℝ × ℝ) × ℝ → S × unitInterval,
      (∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (surfaceCylinderModel I) ∞ (Φ i) (univ ×ˢ Icc 0 1)) ∧
      (∀ q : ℝ × ℝ, IsProperLinkFamily (surfaceCylinderModel I) (fun i : Fin 0 => i.elim0)
        fun i t => Φ i (q, t)) ∧
      (∀ i q, Φ i (q, 0) = (x i, 0) ∧ Φ i (q, 1) = (x i, 1)) ∧
      (∀ i u, ∀ s ∈ Icc (0 : ℝ) 1, Φ i ((0, u), s) = Ψ i (u, s)) ∧
      (∀ i l u, ∀ s ∈ Icc (1 / 2 : ℝ) 1, Φ i ((l, u), s) = Ψ i (u, s)) ∧
      (∀ i l u, ∀ s ∈ Icc (0 : ℝ) 1, Φ i ((l, u), s) = Ψ i (u, s) ∨
        s ≤ ρ ∧ ∃ t ∈ Icc (0 : ℝ) ρ, ((Φ i ((l, u), s)).2 : ℝ) ≤ (Ψ i (u, t)).2) ∧
      ∀ i, ∃ δ > (0 : ℝ), δ ≤ 1 ∧ (∀ u, ∀ s ∈ Icc (0 : ℝ) δ,
          Φ i ((1, u), s) = cylinderPoint (x i) s) ∧
        ∀ u, ∀ η, (∀ s ∈ Icc (0 : ℝ) η, Ψ i (u, s) = cylinderPoint (x i) s) →
          ∀ l, ∀ s ∈ Icc (0 : ℝ) (min η δ), Φ i ((l, u), s) = cylinderPoint (x i) s := by
  obtain ⟨c, r, ε₀, ε, hε, hεε₀, hε₀, hε₀ρ, hc, hr, hball, hdisj, hnear, hlow⟩ :=
    exists_bottom_bounds hΨ hK hx hxi hρ
  have hε1 : ε ≤ 1 := by linarith
  have hε₀0 : 0 < ε₀ := hε.trans hεε₀
  let e := fun i => extChartAt I (x i)
  let p : Fin n → ℝ × ℝ → S := fun i q => (Ψ i q).1
  let g : Fin n → ℝ × ℝ → ℝ := fun i q => ((Ψ i q).2 : ℝ)
  let δ : Fin n → ℝ := fun i => min (ε / 2) (c i * ε / 4)
  have hδ : ∀ i, 0 < δ i := fun i => lt_min (by linarith) (div_pos (mul_pos (hc i) hε) four_pos)
  have hδε : ∀ i, δ i ≤ ε / 2 := fun i => min_le_left _ _
  have hps : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (p i) (univ ×ˢ Icc 0 1) := fun i =>
    (contMDiffOn_cylinder_iff.1 (hΨ.smooth i)).1
  have hgs : ∀ i, ContDiffOn ℝ ∞ (g i) (univ ×ˢ Icc 0 1) := fun i =>
    (contMDiffOn_cylinder_iff.1 (hΨ.smooth i)).2
  have hσ : ∀ l, smoothTransition l ∈ Icc (0 : ℝ) 1 := fun l =>
    ⟨smoothTransition.nonneg l, smoothTransition.le_one l⟩
  -- the amount of the original shadow that is kept
  let m : ℝ → ℝ → ℝ := fun l s => 1 - smoothTransition l * (1 - endCutoff ε s)
  have hm : ∀ l s, m l s ∈ Icc (0 : ℝ) 1 := fun l s => by
    obtain ⟨a, b⟩ := hσ l
    obtain ⟨a', b'⟩ := endCutoff_mem ε s
    exact ⟨by nlinarith, by nlinarith⟩
  let F : Fin n → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) := fun i q =>
    e i (x i) + m q.1.1 q.2 • (e i (p i (q.1.2, q.2)) - e i (x i))
  let P : Fin n → (ℝ × ℝ) × ℝ → S := fun i q =>
    if q.2 ≤ ε then (e i).symm (F i q) else p i (q.1.2, q.2)
  let Hh : Fin n → (ℝ × ℝ) × ℝ → ℝ := fun i q =>
    (1 - smoothTransition q.1.1) * g i (q.1.2, q.2) +
      smoothTransition q.1.1 *
        straightHeight (c i) (δ i) ε (fun s => g i (q.1.2, s)) q.2
  have hFball : ∀ i q, q.2 ∈ Icc (0 : ℝ) ε₀ →
      F i q ∈ Metric.ball (e i (x i)) (r i) := fun i q hq => by
    have := (hnear i q.1.2 q.2 hq).2.2
    rw [mem_ball_iff_norm] at this ⊢
    simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hm _ _).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hm _ _).2) this
  -- where the cut-off is one the shadow is kept
  have hkeep : ∀ i q, q.2 ∈ Icc ε ε₀ → (e i).symm (F i q) = p i (q.1.2, q.2) := fun i q hq => by
    simp only [F, m, endCutoff_eq_one hε hq.1, sub_self, mul_zero, sub_zero, one_smul,
      add_sub_cancel]
    exact (e i).left_inv (hnear i _ _ ⟨hε.le.trans hq.1, hq.2⟩).2.1
  have hPne : ∀ i q, q.2 ∈ Icc (0 : ℝ) ε₀ → P i q = (e i).symm (F i q) := fun i q hq => by
    simp only [P]
    split_ifs with h
    · rfl
    · exact (hkeep i q ⟨(not_le.1 h).le, hq.2⟩).symm
  have hPfar : ∀ i q, ε < q.2 → P i q = p i (q.1.2, q.2) := fun i q hq => if_neg (not_le.2 hq)
  have hHfar : ∀ i q, ε ≤ q.2 → Hh i q = g i (q.1.2, q.2) := fun i q hq => by
    simp only [Hh, straightHeight_eq hε hq]; ring
  have hsec : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ (fun q : (ℝ × ℝ) × ℝ => p i (q.1.2, q.2))
      (univ ×ˢ Icc (0 : ℝ) 1) := fun i =>
    (hps i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hsecg : ∀ i, ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => g i (q.1.2, q.2))
      (univ ×ˢ Icc (0 : ℝ) 1) := fun i =>
    (hgs i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hHs : ∀ i, ContDiffOn ℝ ∞ (Hh i) (univ ×ˢ Icc (0 : ℝ) 1) := fun i => by
    have hl : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => smoothTransition q.1.1)
        (univ ×ˢ Icc (0 : ℝ) 1) :=
      (smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
    exact ((contDiffOn_const.sub hl).mul (hsecg i)).add (hl.mul
      (contDiffOn_straightHeight (c := c i) (δ := δ i) (ε := ε) contDiff_snd.contDiffOn (hsecg i)
        fun v _ => rfl))
  have hPs : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ (P i) (univ ×ˢ Icc (0 : ℝ) 1) := by
    intro i q hq
    rcases lt_or_ge q.2 ε₀ with h | h
    · have hA : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ (fun q => (e i).symm (F i q))
          (univ ×ˢ Icc (0 : ℝ) ε₀) := by
        have he : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
            (fun q : (ℝ × ℝ) × ℝ => e i (p i (q.1.2, q.2))) (univ ×ˢ Icc (0 : ℝ) ε₀) :=
          contMDiffOn_extChartAt.comp ((hsec i).mono fun q hq =>
              ⟨hq.1, hq.2.1, hq.2.2.trans (by linarith)⟩) fun q hq => by
            have := (hnear i q.1.2 q.2 hq.2).2.1
            rwa [extChartAt_source] at this
        have hm' : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => m q.1.1 q.2 :=
          contDiff_const.sub ((smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
            (contDiff_const.sub ((contDiff_endCutoff ε).comp contDiff_snd)))
        exact (contMDiffOn_extChartAt_symm (x i)).comp
          (contDiffOn_const.add (hm'.contDiffOn.smul (he.contDiffOn.sub
            contDiffOn_const))).contMDiffOn
          fun q hq => (hball i).1 (hFball i q hq.2)
      refine ((hA q ⟨hq.1, hq.2.1, h.le⟩).congr (fun y hy => hPne i y hy.2)
        (hPne i q ⟨hq.2.1, h.le⟩)).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually (gt_mem_nhds h))] with y hy hy'
      exact ⟨hy.1, hy.2.1, hy'.le⟩
    · refine (hsec i q hq).congr_of_eventuallyEq ?_ (hPfar i q (hεε₀.trans_le h))
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually
        (lt_mem_nhds (hεε₀.trans_le h)))] with y hy using hPfar i y hy
  -- each member is a profile
  have hprof' : ∀ q : ℝ × ℝ, IsProfile I x (fun i t => P i (q, t)) (fun i t => Hh i (q, t)) ∧
      ∀ i, MonotoneOn (fun t => Hh i (q, t)) (Icc 0 ε₀) := by
    intro q
    have B := hΨ.profile hx q.2
    have hmk : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((q, t) : (ℝ × ℝ) × ℝ) ∈
        (univ : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 := fun ht => ⟨mem_univ _, ht⟩
    have hsP : ∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (fun t => P i (q, t)) (Icc 0 1) := fun i =>
      (hPs i).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => hmk ht
    have hsH : ∀ i, ContDiffOn ℝ ∞ (fun t => Hh i (q, t)) (Icc 0 1) := fun i =>
      (hHs i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => hmk ht
    have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) ε₀, 0 < derivWithin (fun t => Hh i (q, t)) (Icc 0 1) t := by
      intro i t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      have hu := uniqueDiffOn_Icc zero_lt_one t htI
      have hgd := (B.height_smooth i).differentiableOn (by simp)
      have hg0 := lt_of_lt_of_le (hc i) (hnear i q.2 t ht).1
      rcases le_or_gt t ε with hte | hte
      · have hlow' : ∀ s ∈ Icc (0 : ℝ) ε, c i * s ≤ g i (q.2, s) := fun s hs => by
          have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hε1
          have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 ε)
            (hgd.continuousOn.mono hsub) ((hgd.mono hsub).mono interior_subset)
            (C := c i) (fun y hy => ?_) 0 (by simp [hε.le]) s hs hs.1
          · have := B.height_zero i
            simp only [g] at *
            simp only [this, sub_zero] at key
            exact key
          · rw [interior_Icc] at hy
            rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (hy.2.trans_le hε1))]
            exact (hnear i q.2 y ⟨hy.1.le, by linarith [hy.2]⟩).1
        have hN := derivWithin_straightHeight_pos (c := c i) (δ := δ i) (ε := ε) (hc i) hε hε1
          (hδ i) (hδε i) (min_le_right _ _) hgd
          (fun s hs => (hnear i q.2 s ⟨hs.1, hs.2.trans hεε₀.le⟩).1) hlow' ⟨ht.1, hte⟩
        have hNd : DifferentiableWithinAt ℝ (straightHeight (c i) (δ i) ε fun s => g i (q.2, s))
            (Icc 0 1) t :=
          differentiableWithinAt_of_derivWithin_ne_zero hN.ne'
        have hsum := (((hgd t htI).hasDerivWithinAt.const_mul (1 - smoothTransition q.1)).add
          (hNd.hasDerivWithinAt.const_mul (smoothTransition q.1))).derivWithin hu
        refine lt_of_lt_of_eq ?_ hsum.symm
        rcases eq_or_lt_of_le (hσ q.1).1 with h | h
        · rw [← h]; simpa using hg0
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [(hσ q.1).2]) hg0.le)
            (mul_pos h hN)
      · rw [Filter.EventuallyEq.derivWithin_eq_of_mem (f := fun t => g i (q.2, t)) (by
          filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hte)] with y hy
          exact hHfar i (q, y) hy.le) htI]
        exact hg0
    have hmono : ∀ i, StrictMonoOn (fun t => Hh i (q, t)) (Icc 0 ε₀) := fun i =>
      strictMonoOn_of_deriv_pos (convex_Icc 0 ε₀)
        ((hsH i).continuousOn.mono (Icc_subset_Icc le_rfl (by linarith))) fun y hy => by
        rw [interior_Icc] at hy
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (show y < 1 by linarith [hy.2]))]
        exact hd i y (Ioo_subset_Icc_self hy)
    have hH0 : ∀ i, Hh i (q, 0) = 0 := fun i => by
      have := B.height_zero i
      simp only [Hh, g, straightHeight_eq_self hε (hδ i) (hδε i) (by linarith [hδ i] : (0 : ℝ) ≤
        δ i / 2)] at this ⊢
      simp [this]
    have hP0 : ∀ i, P i (q, 0) = x i := fun i => by
      have := B.shadow_zero i
      simp only [hPne i (q, 0) (by simp [hε₀0.le]), F, p] at this ⊢
      simp [this, e]
    refine ⟨⟨hsP, hsH, fun i t ht => ?_, hP0, fun i => ?_, fun i t ht => ?_, hH0, fun i => ?_,
      fun i => (hd i 0 (by simp [hε₀0.le])).ne', fun i => ?_, fun i t ht => ?_,
      fun i j s hs t ht hp hh => ?_⟩, fun i => (hmono i).monotoneOn⟩
    · rcases le_or_gt t ε₀ with h | h
      · rw [hPne i (q, t) ⟨ht.1, h⟩]
        exact (hball i).2 _ (hFball i (q, t) ⟨ht.1, h⟩)
      · rw [hPfar i (q, t) (hεε₀.trans h)]
        exact B.shadow_interior i t ht
    · rw [hPfar i (q, 1) (by show ε < 1; linarith)]
      exact B.shadow_one i
    · rcases le_or_gt t ε with h | h
      · refine ⟨hH0 i ▸ hmono i (by simp [hε₀0.le]) ⟨ht.1.le, by linarith⟩ ht.1, ?_⟩
        have := (hmono i).monotoneOn ⟨ht.1.le, by linarith⟩ ⟨hε.le, hεε₀.le⟩ h
        simp only [hHfar i (q, ε) le_rfl] at this
        exact this.trans_lt (B.height_mem i ε ⟨hε, by linarith⟩).2
      · rw [hHfar i (q, t) h.le]
        exact B.height_mem i t ht
    · rw [hHfar i (q, 1) hε1]
      exact B.height_one i
    · rw [Filter.EventuallyEq.derivWithin_eq_of_mem (f := fun t => g i (q.2, t)) (by
        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show ε < 1 by linarith))] with y hy
        exact hHfar i (q, y) hy.le) (by simp)]
      exact B.height_deriv_one i
    · rcases le_or_gt t ε₀ with h | h
      · exact .inl (hd i t ⟨ht.1, h⟩).ne'
      · have hev : ∀ᶠ y in 𝓝[Icc 0 1] t, ε < y :=
          nhdsWithin_le_nhds (lt_mem_nhds (hεε₀.trans h))
        rw [Filter.EventuallyEq.derivWithin_eq_of_mem (f := fun t => g i (q.2, t))
            (hev.mono fun y hy => hHfar i (q, y) hy.le) ht,
          Filter.EventuallyEq.mfderivWithin_eq_of_mem (f := fun t => p i (q.2, t))
            (hev.mono fun y hy => hPfar i (q, y) hy) ht]
        exact B.velocity i t ht
    · -- no point twice
      have hfar : ∀ i j, ∀ s ∈ Icc (0 : ℝ) ε₀, ∀ t ∈ Icc (0 : ℝ) 1, ε₀ < t →
          P i (q, s) = P j (q, t) → Hh i (q, s) = Hh j (q, t) → False := by
        intro i j s hs t ht htε hp hh
        rcases le_or_gt s ε with h | h
        · have h1 := (hmono i).monotoneOn hs ⟨hε.le, hεε₀.le⟩ h
          simp only [hHfar i (q, ε) le_rfl] at h1
          rw [hh, hHfar j (q, t) (by show ε ≤ t; linarith)] at h1
          have := hlow i j q.2 ε ⟨hε.le, le_rfl⟩ t ⟨htε.le, ht.2⟩
          exact absurd h1 (not_le.2 this)
        · rw [hPfar i (q, s) h, hPfar j (q, t) (hεε₀.trans htε)] at hp
          rw [hHfar i (q, s) h.le, hHfar j (q, t) (by show ε ≤ t; linarith)] at hh
          obtain ⟨-, rfl⟩ := B.injective i j s ⟨hs.1, by linarith [hs.2]⟩ t ht hp hh
          linarith [hs.2]
      rcases le_or_gt s ε₀ with hsn | hsn <;> rcases le_or_gt t ε₀ with htn | htn
      · obtain rfl : i = j := by
          by_contra hij
          rw [hPne i (q, s) ⟨hs.1, hsn⟩, hPne j (q, t) ⟨ht.1, htn⟩] at hp
          exact Set.disjoint_left.1 (hdisj i j hij) ⟨_, hFball i (q, s) ⟨hs.1, hsn⟩, rfl⟩
            ⟨_, hFball j (q, t) ⟨ht.1, htn⟩, hp.symm⟩
        exact ⟨rfl, (hmono i).injOn ⟨hs.1, hsn⟩ ⟨ht.1, htn⟩ hh⟩
      · exact (hfar i j s ⟨hs.1, hsn⟩ t ht htn hp hh).elim
      · exact (hfar j i t ⟨ht.1, htn⟩ s hs hsn hp.symm hh.symm).elim
      · rw [hPfar i (q, s) (hεε₀.trans hsn), hPfar j (q, t) (hεε₀.trans htn)] at hp
        rw [hHfar i (q, s) (by show ε ≤ s; linarith),
          hHfar j (q, t) (by show ε ≤ t; linarith)] at hh
        exact B.injective i j s hs t ht hp hh
  have hprof := fun q => (hprof' q).1
  -- below `ε` the height is at most the one at `ε`
  have hbelow : ∀ i q, q.2 ∈ Icc (0 : ℝ) ε → Hh i q ≤ g i (q.1.2, ε) := fun i q hq => by
    rw [← hHfar i (q.1, ε) le_rfl]
    exact (hprof' q.1).2 i ⟨hq.1, hq.2.trans hεε₀.le⟩ ⟨hε.le, hεε₀.le⟩ hq.2
  -- values near zero of the chart formula
  have hval : ∀ i q, q.2 ∈ Icc (0 : ℝ) (δ i / 2) →
      (e i (p i (q.1.2, q.2)) = e i (x i) ∧ g i (q.1.2, q.2) = q.2 ∨
        smoothTransition q.1.1 = 1) →
      cylinderPoint (P i q) (Hh i q) = cylinderPoint (x i) q.2 := by
    intro i q hq hor
    have hqε : q.2 ≤ ε / 2 := by linarith [hq.2, hδε i, hδ i]
    simp only [hPne i q ⟨hq.1, by linarith⟩, F, m, Hh,
      straightHeight_eq_self hε (hδ i) (hδε i) hq.2, endCutoff_eq_zero hε hqε]
    rcases hor with ⟨h1, h2⟩ | h
    · simp only [h1, h2, sub_self, smul_zero, add_zero, e, extChartAt_to_inv]
      congr 1; ring
    · simp only [h, sub_zero, mul_one, sub_self, zero_smul, add_zero, e, extChartAt_to_inv,
        zero_mul, zero_add, one_mul]
  refine ⟨fun i q => cylinderPoint (P i q) (Hh i q),
    fun i => contMDiffOn_cylinderPoint (hPs i) (hHs i)
      fun q hq => (hprof q.1).mapsTo i hq.2,
    fun q => (hprof q).isProperLinkFamily _,
    fun i q => ⟨by simp [(hprof q).shadow_zero, (hprof q).height_zero, cylinderPoint],
      by simp [(hprof q).shadow_one, (hprof q).height_one, cylinderPoint]⟩,
    fun i u s hs => ?_, fun i l u s hs => ?_, fun i l u s hs => ?_, fun i => ?_⟩
  · have h0 : smoothTransition (0 : ℝ) = 0 := smoothTransition.zero_of_nonpos le_rfl
    have hh : Hh i ((0, u), s) = g i (u, s) := by simp [Hh, h0]
    have hp : P i ((0, u), s) = p i (u, s) := by
      rcases le_or_gt s ε with h | h
      · rw [hPne i _ ⟨hs.1, h.trans hεε₀.le⟩]
        simp only [F, m, h0, zero_mul, sub_zero, one_smul, add_sub_cancel]
        exact (e i).left_inv (hnear i u s ⟨hs.1, h.trans hεε₀.le⟩).2.1
      · exact hPfar i _ h
    show cylinderPoint _ _ = _
    rw [hh, hp]
    exact cylinderPoint_coe _
  · have h : ε < s := by linarith [hs.1]
    show cylinderPoint _ _ = _
    rw [hHfar i ((l, u), s) h.le, hPfar i ((l, u), s) h]
    exact cylinderPoint_coe _
  · rcases le_or_gt s ε with h | h
    · refine .inr ⟨h.trans (hεε₀.le.trans hε₀ρ), ε, ⟨hε.le, hεε₀.le.trans hε₀ρ⟩, ?_⟩
      show ((cylinderPoint _ _).2 : ℝ) ≤ _
      rw [cylinderPoint_height _ ((hprof (l, u)).mapsTo i hs)]
      exact hbelow i ((l, u), s) ⟨hs.1, h⟩
    · refine .inl ?_
      show cylinderPoint _ _ = _
      rw [hHfar i ((l, u), s) h.le, hPfar i ((l, u), s) h]
      exact cylinderPoint_coe _
  · have hδ1 : δ i / 2 ≤ 1 := by linarith [hδε i, hδ i]
    refine ⟨δ i / 2, half_pos (hδ i), hδ1, fun u s hs =>
      hval i ((1, u), s) hs (.inr (smoothTransition.one_of_one_le le_rfl)),
      fun u η hst l s hs => ?_⟩
    have hsδ : s ≤ δ i / 2 := hs.2.trans (min_le_right _ _)
    have := hst s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    refine hval i ((l, u), s) ⟨hs.1, hsδ⟩ (.inl ⟨?_, ?_⟩)
    · simp [p, this, cylinderPoint]
    · simp [g, this, cylinderPoint_height _ ⟨hs.1, hsδ.trans hδ1⟩]

end Canon.SurfaceStringLink
