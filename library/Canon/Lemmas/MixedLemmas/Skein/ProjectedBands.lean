/-
Thin flat bands of a thickened surface project to bands of the surface.
-/
import Canon.Lemmas.Skein.InjectiveNearLine
import Canon.Lemmas.MixedLemmas.Skein.SubStrip
import Canon.Skein.MarkedLink
import Canon.Skein.Relative

/-!
# Projections of flat bands

A system of bands of the thickened surface `F × ℝ` is flat if its projection to `F` is an immersion.
If moreover the centre lines project injectively, then so do the thin parts of the bands, and they
project to bands of `F`.  Over bands of `F` the heights are free.

## Main results

* `MixedLemmas.Skein.exists_injOn_fst_scaleSnd`: thin flat bands project injectively.
* `MixedLemmas.Skein.isBandSystem_fst`: flat bands that project injectively project to bands.
* `MixedLemmas.Skein.isBandSystem_of_fst`: bands over bands.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- An annulus that is flat over one period is flat. -/
theorem injective_mfderiv_fst_of_isFlatBand {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (h : IsFlatBand I g) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (g q).1) (s, t)) := by
  have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I fun q => (g q).1 := fun p =>
    mdifferentiableAt_fst.comp _ (hg.mdifferentiable (by simp) p)
  set v : ℝ × ℝ := (-⌊s⌋, 0)
  have h1 : (fun q => (g q).1) = (fun q => (g q).1) ∘ fun q => q + v := by
    funext q
    have h2 : Function.Periodic (fun s t => g (s, t)) 1 := fun s => funext (hper s)
    have h3 := congrFun (h2.sub_int_mul_eq ⌊s⌋ (x := q.1)) q.2
    have h4 : q + v = (q.1 - ⌊s⌋ * 1, q.2) := by
      ext <;> simp [v, sub_eq_add_neg]
    rw [comp_apply, h4]
    exact congrArg Prod.fst h3.symm
  have hp : (s, t) + v ∈ bandRect := by
    have h5 : (s, t) + v = (Int.fract s, t) := by
      ext <;> simp [v, Int.fract, sub_eq_add_neg]
    rw [h5]
    exact ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩
  have h6 := h _ hp
  rw [mfderivWithin_eq_mfderiv (TangleStack.uniqueMDiffOn_bandRect _ hp) (hd _)] at h6
  have h7 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => q + v) (s, t)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  rw [h1, ((hd _).hasMFDerivAt.comp (s, t) h7).mfderiv]
  exact h6

/-- **Bands with an injective immersed projection** project to bands of the surface. -/
theorem isBandSystem_fst (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hc : ∀ i, IsFlatBand I (c i))
    (ha : ∀ j, IsFlatBand I (a j)) (hinj : InjOn Prod.fst (bandSystemSet c a)) :
    IsBandSystem I (fun i p => (c i p).1) fun j p => (a j p).1 := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩ := h
  have hcm : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ bandSystemSet c a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ham : ∀ j, ∀ p ∈ bandRect, a j p ∈ bandSystemSet c a := fun j p hp =>
    Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  refine ⟨⟨fun i => contMDiff_fst.comp (h1 i), fun i s t => congrArg Prod.fst (h2 i s t),
    fun i s t ht => injective_mfderiv_fst_of_isFlatBand (h1 i) (h2 i) (hc i) s ht,
    fun i j s t s' t' ht ht' e => h4 i j s t s' t' ht ht'
      (hinj (hcm i s t ht) (hcm j s' t' ht') e),
    fun i s t ht => Height.mem_interior_prod_real_iff.1 (h5 i s t ht)⟩,
    fun j => contMDiff_fst.comp_contMDiffOn (h6 j), ha,
    fun j j' p hp p' hp' e => h8 j j' p hp p' hp' (hinj (ham j p hp) (ham j' p' hp') e),
    fun j p hp => TangleStack.mem_boundary_prod_real_iff.symm.trans (h9 j p hp), ?_⟩
  rw [disjoint_left]
  rintro _ ⟨i, s, t, ht, rfl⟩ hx
  obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hx
  exact disjoint_left.1 h10 ⟨i, s, t, ht, rfl⟩
    (mem_iUnion.2 ⟨j, p, hp, hinj (ham j p hp) (hcm i s t ht) e⟩)

/-- **Bands over bands.**  Smooth strips and rectangles of the thickened surface which project to
bands of the surface are bands. -/
theorem isBandSystem_of_fst (h : IsBandSystem I (fun i p => (c i p).1) fun j p => (a j p).1)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p => (c i p).2)
    (hper : ∀ i s t, (c i (s + 1, t)).2 = (c i (s, t)).2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p => (a j p).2) bandRect) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10⟩ := h
  refine ⟨⟨fun i => (h1 i).prodMk (hc i), fun i s t => Prod.ext (h2 i s t) (hper i s t),
    fun i s t ht v w e => h3 i s t ht ?_,
    fun i j s t s' t' ht ht' e => h4 i j s t s' t' ht ht' (congrArg Prod.fst e),
    fun i s t ht => Height.mem_interior_prod_real_iff.2 (h5 i s t ht)⟩,
    fun j => (h6 j).prodMk (ha j), fun j p hp v w e => h7 j p hp ?_,
    fun j j' p hp p' hp' e => h8 j j' p hp p' hp' (congrArg Prod.fst e),
    fun j p hp => TangleStack.mem_boundary_prod_real_iff.trans (h9 j p hp), ?_⟩
  · have e1 := mfderiv_prodMk ((h1 i).mdifferentiable (by simp) (s, t))
      ((hc i).mdifferentiable (by simp) (s, t))
    have e2 := (DFunLike.congr_fun e1 v).symm.trans (e.trans (DFunLike.congr_fun e1 w))
    exact congrArg Prod.fst e2
  · have hd := (((h6 j).mdifferentiableOn (by simp) p hp).hasMFDerivWithinAt.prodMk
      ((ha j).mdifferentiableOn (by simp) p hp).hasMFDerivWithinAt).mfderivWithin
        (TangleStack.uniqueMDiffOn_bandRect p hp)
    have e2 := (DFunLike.congr_fun hd v).symm.trans (e.trans (DFunLike.congr_fun hd w))
    exact congrArg Prod.fst e2
  · rw [disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 h10 ⟨i, s, t, ht, rfl⟩ (mem_iUnion.2 ⟨j, p, hp, congrArg Prod.fst e⟩)

/-- The scaling of the strip across itself by a factor at most one embeds it into itself. -/
theorem isSubStrip_scaleSnd {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (T : Set ℝ) :
    IsSubStrip T (scaleSnd δ) where
  mapsTo x hx := ⟨hx.1, abs_le.1 (by
    show |δ * x.2| ≤ 1
    rw [abs_mul, abs_of_pos hδ.1]
    exact mul_le_one₀ hδ.2 (abs_nonneg _) (abs_le.2 hx.2))⟩
  injOn := (scaleSnd_injective hδ.1.ne').injOn
  immersion x _ := by
    rw [(scaleSnd δ).fderiv]
    exact scaleSnd_injective hδ.1.ne'
  core _ _ := mul_zero δ

/-- **Flat bands whose centre lines project injectively are locally injective.** -/
theorem eventually_eq_of_fst_eq [IsManifold I ∞ F] [T2Space F]
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hc : ∀ i, IsFlatBand I (c i)) (ha : ∀ j, IsFlatBand I (a j))
    (hcore : InjOn Prod.fst (relCoreSet c a)) (k l : Fin n ⊕ Fin m) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (y.1, x.1) ∈ bandRect →
      (y.2, x.2) ∈ bandRect → (Sum.elim c a k (y.1, x.1)).1 = (Sum.elim c a l (y.2, x.2)).1 →
      Sum.elim c a k (y.1, x.1) = Sum.elim c a l (y.2, x.2) := by
  set g : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ := Sum.elim c a with hg
  set T : Fin n ⊕ Fin m → Set (ℝ × ℝ) :=
    Sum.elim (fun _ => univ ×ˢ Icc (-1) 1) fun _ => bandRect with hT
  have hsub : ∀ k, bandRect ⊆ T k := by
    rintro (i | j)
    exacts [prod_mono_left (subset_univ _), Subset.rfl]
  have hgT : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (g k) (T k) := by
    rintro (i | j)
    exacts [(h.1.1 i).contMDiffOn, h.2.1 j]
  have hconv : ∀ k, Convex ℝ (T k) := by
    rintro (i | j)
    exacts [convex_univ.prod (convex_Icc _ _), (convex_Icc _ _).prod (convex_Icc _ _)]
  have huniq : ∀ k, UniqueDiffOn ℝ (T k) := by
    rintro (i | j)
    exacts [uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num)),
      uniqueMDiffOn_iff_uniqueDiffOn.1 TangleStack.uniqueMDiffOn_bandRect]
  have hinj : ∀ k, ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q => (g k q).1) (T k) p) := by
    rintro (i | j) p hp
    · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (c i q).1) p :=
        mdifferentiableAt_fst.comp _ ((h.1.1 i).mdifferentiable (by simp) p)
      have h2 := hc i p hp
      rw [mfderivWithin_eq_mfderiv (TangleStack.uniqueMDiffOn_bandRect p hp) h1] at h2
      refine Eq.mpr (congrArg (fun L : TangentSpace _ p →L[ℝ] TangentSpace I (c i p).1 =>
        Injective L) (mfderivWithin_eq_mfderiv (huniq (.inl i) p (hsub _ hp)).uniqueMDiffWithinAt
          h1)) h2
    · exact ha j p hp
  -- two equal points of the bands have the same parameters up to a period
  have hper : ∀ k l, ∀ p ∈ bandRect, ∀ q ∈ bandRect, g k p = g l q → k = l ∧ ∃ v : ℝ × ℝ,
      q = p + v ∧ ∀ x ∈ T k, x - v ∈ T k ∧ g k (x - v) = g k x := by
    have hca : ∀ i j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, c i p ≠ a j q := fun i j p hp q hq e =>
      disjoint_left.1 h.2.2.2.2.2 ⟨i, p.1, p.2, abs_le.2 hp.2, rfl⟩
        (mem_iUnion.2 ⟨j, q, hq, e.symm⟩)
    rintro (i | j) (i' | j') p hp q hq e
    · obtain ⟨rfl, h1, z, h2⟩ := h.1.2.2.2.1 i i' p.1 p.2 q.1 q.2 (abs_le.2 hp.2) (abs_le.2 hq.2) e
      refine ⟨rfl, ((z : ℝ), 0), Prod.ext h2 (by simp [h1]), fun x hx => ⟨⟨trivial, ?_⟩, ?_⟩⟩
      · simpa using hx.2
      · have h3 : Function.Periodic (fun s => c i (s, x.2)) 1 := fun s => h.1.2.1 i s x.2
        have h4 := h3.sub_int_mul_eq z (x := x.1)
        simp only [mul_one] at h4
        have h5 : x - ((z : ℝ), 0) = (x.1 - z, x.2) := by ext <;> simp
        rw [h5]
        exact h4
    · exact (hca _ _ p hp q hq e).elim
    · exact (hca _ _ q hq p hp e.symm).elim
    · obtain ⟨rfl, rfl⟩ := h.2.2.2.1 j j' p hp q hq e
      exact ⟨rfl, 0, (add_zero p).symm, fun x hx => by simpa using hx⟩
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun x y : ℝ × ℝ => (y.1, x.1) ∈ bandRect → (y.2, x.2) ∈ bandRect →
      (g k (y.1, x.1)).1 = (g l (y.2, x.2)).1 → g k (y.1, x.1) = g l (y.2, x.2)) fun y hy => ?_
  set S : Set ((ℝ × ℝ) × ℝ × ℝ) := {z | (z.2.1, z.1.1) ∈ bandRect ∧ (z.2.2, z.1.2) ∈ bandRect}
  have hz : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num⟩
  have h1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.1, z.1.1)) (𝓝[S] (0, y))
      (𝓝[bandRect] (y.1, 0)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Continuous.tendsto (by fun_prop) (0, y) |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun z hz => hz.1)
  have h2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2, z.1.2)) (𝓝[S] (0, y))
      (𝓝[bandRect] (y.2, 0)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Continuous.tendsto (by fun_prop) (0, y) |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun z hz => hz.2)
  have hcont : ∀ k, ∀ p ∈ bandRect, Tendsto (fun q => (g k q).1) (𝓝[bandRect] p) (𝓝 (g k p).1) :=
    fun k p hp => (continuous_fst.tendsto _).comp ((hgT k).continuousOn.mono (hsub k) p hp)
  suffices H : ∀ᶠ z in 𝓝[S] (0, y), (g k (z.2.1, z.1.1)).1 = (g l (z.2.2, z.1.2)).1 →
      g k (z.2.1, z.1.1) = g l (z.2.2, z.1.2) from
    (eventually_nhdsWithin_iff.1 H).mono fun z hz h3 h4 => hz ⟨h3, h4⟩
  by_cases hne : (g k (y.1, 0)).1 = (g l (y.2, 0)).1
  · have hmem : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, g k (t, 0) ∈ relCoreSet c a := by
      rintro (i | j) t ht
      exacts [Or.inl ⟨i, t, rfl⟩, Or.inr ⟨j, t, ht.1, ht.2, rfl⟩]
    obtain ⟨rfl, v, hv, hvT⟩ := hper k l _ (hz hy.1) _ (hz hy.2)
      (hcore (hmem k _ hy.1) (hmem l _ hy.2) hne)
    obtain ⟨U, hU, hUi⟩ := exists_injOn_nhdsWithin_of_injective_mfderivWithin (hconv k) (huniq k)
      (contMDiff_fst.comp_contMDiffOn (hgT k) |>.of_le (by simp)) (hsub k (hz hy.1))
      (hinj k _ (hz hy.1))
    have h3 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2, z.1.2) - v) (𝓝[S] (0, y))
        (𝓝[T k] (y.1, 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun z hz => (hvT _ (hsub k hz.2)).1)
      have h4 := (h2.mono_right nhdsWithin_le_nhds).sub_const v
      rwa [hv, add_sub_cancel_right] at h4
    filter_upwards [(h1.mono_right (nhdsWithin_mono _ (hsub k))).eventually hU, h3.eventually hU,
      self_mem_nhdsWithin] with z hz1 hz2 hzS he
    rw [← (hvT _ (hsub k hzS.2)).2] at he ⊢
    exact congrArg (g k) (hUi hz1 hz2 he)
  · filter_upwards [(((hcont k _ (hz hy.1)).comp h1).prodMk_nhds
      ((hcont l _ (hz hy.2)).comp h2)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
      with z hz he
    exact (hz he).elim

/-- **Thin bands project injectively** to the surface if they are flat and their centre lines do. -/
theorem exists_injOn_fst_scaleSnd [IsManifold I ∞ F] [T2Space F]
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hc : ∀ i, IsFlatBand I (c i)) (ha : ∀ j, IsFlatBand I (a j))
    (hcore : InjOn Prod.fst (relCoreSet c a)) : ∃ δ ∈ Ioc (0 : ℝ) 1,
      InjOn Prod.fst (bandSystemSet (fun i => c i ∘ scaleSnd δ) fun j => a j ∘ scaleSnd δ) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun k => eventually_all.2
    (eventually_eq_of_fst_eq h hc ha hcore k))
  set δ : ℝ := min (ε / 2) 1
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩
  have hδs : ∀ s, |s| ≤ 1 → |δ * s| < ε ∧ δ * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    have h1 : |δ * s| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact mul_le_of_le_one_right hδ.1.le hs
    exact ⟨h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)), abs_le.1 (h1.trans hδ.2)⟩
  -- the points of the thin bands
  have key : ∀ x ∈ bandSystemSet (fun i => c i ∘ scaleSnd δ) fun j => a j ∘ scaleSnd δ,
      ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s, |s| < ε ∧ s ∈ Icc (-1 : ℝ) 1 ∧ x = Sum.elim c a k (t, s) := by
    rintro _ (⟨i, t, s, hs, rfl⟩ | hx)
    · have h2 : Function.Periodic (fun t => c i (t, δ * s)) 1 := fun t => h.1.2.1 i t _
      obtain ⟨t', ht', h3⟩ := h2.exists_mem_Ico₀ one_pos t
      exact ⟨.inl i, t', Ico_subset_Icc_self ht', δ * s, (hδs s hs).1, (hδs s hs).2, h3⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨h1, h2⟩ := hδs p.2 (abs_le.2 hp.2)
      exact ⟨.inr j, p.1, hp.1, δ * p.2, h1, h2, rfl⟩
  refine ⟨δ, hδ, fun x hx y hy e => ?_⟩
  obtain ⟨k, t, ht, s, hs, hs1, rfl⟩ := key x hx
  obtain ⟨l, t', ht', s', hs', hs1', rfl⟩ := key y hy
  refine hεs (y := (s, s')) ?_ k l (t, t') ⟨ht, ht'⟩ ⟨ht, hs1⟩ ⟨ht', hs1'⟩ e
  rw [dist_zero_right, Prod.norm_def]
  exact max_lt hs hs'

/-- A thin part of a flat rectangle is flat. -/
theorem isFlatBand_comp_scaleSnd {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g bandRect) (h : IsFlatBand I g) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) : IsFlatBand I (g ∘ scaleSnd δ) := by
  intro p hp
  have hm : MapsTo (scaleSnd δ) bandRect bandRect := (isSubStrip_scaleSnd hδ _).mapsTo
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (g q).1) bandRect (scaleSnd δ p) :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ (hg.mdifferentiableOn (by simp) _ (hm hp))
  have h2 := mfderivWithin_comp p h1
    (scaleSnd δ).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm
    (TangleStack.uniqueMDiffOn_bandRect p hp)
  rw [mfderivWithin_eq_fderivWithin, (scaleSnd δ).fderivWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.1 TangleStack.uniqueMDiffOn_bandRect p hp)] at h2
  show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I ((fun q => (g q).1) ∘ scaleSnd δ) bandRect p)
  rw [h2]
  exact (h _ (hm hp)).comp (scaleSnd_injective hδ.1.ne')

end MixedLemmas.Skein
