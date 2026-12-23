/-
A noncollapsed complete flat manifold is Euclidean space.
-/
import Canon.Lemmas.Riemannian.Flat.Volume
import Canon.Riemannian.Ball
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Noncollapsed flat manifolds

Let `g` be a complete flat metric on a connected `n`-manifold and suppose that at one point the
balls of every radius `r` have volume at least `κ rⁿ`.  The developing map has then finite
fibres, as `N` translates of a Borel section of a ball of radius `r` fit into a ball of radius
`r + D`.  A deck isometry permutes a finite fibre, so it fixes the centroid and is the identity.

* `Riemannian.Flat.injective_of_noncollapsed`: the developing map is injective.
* `Riemannian.Flat.exists_diffeomorph_of_noncollapsed`: the manifold is isometric to `ℝⁿ`.
* `Riemannian.Flat.volumeMeasure_ball_of_noncollapsed`: its balls have the Euclidean volume.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Flat

open Coord (Space)

variable {n : ℕ}

/-- An affine isometry that permutes a nonempty finite set fixes its centroid. -/
theorem apply_centroid {T : (Space n) ≃ᵃⁱ[ℝ] (Space n)} {s : Finset (Space n)} (hs : s.Nonempty)
    (h : s.map T.toEquiv.toEmbedding = s) :
    T ((s.card : ℝ)⁻¹ • ∑ x ∈ s, x) = (s.card : ℝ)⁻¹ • ∑ x ∈ s, x := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne'
  have h1 : ∑ x ∈ s, x = T.linearIsometryEquiv (∑ x ∈ s, x) + (s.card : ℝ) • T 0 := by
    conv_lhs => rw [← h, Finset.sum_map]
    show ∑ x ∈ s, T x = _
    rw [Finset.sum_congr rfl fun x _ => congrFun T.coe_eq_linear_add x, Finset.sum_add_distrib,
      Finset.sum_const, map_sum, ← Nat.cast_smul_eq_nsmul ℝ]
  conv_rhs => rw [h1]
  rw [congrFun T.coe_eq_linear_add ((s.card : ℝ)⁻¹ • _)]
  simp only [map_smul, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {F : EuclideanSpace ℝ (Fin n) → M} {κ : ℝ} {x₀ : M}

omit [ConnectedSpace M] in
/-- A fibre of the developing map of a noncollapsed flat manifold is small. -/
theorem card_mul_le_of_noncollapsed (hg : HasConstantCurvature g 0)
    (hF : ∀ y, PullsBack g F y)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x₀ r))
    {a : Space n} (ha : F a = x₀) {s : Finset (Space n)} (hs : ∀ b ∈ s, F b = x₀) :
    (s.card : ℝ≥0∞) * ENNReal.ofReal κ ≤ volume (Metric.ball (0 : Space n) 1) := by
  choose T hTa hT using fun b : s => exists_deck hg hF (a := a) (b := b) (ha.trans (hs b b.2).symm)
  set D : ℝ := ∑ b ∈ s, dist b a
  have hD : 0 ≤ D := Finset.sum_nonneg fun b _ => dist_nonneg
  have key : ∀ r : ℝ, 0 < r → (s.card : ℝ≥0∞) * ENNReal.ofReal (κ * r ^ n) ≤
      ENNReal.ofReal ((r + D) ^ n) * volume (Metric.ball (0 : Space n) 1) := by
    intro r hr
    obtain ⟨S, hSB, hSm, hSi, hSF⟩ :=
      exists_measurable_section hg hF (isOpen_ball (x := a) (ε := r))
    have hle : ENNReal.ofReal (κ * r ^ n) ≤ volume S := by
      refine (hvol r hr).trans ((measure_mono fun q hq => ?_).trans
        (volumeMeasure_image hF hSm hSi).le)
      obtain ⟨b, hb, hd⟩ := exists_lift hg hF a hr (q := q) (by rw [ha]; exact hq)
      rw [hSF]
      exact ⟨b, mem_ball'.2 hd, hb⟩
    have hsub : ∀ b : s, T b '' S ⊆ Metric.ball a (r + D) := fun b => by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : dist (T b y) b < r := by
        rw [← hTa b, (T b).isometry.dist_eq]
        exact hSB hy
      have h2 : dist (b : Space n) a ≤ D :=
        Finset.single_le_sum (f := fun b => dist b a) (fun b _ => dist_nonneg) b.2
      exact mem_ball.2 (by linarith [dist_triangle (T b y) b a])
    have hdisj : Pairwise fun b b' : s => Disjoint (T b '' S) (T b' '' S) := fun b b' hne => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
      have hyy : y' = y := hSi hy' hy ((hT b' y').symm.trans ((congrArg F he).trans (hT b y)))
      subst hyy
      have h0 := eq_refl_of_fixed hg hF (T := (T b).trans (T b').symm) (p := y')
        (fun w => by
          show F ((T b').symm (T b w)) = F w
          rw [← hT b', (T b').apply_symm_apply, hT b])
        (by
          show (T b').symm (T b y') = y'
          rw [← he, (T b').symm_apply_apply])
      refine hne (Subtype.ext ?_)
      rw [← hTa b, ← hTa b']
      have := congrArg (fun A : (Space n) ≃ᵃⁱ[ℝ] (Space n) => T b' (A a)) h0
      simpa using this
    have hm : ∀ b : s, MeasurableSet (T b '' S) := fun b =>
      (T b).toHomeomorph.measurableEmbedding.measurableSet_image.2 hSm
    have hvS : ∀ b : s, volume (T b '' S) = volume S := fun b => by
      have h := (T b).linearIsometryEquiv.measurePreserving.measure_preimage
        (s := (fun x => x + T b 0) ⁻¹' (T b '' S))
        ((measurable_add_const (T b 0)) (hm b)).nullMeasurableSet
      rw [← preimage_comp, measure_preimage_add_right] at h
      rw [← h, show (fun x => x + T b 0) ∘ (T b).linearIsometryEquiv = T b from
        (T b).coe_eq_linear_add.symm, preimage_image_eq _ (T b).injective]
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (κ * r ^ n)
        ≤ (s.card : ℝ≥0∞) * volume S := by gcongr
      _ = ∑ b : s, volume (T b '' S) := by simp [hvS]
      _ = volume (⋃ b : s, T b '' S) := by
          rw [measure_iUnion hdisj hm, tsum_fintype]
      _ ≤ volume (Metric.ball a (r + D)) := measure_mono (iUnion_subset hsub)
      _ = _ := by
          rw [Measure.addHaar_ball_of_pos volume a (by linarith), finrank_euclideanSpace_fin]
  -- let the radius tend to infinity
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + D / (k + 1)) ^ n) *
      volume (Metric.ball (0 : Space n) 1)) atTop (𝓝 (volume (Metric.ball (0 : Space n) 1))) := by
    have h : Tendsto (fun k : ℕ => (1 + D / (k + 1)) ^ n) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D).const_add 1).pow n
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h) (Or.inl (by simp))
  refine ge_of_tendsto' hlim fun k => ?_
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hp : (0 : ℝ) < (k + 1 : ℝ) ^ n := pow_pos hk n
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul' hp.le, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    show (1 + D / (k + 1)) * (k + 1 : ℝ) = k + 1 + D by field_simp]
  exact key _ hk

omit [ConnectedSpace M] in
/-- **The developing map of a noncollapsed flat manifold is injective.** -/
theorem injective_of_noncollapsed (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y)
    (hsurj : Function.Surjective F) (hκ : 0 < κ)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x₀ r)) :
    Function.Injective F := by
  classical
  obtain ⟨a, ha⟩ := hsurj x₀
  have hfin : (F ⁻¹' {x₀}).Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hκ).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : Space n)) (r := 1)).ne
    obtain ⟨s, hs, hcard⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq N
    exact hN.not_ge (hcard ▸ card_mul_le_of_noncollapsed hg hF hvol ha fun b hb => hs hb)
  intro p q hpq
  obtain ⟨T, hTp, hT⟩ := exists_deck hg hF hpq
  have hmap : hfin.toFinset.map T.toEquiv.toEmbedding = hfin.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_map _).ge
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx ⊢
    exact (hT x).trans hx
  have h := eq_refl_of_fixed hg hF hT
    (apply_centroid ⟨a, hfin.mem_toFinset.2 ha⟩ hmap)
  rw [← hTp, h]
  rfl

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A bijective local isometry preserves distances. -/
theorem riemannianEDist_eq_edist (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y)
    (hinj : Function.Injective F) (a b : Space n) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (F a) (F b) = edist a b := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm (riemannianEDist_le_edist convex_univ (fun y _ => hF y) (mem_univ a)
    (mem_univ b)) (le_of_forall_gt fun r hr => ?_)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact edist_lt_top a b
  obtain ⟨c, hc, hd⟩ := exists_lift hg hF a (q := F b)
    (ENNReal.toReal_pos (pos_of_gt hr).ne' hrt) (by rwa [ENNReal.ofReal_toReal hrt])
  rw [← hinj hc, edist_dist, ← ENNReal.ofReal_toReal hrt]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (pos_of_gt hr).ne' hrt)).2 hd

/-- **A noncollapsed complete flat manifold is isometric to Euclidean space.** -/
theorem exists_diffeomorph_of_noncollapsed (hgc : IsComplete g) (hg : HasConstantCurvature g 0)
    (hκ : 0 < κ)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x₀ r)) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ f : (Space n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, (∀ y, PullsBack g f y) ∧
      ∀ a b, Manifold.riemannianEDist (𝓡 n) (f a) (f b) = edist a b := by
  obtain ⟨F, hF, hsurj⟩ := exists_developing hgc hg
  have hinj := injective_of_noncollapsed hg hF hsurj hκ hvol
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have hsymm : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm := fun q => by
    obtain ⟨Φ, hΦ, hqΦ⟩ := exists_isIsometricChart hg q
    obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hqΦ)
    have heq : F (e.symm q) = q := e.apply_symm_apply q
    obtain ⟨A, -, hA⟩ := exists_affineIsometry_over_ball hg hF hΦ hρt (a := e.symm q)
      (by rwa [heq]) (by rw [heq]; exact mem_ball_self hρ)
    refine ((A.symm.contDiff (k := ∞)).contMDiff.contMDiffAt.comp q
      (hΦ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hqΦ))).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_source.mem_nhds hqΦ,
      (Φ.continuousAt hqΦ).preimage_mem_nhds (ball_mem_nhds _ hρ)] with w hw hw'
    refine e.injective ?_
    show F (e.symm w) = F (A.symm (Φ w))
    rw [show F (e.symm w) = w from e.apply_symm_apply w, hA _ (by rwa [A.apply_symm_apply]),
      A.apply_symm_apply, Φ.left_inv hw]
  exact ⟨⟨e, fun y => (hF y).self_of_nhds.1, hsymm⟩, hF, riemannianEDist_eq_edist hg hF hinj⟩

/-- **The balls of a noncollapsed complete flat manifold have the Euclidean volume.** -/
theorem volumeMeasure_ball_of_noncollapsed (hgc : IsComplete g) (hg : HasConstantCurvature g 0)
    (hκ : 0 < κ)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x₀ r))
    (x : M) (r : ℝ) :
    Riemannian.volumeMeasure g (Riemannian.ball g x r) = volume (Metric.ball (0 : Space n) r) := by
  obtain ⟨f, hf, hd⟩ := exists_diffeomorph_of_noncollapsed hgc hg hκ hvol
  have himg : Riemannian.ball g x r = f '' Metric.ball (f.symm x) r := by
    ext q
    obtain ⟨b, rfl⟩ := f.surjective q
    show f b ∈ Riemannian.ball g x r ↔ f b ∈ f '' Metric.ball (f.symm x) r
    refine Iff.trans ?_ (f.injective.mem_set_image (a := b)).symm
    rw [mem_ball']
    conv_lhs => rw [← f.apply_symm_apply x]
    rw [← edist_lt_ofReal, ← hd]
    rfl
  rw [himg, volumeMeasure_image hf measurableSet_ball f.injective.injOn,
    Measure.addHaar_ball_center]

end Riemannian.Flat
