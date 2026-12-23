/-
Two nondegenerate zeros of opposite sign inside a ball cancel.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Int.Star
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Cancelling two zeros of opposite sign

Let a map of a closed ball of `ℝ³` into `ℝ³` have exactly two zeros `m + n` and `m - n`, in the
ball of radius `3 ‖n‖` about `m`, with derivatives whose determinants have opposite signs.  Then
its restriction to the boundary sphere extends over the ball without zeros.

The sphere is pushed onto two small spheres about the zeros joined by a segment.  On each small
sphere the map is homotopic to its derivative and these, after a reflection, to each other; the
loop left over on the segment is contractible as the two-sphere is simply connected; the map so
obtained is symmetric in the plane between the zeros, hence folds to a map of a disc and is
null-homotopic.

## Main results

* `TwoZeros.exists_extension_ne_zero`: the extension.
-/

open Set Metric Filter
open scoped Topology RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace TwoZeros

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A linear map of nonzero determinant is invertible. -/
private theorem isUnit_of_det {L : E3 →ₗ[ℝ] E3} (h : LinearMap.det L ≠ 0) : IsUnit L :=
  (LinearMap.isUnit_iff_isUnit_det L).2 (isUnit_iff_ne_zero.2 h)

/-- The maps `p` and `p'` of the unit sphere are homotopic without zeros. -/
private def Deforms (p p' : E3 → E3) : Prop :=
  ∃ F : ℝ → E3 → E3, ContinuousOn (fun q : ℝ × E3 => F q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : E3) 1, F s u ≠ 0) ∧
    ∀ u ∈ sphere (0 : E3) 1, F 0 u = p u ∧ F 1 u = p' u

variable {p p' p'' : E3 → E3}

private theorem Deforms.trans (h : Deforms p p') (h' : Deforms p' p'') : Deforms p p'' := by
  classical
  obtain ⟨F, hF, hF0, hF1⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := h'
  refine ⟨fun s u => if s ≤ 1 / 2 then F (2 * s) u else G (2 * s - 1) u, ?_, fun s hs u hu => ?_,
    fun u hu => ?_⟩
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hq' : q.1 = 1 / 2 := frontier_le_subset_eq (f := fun q : ℝ × E3 => q.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hq.2
      rw [show 2 * q.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by norm_num, (hF1 _ hq.1.2).2,
        (hG1 _ hq.1.2).1]
    · refine hF.comp (f := fun q : ℝ × E3 => (2 * q.1, q.2)) (by fun_prop) fun q hq => ?_
      have hq' : q.1 ≤ 1 / 2 := (isClosed_le continuous_fst continuous_const).closure_subset hq.2
      exact ⟨⟨by linarith [hq.1.1.1], by linarith⟩, hq.1.2⟩
    · refine hG.comp (f := fun q : ℝ × E3 => (2 * q.1 - 1, q.2)) (by fun_prop) fun q hq => ?_
      have hq' : (1 : ℝ) / 2 ≤ q.1 := (isClosed_le continuous_const continuous_fst).closure_subset
        (closure_mono (fun z hz => (not_le.1 hz).le) hq.2 : q ∈ closure {z : ℝ × E3 | 1 / 2 ≤ z.1})
      exact ⟨⟨by linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩
  · by_cases h2 : s ≤ 1 / 2
    · simp only [h2, if_true]
      exact hF0 _ ⟨by linarith [hs.1], by linarith⟩ u hu
    · simp only [h2, if_false]
      exact hG0 _ ⟨by linarith [not_le.1 h2], by linarith [hs.2]⟩ u hu
  · constructor
    · norm_num
      exact (hF1 u hu).1
    · norm_num
      exact (hG1 u hu).2

private theorem Deforms.symm (h : Deforms p p') : Deforms p' p := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  refine ⟨fun s => F (1 - s), ?_, fun s hs => hF0 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    fun u hu => ⟨by simpa using (hF1 u hu).2, by simpa using (hF1 u hu).1⟩⟩
  refine hF.comp (f := fun q : ℝ × E3 => (1 - q.1, q.2)) (by fun_prop) fun q hq => ?_
  exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩

private theorem Deforms.of_eqOn (h : Deforms p p') {r r' : E3 → E3}
    (hr : EqOn p r (sphere 0 1)) (hr' : EqOn p' r' (sphere 0 1)) : Deforms r r' := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  exact ⟨F, hF, hF0, fun u hu => ⟨(hF1 u hu).1.trans (hr hu), (hF1 u hu).2.trans (hr' hu)⟩⟩

/-- A positive multiple of a map without zeros deforms to it. -/
private theorem deforms_smul {c : ℝ} (hc : 0 < c) (hp : ContinuousOn p (sphere 0 1))
    (hp0 : ∀ u ∈ sphere (0 : E3) 1, p u ≠ 0) : Deforms (fun u => c • p u) p := by
  refine ⟨fun s u => ((1 - s) * c + s) • p u, ?_, fun s hs u hu => smul_ne_zero ?_ (hp0 u hu),
    fun u _ => ⟨by simp, by simp⟩⟩
  · have h : Continuous fun q : ℝ × E3 => (1 - q.1) * c + q.1 := by fun_prop
    exact h.continuousOn.smul (hp.comp continuousOn_snd fun q hq => hq.2)
  · rcases hs.2.lt_or_eq with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hc) hs.1).ne'
    · simp [h]

/-- An invertible linear map of positive determinant deforms a map without zeros to itself. -/
private theorem deforms_comp_linear {L : E3 →L[ℝ] E3} (hL : 0 < L.det)
    (hp : ContinuousOn p (sphere 0 1)) (hp0 : ∀ u ∈ sphere (0 : E3) 1, p u ≠ 0) :
    Deforms (fun u => L (p u)) p := by
  obtain ⟨c, hc, hc0, hc1, hcd⟩ := L.exists_path_of_det_pos hL
  refine ⟨fun s u => c s (p u), ?_, fun s _ u hu h => hp0 u hu ?_, fun u _ =>
    ⟨by simp only [hc0], by simp only [hc1]; rfl⟩⟩
  · exact (hc.comp continuous_fst).continuousOn.clm_apply
      (hp.comp continuousOn_snd fun q hq => hq.2)
  · have hk : LinearMap.ker (c s : E3 →ₗ[ℝ] E3) = ⊥ :=
      (LinearMap.isUnit_iff_ker_eq_bot _).1
        (isUnit_of_det (hcd s))
    exact LinearMap.ker_eq_bot'.1 hk _ h

/-- Near a nondegenerate zero a map deforms, on small spheres, to its derivative. -/
private theorem deforms_derivative {f : E3 → E3} {a : E3} {G : E3 →L[ℝ] E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (closedBall a ρ)) (hG : HasFDerivAt f G a) (hdet : G.det ≠ 0)
    (ha : f a = 0) (hne : ∀ y ∈ closedBall a ρ, f y = 0 → y = a) :
    Deforms (fun u => f (a + ρ • u)) G := by
  classical
  have hGi : ∀ u, G u = 0 → u = 0 :=
    LinearMap.ker_eq_bot'.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1
      (isUnit_of_det hdet))
  have hmem : ∀ r ∈ Icc 0 ρ, ∀ u ∈ sphere (0 : E3) 1, a + r • u ∈ closedBall a ρ := by
    intro r hr u hu
    rw [mem_sphere_zero_iff_norm] at hu
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  have hne' : ∀ r ∈ Ioc 0 ρ, ∀ u ∈ sphere (0 : E3) 1, f (a + r • u) ≠ 0 := by
    intro r hr u hu h
    have h1 := hne _ (hmem r ⟨hr.1.le, hr.2⟩ u hu) h
    rw [add_eq_left, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hr.1.ne' h1
    · simp [h1] at hu
  refine Deforms.trans (p' := fun u => ρ⁻¹ • f (a + ρ • u)) (Deforms.symm (deforms_smul
    (inv_pos.2 hρ) (hf.comp (Continuous.continuousOn (by fun_prop))
      fun u hu => hmem ρ ⟨hρ.le, le_rfl⟩ u hu) (hne' ρ ⟨hρ, le_rfl⟩))) ?_
  let Q : ℝ → E3 → E3 := fun r u => if r = 0 then G u else r⁻¹ • f (a + r • u)
  refine ⟨fun s u => Q ((1 - s) * ρ) u, ?_, fun s hs u hu => ?_, fun u _ => ⟨?_, ?_⟩⟩
  · have hQ : ContinuousOn (fun q : ℝ × E3 => Q q.1 q.2) (Icc 0 ρ ×ˢ sphere 0 1) := by
      rintro ⟨r, u⟩ ⟨hr, hu⟩
      by_cases h0 : r = 0
      · subst h0
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hG).def (show 0 < ε / 2 by linarith)
        obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ho
        obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (G.continuous.continuousAt (x := u))
          (ε / 2) (by linarith)
        refine ⟨min δ δ₁, lt_min hδ hδ₁, fun {q} hq hd => ?_⟩
        obtain ⟨hq1, hq2⟩ := hq
        rw [Prod.dist_eq, max_lt_iff] at hd
        obtain ⟨hd1, hd2⟩ := hd
        have hG2 := hδ₁' (hd2.trans_le (min_le_right _ _))
        by_cases hq0 : q.1 = 0
        · simp only [Q, hq0, if_true]
          linarith
        · have hpos : 0 < q.1 := lt_of_le_of_ne hq1.1 (Ne.symm hq0)
          rw [mem_sphere_zero_iff_norm] at hq2
          have hn : ‖q.1 • q.2‖ = q.1 := by
            rw [norm_smul, hq2, mul_one, Real.norm_of_nonneg hpos.le]
          have h3 := hδ' (y := q.1 • q.2) (by
            rw [dist_zero_right, hn]
            rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hd1
            exact hd1.trans_le (min_le_left _ _))
          rw [ha, sub_zero, map_smul, hn] at h3
          have h4 : ‖q.1⁻¹ • f (a + q.1 • q.2) - G q.2‖ ≤ ε / 2 := by
            rw [show q.1⁻¹ • f (a + q.1 • q.2) - G q.2 =
              q.1⁻¹ • (f (a + q.1 • q.2) - q.1 • G q.2) by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul],
              norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
            linarith
          simp only [Q, hq0, if_false, if_true]
          rw [dist_eq_norm] at hG2 ⊢
          calc _ ≤ ‖q.1⁻¹ • f (a + q.1 • q.2) - G q.2‖ + ‖G q.2 - G u‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ε := by linarith
      · have h1 : ContinuousWithinAt (fun q : ℝ × E3 => q.1⁻¹ • f (a + q.1 • q.2))
            (Icc 0 ρ ×ˢ sphere 0 1) (r, u) :=
          (continuousAt_fst.inv₀ h0).continuousWithinAt.smul
            ((hf.comp (f := fun q : ℝ × E3 => a + q.1 • q.2) (by fun_prop)
              fun q hq => hmem q.1 hq.1 q.2 hq.2) (r, u) ⟨hr, hu⟩)
        refine h1.congr_of_eventuallyEq ?_ (if_neg h0)
        filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually_ne h0)] with q hq
        exact if_neg hq
    refine hQ.comp (f := fun q : ℝ × E3 => ((1 - q.1) * ρ, q.2)) (by fun_prop) fun q hq => ?_
    exact ⟨⟨mul_nonneg (by linarith [hq.1.2]) hρ.le, by nlinarith [hq.1.1]⟩, hq.2⟩
  · by_cases h : (1 - s) * ρ = 0
    · simp only [Q, h, if_true]
      exact fun h0 => by simp [hGi u h0] at hu
    · have hr : (1 - s) * ρ ∈ Ioc 0 ρ :=
        ⟨lt_of_le_of_ne (mul_nonneg (by linarith [hs.2]) hρ.le) (Ne.symm h), by nlinarith [hs.1]⟩
      simp only [Q, h, if_false]
      exact smul_ne_zero (inv_ne_zero h) (hne' _ hr u hu)
  · simp [Q, hρ.ne']
  · simp [Q]

section Band

variable {e : E3}

/-- The orthogonal part of a vector to the unit vector `e`. -/
private def perp (e u : E3) : E3 := u - ⟪u, e⟫ • e

/-- The factor by which the cap `t ≥ 1/2` of the sphere is widened. -/
private def widen (t : ℝ) : ℝ :=
  Real.sqrt (max 0 (4 * (4 * t - 2) / max (1 / 2) (1 + t)))

/-- The stretching of the cap `⟪u, e⟫ ≥ 1/2` of the sphere onto the whole sphere. -/
private def stretch (e u : E3) : E3 :=
  (4 * ⟪u, e⟫ - 3) • e + widen ⟪u, e⟫ • perp e u

/-- A map of the sphere given on two caps and on the band between them. -/
private def band (e : E3) (A B : E3 → E3) (P : ℝ → E3) (u : E3) : E3 :=
  if 1 / 2 ≤ ⟪u, e⟫ then A (stretch e u)
  else if ⟪u, e⟫ ≤ -(1 / 2) then B (-stretch e (-u)) else P ⟪u, e⟫

private theorem continuous_widen : Continuous widen := by
  have h : ∀ t : ℝ, max (1 / 2 : ℝ) (1 + t) ≠ 0 := fun t =>
    (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  unfold widen
  fun_prop (disch := exact h)

private theorem continuous_stretch : Continuous (stretch e) := by
  have := continuous_widen
  unfold stretch perp
  fun_prop

private theorem inner_perp (he : ‖e‖ = 1) (u : E3) : ⟪perp e u, e⟫ = 0 := by
  simp [perp, inner_sub_left, real_inner_smul_left, he]

private theorem inner_perp' (he : ‖e‖ = 1) (u : E3) : ⟪e, perp e u⟫ = 0 := by
  rw [real_inner_comm, inner_perp he]

private theorem perp_neg (u : E3) : perp e (-u) = -perp e u := by
  rw [perp, perp, inner_neg_left]; module

private theorem norm_perp_sq (he : ‖e‖ = 1) {u : E3} (hu : ‖u‖ = 1) :
    ‖perp e u‖ ^ 2 = 1 - ⟪u, e⟫ ^ 2 := by
  rw [perp, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, hu, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The stretching written for the lower cap. -/
private theorem neg_stretch_neg (u : E3) :
    -stretch e (-u) = (4 * ⟪u, e⟫ + 3) • e + widen (-⟪u, e⟫) • perp e u := by
  rw [stretch, inner_neg_left, perp_neg]
  module

private theorem norm_stretch (he : ‖e‖ = 1) {u : E3} (hu : ‖u‖ = 1) (ht : 1 / 2 ≤ ⟪u, e⟫) :
    ‖stretch e u‖ = 1 := by
  have h1 : ⟪u, e⟫ ≤ 1 := (real_inner_le_norm u e).trans (by simp [he, hu])
  have hw : widen ⟪u, e⟫ ^ 2 = 4 * (4 * ⟪u, e⟫ - 2) / (1 + ⟪u, e⟫) := by
    rw [widen, max_eq_right (show (1 / 2 : ℝ) ≤ 1 + ⟪u, e⟫ by linarith),
      Real.sq_sqrt (le_max_left _ _), max_eq_right (div_nonneg (by linarith) (by linarith))]
  have h2 : ‖stretch e u‖ ^ 2 = 1 := by
    rw [stretch, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_perp' he u,
      norm_smul, norm_smul, mul_pow, mul_pow, norm_perp_sq he hu, he, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hw]
    have : (1 : ℝ) + ⟪u, e⟫ ≠ 0 := by linarith
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h2, one_pow])

private theorem stretch_of_eq {u : E3} (ht : ⟪u, e⟫ = 1 / 2) : stretch e u = -e := by
  rw [stretch, ht]
  norm_num [widen]

private theorem mem_sphere_stretch (he : ‖e‖ = 1) {u : E3} (hu : u ∈ sphere (0 : E3) 1) :
    (1 / 2 ≤ ⟪u, e⟫ → stretch e u ∈ sphere (0 : E3) 1) ∧
      (⟪u, e⟫ ≤ -(1 / 2) → -stretch e (-u) ∈ sphere (0 : E3) 1) := by
  rw [mem_sphere_zero_iff_norm] at hu
  refine ⟨fun h => mem_sphere_zero_iff_norm.2 (norm_stretch he hu h), fun h => ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_neg]
  exact norm_stretch he (by rwa [norm_neg]) (by rw [inner_neg_left]; linarith)

/-- Maps given on the caps and the band are continuous when their pieces are and agree at the
edges. -/
private theorem continuousOn_band (he : ‖e‖ = 1) {A B : ℝ → E3 → E3} {P : ℝ → ℝ → E3}
    (hA : ContinuousOn (fun q : ℝ × E3 => A q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hB : ContinuousOn (fun q : ℝ × E3 => B q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hP : ContinuousOn (fun q : ℝ × ℝ => P q.1 q.2) (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)))
    (hAP : ∀ s ∈ Icc (0 : ℝ) 1, A s (-e) = P s (1 / 2))
    (hBP : ∀ s ∈ Icc (0 : ℝ) 1, B s e = P s (-(1 / 2))) :
    ContinuousOn (fun q : ℝ × E3 => band e (A q.1) (B q.1) (P q.1) q.2)
      (Icc 0 1 ×ˢ sphere 0 1) := by
  classical
  have hcl : Continuous fun q : ℝ × E3 => ⟪q.2, e⟫ := continuous_snd.inner continuous_const
  unfold band
  refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
  · have h1 : 1 / 2 = ⟪q.2, e⟫ := frontier_le_subset_eq (f := fun _ : ℝ × E3 => (1 / 2 : ℝ))
      (g := fun q : ℝ × E3 => ⟪q.2, e⟫) continuous_const hcl hq.2
    rw [if_neg (by rw [← h1]; norm_num), stretch_of_eq h1.symm, ← h1]
    exact hAP q.1 hq.1.1
  · refine hA.comp (f := fun q : ℝ × E3 => (q.1, stretch e q.2))
      (continuous_fst.prodMk (continuous_stretch.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1.1, (mem_sphere_stretch he hq.1.2).1 ?_⟩
    exact (isClosed_le continuous_const hcl).closure_subset hq.2
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h1 : ⟪q.2, e⟫ = -(1 / 2) := frontier_le_subset_eq (f := fun q : ℝ × E3 => ⟪q.2, e⟫)
        (g := fun _ => (-(1 / 2) : ℝ)) hcl continuous_const hq.2
      rw [stretch_of_eq (by rw [inner_neg_left, h1, neg_neg]), neg_neg, h1]
      exact hBP q.1 hq.1.1.1
    · refine hB.comp (f := fun q : ℝ × E3 => (q.1, -stretch e (-q.2)))
        (continuous_fst.prodMk
          (continuous_stretch.comp continuous_snd.neg).neg).continuousOn
        fun q hq => ⟨hq.1.1.1, (mem_sphere_stretch he hq.1.1.2).2 ?_⟩
      exact (isClosed_le hcl continuous_const).closure_subset hq.2
    · refine hP.comp (f := fun q : ℝ × E3 => (q.1, ⟪q.2, e⟫))
        (continuous_fst.prodMk hcl).continuousOn fun q hq => ⟨hq.1.1.1, ?_, ?_⟩
      · exact (isClosed_le continuous_const hcl).closure_subset
          (closure_mono (fun z hz => (not_le.1 hz).le) hq.2 :
            q ∈ closure {z : ℝ × E3 | -(1 / 2) ≤ ⟪z.2, e⟫})
      · exact (isClosed_le hcl continuous_const).closure_subset
          (closure_mono (fun z hz => (not_le.1 hz).le) hq.1.2 :
            q ∈ closure {z : ℝ × E3 | ⟪z.2, e⟫ ≤ 1 / 2})

/-- A map given on the caps and the band has no zeros when its pieces have none. -/
private theorem band_ne_zero (he : ‖e‖ = 1) {A B : E3 → E3} {P : ℝ → E3}
    (hA0 : ∀ v ∈ sphere (0 : E3) 1, A v ≠ 0) (hB0 : ∀ v ∈ sphere (0 : E3) 1, B v ≠ 0)
    (hP0 : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), P t ≠ 0) {u : E3} (hu : u ∈ sphere (0 : E3) 1) :
    band e A B P u ≠ 0 := by
  simp only [band]
  split_ifs with h1 h2
  · exact hA0 _ ((mem_sphere_stretch he hu).1 h1)
  · exact hB0 _ ((mem_sphere_stretch he hu).2 h2)
  · exact hP0 _ ⟨(not_le.1 h2).le, (not_le.1 h1).le⟩

/-- Two maps given on the caps and the band agree when their pieces do. -/
private theorem band_congr (he : ‖e‖ = 1) {A B A' B' : E3 → E3} {P P' : ℝ → E3}
    (hA : ∀ v ∈ sphere (0 : E3) 1, A v = A' v) (hB : ∀ v ∈ sphere (0 : E3) 1, B v = B' v)
    (hP : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), P t = P' t) :
    EqOn (band e A B P) (band e A' B' P') (sphere 0 1) := by
  intro u hu
  simp only [band]
  split_ifs with h1 h2
  · exact hA _ ((mem_sphere_stretch he hu).1 h1)
  · exact hB _ ((mem_sphere_stretch he hu).2 h2)
  · exact hP _ ⟨(not_le.1 h2).le, (not_le.1 h1).le⟩

/-- Maps given on the caps and the band deform when their pieces do, compatibly at the edges. -/
private theorem deforms_band (he : ‖e‖ = 1) {A B : ℝ → E3 → E3} {P : ℝ → ℝ → E3}
    (hA : ContinuousOn (fun q : ℝ × E3 => A q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hB : ContinuousOn (fun q : ℝ × E3 => B q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hP : ContinuousOn (fun q : ℝ × ℝ => P q.1 q.2) (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)))
    (hA0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ sphere (0 : E3) 1, A s v ≠ 0)
    (hB0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ sphere (0 : E3) 1, B s v ≠ 0)
    (hP0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), P s t ≠ 0)
    (hAP : ∀ s ∈ Icc (0 : ℝ) 1, A s (-e) = P s (1 / 2))
    (hBP : ∀ s ∈ Icc (0 : ℝ) 1, B s e = P s (-(1 / 2))) :
    Deforms (band e (A 0) (B 0) (P 0)) (band e (A 1) (B 1) (P 1)) :=
  ⟨fun s => band e (A s) (B s) (P s), continuousOn_band he hA hB hP hAP hBP,
    fun s hs _ hu => band_ne_zero he (hA0 s hs) (hB0 s hs) (hP0 s hs) hu, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A map that is even in the direction `e` is null-homotopic. -/
private theorem deforms_const_of_even (he : ‖e‖ = 1) (hp : ContinuousOn p (sphere 0 1))
    (hp0 : ∀ u ∈ sphere (0 : E3) 1, p u ≠ 0)
    (heven : ∀ u ∈ sphere (0 : E3) 1, p (u - (2 * ⟪u, e⟫) • e) = p u) :
    Deforms p fun _ => p e := by
  let U : ℝ → E3 → E3 := fun s u =>
    Real.sqrt (1 - (1 - s) ^ 2 * (1 - ⟪u, e⟫ ^ 2)) • e + (1 - s) • perp e u
  have hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : E3) 1, U s u ∈ sphere (0 : E3) 1 := by
    intro s hs u hu
    rw [mem_sphere_zero_iff_norm] at hu ⊢
    have h1 : 0 ≤ 1 - ⟪u, e⟫ ^ 2 := by rw [← norm_perp_sq he hu]; positivity
    have h2 : (1 - s) ^ 2 * (1 - ⟪u, e⟫ ^ 2) ≤ 1 := by
      have : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      nlinarith [sq_nonneg ⟪u, e⟫]
    have h3 : ‖U s u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_perp' he u,
        norm_smul, norm_smul, mul_pow, mul_pow, norm_perp_sq he hu, he,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h3, one_pow])
  refine ⟨fun s u => p (U s u), ?_, fun s hs u hu => hp0 _ (hU s hs u hu), fun u hu => ⟨?_, ?_⟩⟩
  · exact hp.comp (f := fun q : ℝ × E3 => U q.1 q.2)
      (Continuous.continuousOn (by simp only [U, perp]; fun_prop)) fun q hq => hU _ hq.1 _ hq.2
  · have e1 : U 0 u = |⟪u, e⟫| • e + perp e u := by
      simp only [U, sub_zero, one_pow, one_mul, one_smul, sub_sub_cancel]
      rw [Real.sqrt_sq_eq_abs]
    show p (U 0 u) = p u
    rcases abs_choice ⟪u, e⟫ with h | h
    · rw [e1, h, perp, add_sub_cancel]
    · rw [e1, h]
      have : -⟪u, e⟫ • e + perp e u = u - (2 * ⟪u, e⟫) • e := by rw [perp]; module
      rw [this]
      exact heven u hu
  · simp [U]

/-- A map of two caps that are mirror images and a constant band is even. -/
private theorem band_reflect (he : ‖e‖ = 1) {R : E3 →L[ℝ] E3} {G : E3 →L[ℝ] E3} {q : E3}
    (hR : ∀ v, R v = v - (2 * ⟪v, e⟫) • e) (u : E3) :
    band e (fun v => G v) (fun v => G (R v)) (fun _ => q) (u - (2 * ⟪u, e⟫) • e) =
      band e (fun v => G v) (fun v => G (R v)) (fun _ => q) u := by
  have ht : ⟪u - (2 * ⟪u, e⟫) • e, e⟫ = -⟪u, e⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hw : perp e (u - (2 * ⟪u, e⟫) • e) = perp e u := by
    rw [perp, perp, ht]; module
  have hflip : ∀ (z : E3), R (-stretch e (-z)) =
      (4 * -⟪z, e⟫ - 3) • e + widen (-⟪z, e⟫) • perp e z := fun z => by
    rw [hR, neg_stretch_neg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perp he, real_inner_self_eq_norm_sq, he]
    module
  simp only [band, hflip]
  simp only [stretch, ht, hw, neg_neg]
  by_cases h1 : 1 / 2 ≤ ⟪u, e⟫
  · rw [if_neg (show ¬ 1 / 2 ≤ -⟪u, e⟫ by linarith),
      if_pos (show -⟪u, e⟫ ≤ -(1 / 2) by linarith), if_pos h1]
  · by_cases h2 : ⟪u, e⟫ ≤ -(1 / 2)
    · rw [if_pos (show 1 / 2 ≤ -⟪u, e⟫ by linarith), if_neg h1, if_pos h2]
    · rw [if_neg (show ¬ 1 / 2 ≤ -⟪u, e⟫ by linarith [not_le.1 h2]),
        if_neg (show ¬ -⟪u, e⟫ ≤ -(1 / 2) by linarith [not_le.1 h1]), if_neg h1, if_neg h2]

end Band

/-- Derivatives of opposite signs deform to each other after a reflection. -/
private theorem deforms_reflect {R G₁ G₂ : E3 →L[ℝ] E3} (hRdet : R.det = -1)
    (hdet : G₁.det * G₂.det < 0) : Deforms G₂ fun v => G₁ (R v) := by
  have hd1 : G₁.det ≠ 0 := fun h => by simp [h] at hdet
  have hdd : (G₁.comp R).det = -G₁.det := by
    show LinearMap.det ((G₁ : E3 →ₗ[ℝ] E3) ∘ₗ (R : E3 →ₗ[ℝ] E3)) = _
    rw [LinearMap.det_comp]
    show G₁.det * R.det = _
    rw [hRdet, mul_neg_one]
  have hu : IsUnit ((G₁.comp R : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) :=
    isUnit_of_det (by rw [show LinearMap.det _ = -G₁.det from hdd]; simpa)
  obtain ⟨J, hJ⟩ := hu
  let L : E3 →L[ℝ] E3 := G₂.comp (LinearMap.toContinuousLinearMap (↑J⁻¹ : E3 →ₗ[ℝ] E3))
  have hJd : LinearMap.det (↑J⁻¹ : E3 →ₗ[ℝ] E3) * (-G₁.det) = 1 := by
    rw [← hdd]
    show LinearMap.det _ * LinearMap.det _ = 1
    rw [← hJ, ← map_mul, Units.inv_mul, map_one]
  have hLd : 0 < L.det := by
    show 0 < LinearMap.det ((G₂ : E3 →ₗ[ℝ] E3) ∘ₗ (↑J⁻¹ : E3 →ₗ[ℝ] E3))
    rw [LinearMap.det_comp]
    show 0 < G₂.det * _
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_self_pos.2 hd1]
  refine (deforms_comp_linear hLd (p := fun v => G₁ (R v)) (by fun_prop) fun v hv h => ?_).of_eqOn
    (fun v _ => ?_) fun v _ => rfl
  · have h' := LinearMap.ker_eq_bot'.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1
      (⟨J, hJ⟩ : IsUnit ((G₁.comp R : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3))) v h
    simp [h'] at hv
  · show G₂ ((↑J⁻¹ : E3 →ₗ[ℝ] E3) (G₁ (R v))) = G₂ v
    rw [show G₁ (R v) = (↑J : E3 →ₗ[ℝ] E3) v by rw [hJ]; rfl, ← Module.End.mul_apply,
      Units.inv_mul]
    rfl

/-- A loop without zeros in `ℝ³` contracts keeping its ends, as `S²` is simply connected. -/
private theorem exists_loop_contraction {γ : ℝ → E3} {q : E3} (hγc : ContinuousOn γ (Icc (-2) 2))
    (hγ0 : ∀ x ∈ Icc (-2 : ℝ) 2, γ x ≠ 0) (hloop : γ 2 = q ∧ γ (-2) = q) :
    ∃ K : ℝ → ℝ → E3,
      ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2) (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), K s t ≠ 0) ∧
      (∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), K 0 t = γ (4 * t) ∧ K 1 t = q) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, K s (1 / 2) = q ∧ K s (-(1 / 2)) = q := by
  have hq0 : q ≠ 0 := hloop.1 ▸ hγ0 2 ⟨by norm_num, le_rfl⟩
  have hSm : ∀ y : E3, y ≠ 0 → ‖y‖⁻¹ • y ∈ sphere (0 : E3) 1 := fun y hy => by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hback : ∀ y : E3, y ≠ 0 → ‖y‖ • (‖y‖⁻¹ • y) = y := fun y hy => by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have harg : ∀ x : unitInterval, (4 * (x : ℝ) - 2) ∈ Icc (-2 : ℝ) 2 := fun x =>
    ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have hγc' : Continuous fun x : unitInterval => γ (4 * (x : ℝ) - 2) :=
    hγc.comp_continuous (by fun_prop) harg
  let q' : sphere (0 : E3) 1 := ⟨‖q‖⁻¹ • q, hSm q hq0⟩
  let loop : Path q' q' :=
    { toFun := fun x => ⟨‖γ (4 * (x : ℝ) - 2)‖⁻¹ • γ (4 * (x : ℝ) - 2), hSm _ (hγ0 _ (harg x))⟩
      continuous_toFun := ((hγc'.norm.inv₀ fun x =>
        norm_ne_zero_iff.2 (hγ0 _ (harg x))).smul hγc').subtype_mk _
      source' := by
        refine Subtype.ext ?_
        show ‖γ (4 * (0 : ℝ) - 2)‖⁻¹ • γ (4 * (0 : ℝ) - 2) = ‖q‖⁻¹ • q
        rw [show (4 * (0 : ℝ) - 2) = -2 by norm_num, hloop.2]
      target' := by
        refine Subtype.ext ?_
        show ‖γ (4 * (1 : ℝ) - 2)‖⁻¹ • γ (4 * (1 : ℝ) - 2) = ‖q‖⁻¹ • q
        rw [show (4 * (1 : ℝ) - 2) = 2 by norm_num, hloop.1] }
  have : SimplyConnectedSpace (sphere (0 : E3) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  obtain ⟨Hp⟩ := SimplyConnectedSpace.paths_homotopic loop (Path.refl q')
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : ∀ x, x ∈ Icc (0 : ℝ) 1 → ((pr x : unitInterval) : ℝ) = x := fun x hx => by
    simp [pr, projIcc_of_mem _ hx]
  let D : ℝ → ℝ → E3 := fun s t => ((Hp (pr s, pr (t + 1 / 2)) : sphere (0 : E3) 1) : E3)
  have hDc : Continuous fun z : ℝ × ℝ => D z.1 z.2 :=
    continuous_subtype_val.comp (Hp.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp (continuous_snd.add continuous_const))))
  refine ⟨fun s t => ((1 - s) * ‖γ (4 * t)‖ + s * ‖q‖) • D s t,
    ?_, fun s hs t ht => smul_ne_zero ?_ ?_, fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · refine (?_ : ContinuousOn (fun z : ℝ × ℝ => (1 - z.1) * ‖γ (4 * z.2)‖ + z.1 * ‖q‖)
      _).smul hDc.continuousOn
    exact ((continuousOn_const.sub continuousOn_fst).mul (hγc.comp (by fun_prop)
      fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩).norm).add
      (continuousOn_fst.mul continuousOn_const)
  · have ha : 0 < ‖γ (4 * t)‖ :=
      norm_pos_iff.2 (hγ0 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rcases hs.1.eq_or_lt with h | h
    · subst h; simpa using ha.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) ha.le)
        (mul_pos h (norm_pos_iff.2 hq0))).ne'
  · exact ne_zero_of_mem_unit_sphere (Hp (pr s, pr (t + 1 / 2)))
  · have hD : D 0 t = ‖γ (4 * t)‖⁻¹ • γ (4 * t) := by
      simp only [D]
      rw [show pr 0 = 0 from Subtype.ext (hpr 0 ⟨le_rfl, zero_le_one⟩), Hp.apply_zero]
      show ‖γ (4 * ((pr (t + 1 / 2) : unitInterval) : ℝ) - 2)‖⁻¹ • γ _ = _
      rw [hpr _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        show 4 * (t + 1 / 2) - 2 = 4 * t by ring]
    simp only [hD, sub_zero, one_mul, zero_mul, add_zero]
    exact hback _ (hγ0 (4 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have hD : D 1 t = ‖q‖⁻¹ • q := by
      simp only [D]
      rw [show pr 1 = 1 from Subtype.ext (hpr 1 ⟨zero_le_one, le_rfl⟩), Hp.apply_one]
      rfl
    simp only [hD, sub_self, zero_mul, zero_add, one_mul]
    exact hback q hq0
  · have hD : D s (1 / 2) = ‖q‖⁻¹ • q := by
      simp only [D]
      rw [show pr (1 / 2 + 1 / 2) = 1 from Subtype.ext (by rw [hpr _ (by norm_num)]; norm_num),
        Path.Homotopy.target]
    simp only [hD, show (4 : ℝ) * (1 / 2) = 2 by norm_num, hloop.1, ← add_mul, sub_add_cancel,
      one_mul]
    exact hback q hq0
  · have hD : D s (-(1 / 2)) = ‖q‖⁻¹ • q := by
      simp only [D]
      rw [show pr (-(1 / 2) + 1 / 2) = 0 from Subtype.ext (by rw [hpr _ (by norm_num)]; norm_num),
        Path.Homotopy.source]
    simp only [hD, show (4 : ℝ) * -(1 / 2) = -2 by norm_num, hloop.2, ← add_mul, sub_add_cancel,
      one_mul]
    exact hback q hq0

/-- The sphere pushed onto the two small spheres and the segment between them: it stays in the
ball and, off the axis, keeps a non-negative multiple of the orthogonal part. -/
private theorem push_mem {e : E3} (he : ‖e‖ = 1) {u : E3} (hu : u ∈ sphere (0 : E3) 1) :
    let Φ := band e (fun v => e + (1 / 2 : ℝ) • v) (fun v => -e + (1 / 2 : ℝ) • v)
      (fun t => t • e)
    ‖Φ u‖ ≤ 3 ∧ Φ u ≠ e ∧ Φ u ≠ -e ∧
      (∃ k : ℝ, 0 ≤ k ∧ ⟪Φ u, perp e u⟫ = k * ‖perp e u‖ ^ 2) ∧
      (perp e u = 0 → Φ u = (3 / 2 : ℝ) • u) := by
  intro Φ
  have h2e : ‖e + e‖ = 2 := by rw [← two_smul ℝ e, norm_smul, he]; norm_num
  have hlow : ∀ z : E3, ‖z‖ = 1 → ∀ a : E3, ‖a‖ = 1 → ‖a + a‖ = 2 →
      ‖a + (1 / 2 : ℝ) • z‖ ≤ 3 ∧ a + (1 / 2 : ℝ) • z ≠ a ∧ a + (1 / 2 : ℝ) • z ≠ -a := by
    intro z hz a ha h2a
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hz, ha]
      norm_num
    · rw [add_eq_left, smul_eq_zero] at h
      rcases h with h | h
      · norm_num at h
      · simp [h] at hz
    · have h' : (1 / 2 : ℝ) • z = -(a + a) := by rw [eq_sub_of_add_eq' h]; abel
      have := congrArg norm h'
      rw [norm_smul, hz, norm_neg, h2a] at this
      norm_num at this
  have hax : perp e u = 0 → u = ⟪u, e⟫ • e ∧ |⟪u, e⟫| = 1 := fun h => by
    have h1 : u = ⟪u, e⟫ • e := sub_eq_zero.1 h
    refine ⟨h1, ?_⟩
    have h2 := congrArg norm h1
    rwa [norm_smul, he, mul_one, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 hu, eq_comm] at h2
  simp only [Φ, band]
  split_ifs with ha hb
  · obtain ⟨h1, h2, h3⟩ :=
      hlow _ (mem_sphere_zero_iff_norm.1 ((mem_sphere_stretch he hu).1 ha)) e he h2e
    refine ⟨h1, h2, h3, ⟨1 / 2 * widen ⟪u, e⟫, mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩,
      fun h => ?_⟩
    · simp only [stretch, inner_add_left, real_inner_smul_left, inner_perp' he,
        real_inner_self_eq_norm_sq]
      ring
    · obtain ⟨h4, h5⟩ := hax h
      rw [abs_of_nonneg (by linarith)] at h5
      rw [stretch, h, smul_zero, add_zero, h5, show u = e by rw [h4, h5, one_smul]]
      module
  · obtain ⟨h1, h2, h3⟩ :=
      hlow _ (mem_sphere_zero_iff_norm.1 ((mem_sphere_stretch he hu).2 hb)) (-e)
        (by rwa [norm_neg]) (by rwa [← neg_add, norm_neg])
    refine ⟨h1, fun h => h3 (h.trans (neg_neg e).symm), h2, ⟨1 / 2 * widen (-⟪u, e⟫), mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _), ?_⟩, fun h => ?_⟩
    · simp only [neg_stretch_neg, inner_add_left, inner_neg_left, real_inner_smul_left,
        inner_perp' he, real_inner_self_eq_norm_sq]
      ring
    · obtain ⟨h4, h5⟩ := hax h
      rw [abs_of_nonpos (by linarith)] at h5
      rw [neg_stretch_neg, h, smul_zero, add_zero, show ⟪u, e⟫ = -1 by linarith,
        show u = -e by rw [h4, show ⟪u, e⟫ = -1 by linarith]; simp]
      module
  · rw [not_le] at ha hb
    have hn : ‖⟪u, e⟫ • e‖ < 1 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    refine ⟨by linarith, fun h => ?_, fun h => ?_, ⟨0, le_rfl, ?_⟩, fun h => ?_⟩
    · simp [h, he] at hn
    · simp [h, he] at hn
    · rw [real_inner_smul_left, inner_perp' he, mul_zero, zero_mul]
    · have h2 := (hax h).2
      rcases (abs_eq zero_le_one).1 h2 with h3 | h3 <;> linarith

/-- Pushing the big sphere onto the small ones deforms the map. -/
private theorem deforms_push {e : E3} (he : ‖e‖ = 1) {f : E3 → E3}
    (hf : ContinuousOn f (closedBall 0 3))
    (hne : ∀ y ∈ closedBall (0 : E3) 3, f y = 0 → y = e ∨ y = -e) :
    Deforms (fun u => f ((3 : ℝ) • u)) (band e (fun v => f (e + (1 / 2 : ℝ) • v))
      (fun v => f (-e + (1 / 2 : ℝ) • v)) fun t => f (t • e)) := by
  let Φ : E3 → E3 := band e (fun v => e + (1 / 2 : ℝ) • v) (fun v => -e + (1 / 2 : ℝ) • v)
    fun t => t • e
  have hΦc : ContinuousOn Φ (sphere (0 : E3) 1) :=
    (continuousOn_band he (A := fun _ v => e + (1 / 2 : ℝ) • v)
      (B := fun _ v => -e + (1 / 2 : ℝ) • v) (P := fun _ t => t • e)
      (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => by module)
      (fun _ _ => by module)).comp (f := fun u : E3 => ((0 : ℝ), u)) (by fun_prop)
      fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : E3) 1,
      (1 - s) • ((3 : ℝ) • u) + s • Φ u ∈ closedBall (0 : E3) 3 := fun s hs u hu => by
    refine (convex_closedBall (0 : E3) 3) ?_ (mem_closedBall_zero_iff.2 (push_mem he hu).1)
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hu]
    norm_num
  refine ⟨fun s u => f ((1 - s) • ((3 : ℝ) • u) + s • Φ u), ?_, fun s hs u hu h => ?_,
    fun u hu => ⟨by simp, ?_⟩⟩
  · refine hf.comp ?_ fun z hz => hmem z.1 hz.1 z.2 hz.2
    have h1 : Continuous fun z : ℝ × E3 => (1 - z.1) • ((3 : ℝ) • z.2) := by fun_prop
    exact h1.continuousOn.add (continuousOn_fst.smul (hΦc.comp continuousOn_snd fun z hz => hz.2))
  · obtain ⟨-, hΦe, hΦe', ⟨k, hk, hkw⟩, hax⟩ := push_mem he hu
    have hz := hne _ (hmem s hs u hu) h
    by_cases hw : perp e u = 0
    · have hn : ‖(1 - s) • ((3 : ℝ) • u) + s • Φ u‖ = 1 := by
        rcases hz with hz | hz <;> rw [hz] <;> simp [he]
      rw [show Φ u = (3 / 2 : ℝ) • u from hax hw, smul_smul, smul_smul, ← add_smul, norm_smul,
        mem_sphere_zero_iff_norm.1 hu, mul_one,
        Real.norm_of_nonneg (by linarith [hs.1, hs.2])] at hn
      linarith [hs.2]
    · have h0 : ⟪(1 - s) • ((3 : ℝ) • u) + s • Φ u, perp e u⟫ = 0 := by
        rcases hz with hz | hz <;> rw [hz] <;> simp [inner_perp' he]
      have huw : ⟪u, perp e u⟫ = ‖perp e u‖ ^ 2 := by
        have hud : u = ⟪u, e⟫ • e + perp e u := by rw [perp, add_sub_cancel]
        refine (congrArg (⟪·, perp e u⟫) hud).trans ?_
        rw [inner_add_left, real_inner_smul_left, inner_perp' he, mul_zero, zero_add,
          real_inner_self_eq_norm_sq]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        show ⟪Φ u, perp e u⟫ = k * ‖perp e u‖ ^ 2 from hkw, huw] at h0
      have hwp : 0 < ‖perp e u‖ ^ 2 := by positivity
      rcases hs.2.lt_or_eq with h1 | h1
      · nlinarith [mul_pos (sub_pos.2 h1) hwp, mul_nonneg (mul_nonneg hs.1 hk) hwp.le]
      · subst h1
        rw [sub_self, zero_smul, zero_add, one_smul] at hz
        exact hz.elim hΦe hΦe'
  · simp only [sub_self, zero_smul, one_smul, zero_add, Φ, band]
    split_ifs <;> rfl

/-- The null-homotopy of the normalised case: the zeros are `e` and `-e`. -/
private theorem deforms_const_of_two_zeros {e : E3} (he : ‖e‖ = 1) {f : E3 → E3}
    (hf : ContinuousOn f (closedBall 0 3))
    (hne : ∀ y ∈ closedBall (0 : E3) 3, f y = 0 → y = e ∨ y = -e)
    (h1 : f e = 0) (h2 : f (-e) = 0) {G₁ G₂ : E3 →L[ℝ] E3} (hG1 : HasFDerivAt f G₁ e)
    (hG2 : HasFDerivAt f G₂ (-e)) (hdet : G₁.det * G₂.det < 0) :
    ∃ c : E3, Deforms (fun u => f ((3 : ℝ) • u)) fun _ => c := by
  classical
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hd1 : G₁.det ≠ 0 := fun h => by simp [h] at hdet
  have hd2 : G₂.det ≠ 0 := fun h => by simp [h] at hdet
  have h2e : ‖e + e‖ = 2 := by rw [← two_smul ℝ e, norm_smul, he]; norm_num
  have hne' : ‖-e‖ = 1 := by rwa [norm_neg]
  -- the two small balls
  have hin : ∀ a : E3, ‖a‖ = 1 → closedBall a (1 / 2) ⊆ closedBall (0 : E3) 3 := fun a ha y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y a
    linarith
  have hu1 : ∀ y ∈ closedBall e (1 / 2), f y = 0 → y = e := fun y hy h =>
    (hne y (hin e he hy) h).resolve_right fun h' => by
      rw [h', mem_closedBall, dist_eq_norm, ← neg_add', norm_neg, h2e] at hy
      norm_num at hy
  have hu2 : ∀ y ∈ closedBall (-e) (1 / 2), f y = 0 → y = -e := fun y hy h =>
    (hne y (hin (-e) hne' hy) h).resolve_left fun h' => by
      rw [h', mem_closedBall, dist_eq_norm, sub_neg_eq_add, h2e] at hy
      norm_num at hy
  -- the reflection
  let R : E3 →L[ℝ] E3 := ((ℝ ∙ e)ᗮ.reflection.toLinearEquiv.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have hR : ∀ v, R v = v - (2 * ⟪v, e⟫) • e := fun v => by
    show (ℝ ∙ e)ᗮ.reflection v = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
    simp only [Real.ringHom_apply, one_pow, div_one, neg_sub, real_inner_comm e v]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hRdet : R.det = -1 := by
    show LinearMap.det ((ℝ ∙ e)ᗮ.reflection.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton he0, pow_one]
  have hRe : R e = -e := by rw [hR, real_inner_self_eq_norm_sq, he]; module
  obtain ⟨H1, hH1, hH10, hH1e⟩ := deforms_derivative (by norm_num : (0 : ℝ) < 1 / 2)
    (hf.mono (hin e he)) hG1 hd1 h1 hu1
  obtain ⟨H2, hH2, hH20, hH2e⟩ := (deforms_derivative (by norm_num : (0 : ℝ) < 1 / 2)
    (hf.mono (hin (-e) hne')) hG2 hd2 h2 hu2).trans (deforms_reflect hRdet hdet)
  have hes : e ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 he
  have hnes : -e ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 hne'
  -- the segment, lengthened by the traces of the two base points
  let γ : ℝ → E3 := fun x => if 1 ≤ x then H1 (min 1 (x - 1)) (-e)
    else if x ≤ -1 then H2 (min 1 (-x - 1)) e else f ((x / 2) • e)
  have hγc : ContinuousOn γ (Icc (-2) 2) := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
    · have hx1 : (1 : ℝ) = x := frontier_le_subset_eq (f := fun _ : ℝ => (1 : ℝ)) (g := id)
        continuous_const continuous_id hx.2
      subst hx1
      rw [if_neg (by norm_num), sub_self, min_eq_right zero_le_one, (hH1e _ hnes).1]
      refine congrArg f ?_
      module
    · refine hH1.comp (f := fun x : ℝ => (min 1 (x - 1), -e)) (by fun_prop) fun x hx => ?_
      have : (1 : ℝ) ≤ x := (isClosed_le continuous_const continuous_id).closure_subset hx.2
      exact ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, hnes⟩
    · refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
      · have hx1 : x = (-1 : ℝ) := frontier_le_subset_eq (f := id) (g := fun _ : ℝ => (-1 : ℝ))
          continuous_id continuous_const hx.2
        subst hx1
        rw [neg_neg, sub_self, min_eq_right zero_le_one, (hH2e _ hes).1]
        refine congrArg f ?_
        module
      · refine hH2.comp (f := fun x : ℝ => (min 1 (-x - 1), e)) (by fun_prop) fun x hx => ?_
        have : x ≤ (-1 : ℝ) := (isClosed_le continuous_id continuous_const).closure_subset hx.2
        exact ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, hes⟩
      · refine hf.comp (f := fun x : ℝ => (x / 2) • e) (by fun_prop) fun x hx => ?_
        rw [mem_closedBall_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hx.1.1.1, hx.1.1.2]
  have hγ0 : ∀ x ∈ Icc (-2 : ℝ) 2, γ x ≠ 0 := by
    intro x hx
    simp only [γ]
    split_ifs with ha hb
    · exact hH10 _ ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩ _ hnes
    · exact hH20 _ ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩ _ hes
    · intro h0
      rw [not_le] at ha hb
      have hxn : ‖(x / 2) • e‖ < 1 := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      rcases hne _ (mem_closedBall_zero_iff.2 (by linarith)) h0 with h | h <;>
        · rw [h] at hxn
          simp [he] at hxn
  have hγp : ∀ s ∈ Icc (0 : ℝ) 1, γ (1 + s) = H1 s (-e) ∧ γ (-1 - s) = H2 s e := by
    intro s hs
    refine ⟨?_, ?_⟩
    · simp only [γ, if_pos (show (1 : ℝ) ≤ 1 + s by linarith [hs.1]), add_sub_cancel_left,
        min_eq_right hs.2]
    · simp only [γ, if_neg (show ¬(1 : ℝ) ≤ -1 - s by linarith [hs.1]),
        if_pos (show -1 - s ≤ (-1 : ℝ) by linarith [hs.1]), show -(-1 - s) - 1 = s by ring,
        min_eq_right hs.2]
  have hloop : γ 2 = G₁ (-e) ∧ γ (-2) = G₁ (-e) := by
    obtain ⟨ha, hb⟩ := hγp 1 ⟨zero_le_one, le_rfl⟩
    norm_num at ha hb
    exact ⟨ha.trans (hH1e _ hnes).2, hb.trans ((hH2e _ hes).2.trans (congrArg G₁ hRe))⟩
  -- the small spheres, then the loop
  have hstage1 := deforms_band he (A := H1) (B := H2) (P := fun s t => γ ((1 + s) * (2 * t)))
    hH1 hH2 (hγc.comp (f := fun z : ℝ × ℝ => (1 + z.1) * (2 * z.2)) (by fun_prop) fun z hz =>
      ⟨by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2], by nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]⟩)
    hH10 hH20 (fun s hs t ht => hγ0 _ ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2],
      by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩)
    (fun s hs => by rw [← (hγp s hs).1]; ring_nf)
    (fun s hs => by rw [← (hγp s hs).2]; ring_nf)
  obtain ⟨K, hK, hK0, hK1, hKe⟩ := exists_loop_contraction hγc hγ0 hloop
  have hA0 : ∀ v ∈ sphere (0 : E3) 1, G₁ v ≠ 0 := fun v hv =>
    (hH1e v hv).2 ▸ hH10 1 ⟨zero_le_one, le_rfl⟩ v hv
  have hB0 : ∀ v ∈ sphere (0 : E3) 1, G₁ (R v) ≠ 0 := fun v hv h =>
    hH20 1 ⟨zero_le_one, le_rfl⟩ v hv ((hH2e v hv).2.trans h)
  have hstage2 := deforms_band he (A := fun _ v => G₁ v) (B := fun _ v => G₁ (R v)) (P := K)
    (by fun_prop) (by fun_prop) hK (fun _ _ => hA0) (fun _ _ => hB0) hK0
    (fun s hs => (hKe s hs).1.symm) (fun s hs => by rw [(hKe s hs).2, hRe])
  -- the last map is even
  have hq0 : G₁ (-e) ≠ 0 := hA0 _ hnes
  have hlast : ContinuousOn (band e (fun v => G₁ v) (fun v => G₁ (R v)) fun _ => G₁ (-e))
      (sphere 0 1) :=
    (continuousOn_band he (A := fun _ v => G₁ v) (B := fun _ v => G₁ (R v))
      (P := fun _ _ => G₁ (-e)) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => rfl)
      (fun _ _ => by rw [hRe])).comp (f := fun u : E3 => ((0 : ℝ), u)) (by fun_prop)
      fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩
  have hstage3 := deforms_const_of_even he hlast (fun u hu => band_ne_zero he hA0 hB0
    (fun _ _ => hq0) hu) fun u _ => band_reflect he hR u
  refine ⟨_, (deforms_push he hf hne).trans ((hstage1.of_eqOn (band_congr he
    (fun v hv => (hH1e v hv).1) (fun v hv => (hH2e v hv).1) fun t ht => ?_) (band_congr he
    (fun v hv => (hH1e v hv).2) (fun v hv => (hH2e v hv).2) fun t ht =>
      (show γ ((1 + 1) * (2 * t)) = K 0 t by rw [(hK1 t ht).1]; ring_nf))).trans
    ((hstage2.of_eqOn (fun _ _ => rfl) (band_congr he (fun _ _ => rfl) (fun _ _ => rfl)
      fun t ht => (hK1 t ht).2)).trans hstage3))⟩
  show γ ((1 + 0) * (2 * t)) = f (t • e)
  simp only [γ]
  split_ifs with ha hb
  · have htt : t = 1 / 2 := le_antisymm ht.2 (by linarith)
    rw [htt, show min (1 : ℝ) ((1 + 0) * (2 * (1 / 2)) - 1) = 0 by norm_num, (hH1e _ hnes).1]
    refine congrArg f ?_
    module
  · have htt : t = -(1 / 2) := le_antisymm (by linarith) ht.1
    rw [htt, show min (1 : ℝ) (-((1 + 0) * (2 * -(1 / 2))) - 1) = 0 by norm_num, (hH2e _ hes).1]
    refine congrArg f ?_
    module
  · congr 2
    ring

/-- **Two zeros of opposite sign cancel.**  A map of the closed ball of radius `3 ‖n‖` about `m`
whose only zeros are `m + n` and `m - n`, with derivatives of determinants of opposite signs,
agrees on the boundary sphere with a map of the ball without zeros. -/
theorem exists_extension_ne_zero {g : E3 → E3} {m n : E3} (hn : n ≠ 0)
    (hg : ContinuousOn g (closedBall m (3 * ‖n‖)))
    (hg0 : ∀ y ∈ closedBall m (3 * ‖n‖), g y = 0 → y = m + n ∨ y = m - n)
    (h1 : g (m + n) = 0) (h2 : g (m - n) = 0) {G₁ G₂ : E3 →L[ℝ] E3}
    (hG1 : HasFDerivAt g G₁ (m + n)) (hG2 : HasFDerivAt g G₂ (m - n))
    (hdet : G₁.det * G₂.det < 0) :
    ∃ h : E3 → E3, ContinuousOn h (closedBall m (3 * ‖n‖)) ∧
      (∀ y ∈ closedBall m (3 * ‖n‖), h y ≠ 0) ∧ EqOn h g (sphere m (3 * ‖n‖)) := by
  classical
  set δ := ‖n‖
  have hδ : 0 < δ := norm_pos_iff.2 hn
  set e : E3 := δ⁻¹ • n
  have he : ‖e‖ = 1 := by simp [e, δ, norm_smul, hδ.ne']
  have hde : δ • e = n := by simp [e, smul_smul, hδ.ne']
  let f : E3 → E3 := fun z => g (m + δ • z)
  have hsub : MapsTo (fun z => m + δ • z) (closedBall (0 : E3) 3) (closedBall m (3 * δ)) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  have hfd : ∀ (a : E3) (G : E3 →L[ℝ] E3), HasFDerivAt g G (m + δ • a) →
      HasFDerivAt f (δ • G) a := fun a G hG => by
    have := hG.comp a (((hasFDerivAt_id a).const_smul δ).const_add m)
    refine this.congr_fderiv ?_
    ext v
    simp
  have hdetδ : ∀ G : E3 →L[ℝ] E3, (δ • G).det = δ ^ 3 * G.det := fun G => by
    show LinearMap.det (δ • (G : E3 →ₗ[ℝ] E3)) = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  obtain ⟨c, F, hF, hF0, hF1⟩ := deforms_const_of_two_zeros he (f := f)
    (hg.comp (by fun_prop) hsub)
    (fun z hz h => by
      rcases hg0 _ (hsub hz) h with h' | h'
      · left
        rw [← hde] at h'
        exact smul_right_injective E3 hδ.ne' (add_left_cancel h')
      · right
        rw [← hde, sub_eq_add_neg, ← smul_neg] at h'
        exact smul_right_injective E3 hδ.ne' (add_left_cancel h'))
    (by simpa [f, hde] using h1) (by simpa [f, hde, sub_eq_add_neg] using h2)
    (hfd e G₁ (by rw [hde]; exact hG1))
    (hfd (-e) G₂ (by rw [smul_neg, hde, ← sub_eq_add_neg]; exact hG2))
    (by
      rw [hdetδ, hdetδ]
      nlinarith [mul_neg_of_pos_of_neg (pow_pos hδ 6) hdet])
  let h : E3 → E3 := fun y =>
    if ‖y - m‖ ≤ 3 * δ / 2 then c else F (2 * (1 - ‖y - m‖ / (3 * δ))) (‖y - m‖⁻¹ • (y - m))
  have hs : ∀ y ∈ closedBall m (3 * δ), 3 * δ / 2 ≤ ‖y - m‖ →
      2 * (1 - ‖y - m‖ / (3 * δ)) ∈ Icc (0 : ℝ) 1 ∧
        ‖y - m‖⁻¹ • (y - m) ∈ sphere (0 : E3) 1 := by
    intro y hy hy'
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 : ‖y - m‖ / (3 * δ) ≤ 1 := (div_le_one (by linarith)).2 hy
    have h2 : 1 / 2 ≤ ‖y - m‖ / (3 * δ) := (le_div_iff₀ (by linarith)).2 (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]⟩
  refine ⟨h, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hcn : Continuous fun y : E3 => ‖y - m‖ := by fun_prop
    refine ContinuousOn.if (fun y hy => ?_) continuousOn_const ?_
    · have h1 : ‖y - m‖ = 3 * δ / 2 := frontier_le_subset_eq (f := fun y : E3 => ‖y - m‖)
        (g := fun _ => 3 * δ / 2) hcn continuous_const hy.2
      rw [h1, show 2 * (1 - 3 * δ / 2 / (3 * δ)) = 1 by field_simp; ring,
        ← h1, (hF1 _ (hs y hy.1 h1.ge).2).2]
    · have hle : ∀ y ∈ closure {y : E3 | ¬ ‖y - m‖ ≤ 3 * δ / 2}, 3 * δ / 2 ≤ ‖y - m‖ :=
        fun y hy => (isClosed_le continuous_const hcn).closure_subset
          (closure_mono (fun z hz => (not_le.1 hz).le) hy :
            y ∈ closure {z : E3 | 3 * δ / 2 ≤ ‖z - m‖})
      refine hF.comp ((Continuous.continuousOn (by fun_prop)).prodMk ?_) fun y hy =>
        ⟨(hs y hy.1 (hle y hy.2)).1, (hs y hy.1 (hle y hy.2)).2⟩
      exact (hcn.continuousOn.inv₀ fun y hy => (by linarith [hle y hy.2] : (0:ℝ) < ‖y - m‖).ne').smul
        (Continuous.continuousOn (by fun_prop))
  · simp only [h]
    split_ifs with hc
    · have h1 := hF0 1 ⟨zero_le_one, le_rfl⟩ e (mem_sphere_zero_iff_norm.2 he)
      rwa [(hF1 e (mem_sphere_zero_iff_norm.2 he)).2] at h1
    · exact hF0 _ (hs y hy (not_le.1 hc).le).1 _ (hs y hy (not_le.1 hc).le).2
  · rw [mem_sphere, dist_eq_norm] at hy
    simp only [h, if_neg (show ¬ ‖y - m‖ ≤ 3 * δ / 2 by rw [hy]; linarith)]
    rw [hy, show 2 * (1 - 3 * δ / (3 * δ)) = 0 by field_simp; ring,
      (hF1 _ (by simp [norm_smul, hy, abs_of_pos hδ]; field_simp)).1]
    simp only [f, smul_smul]
    congr 1
    rw [show δ * (3 * (3 * δ)⁻¹) = 1 by field_simp, one_smul, add_sub_cancel]

end TwoZeros
