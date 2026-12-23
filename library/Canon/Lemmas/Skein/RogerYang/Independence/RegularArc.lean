/-
Regular simple arcs of a surface and their extensions beyond their ends.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Regular arcs

A regular arc is a smooth embedding of a closed interval with velocity nowhere zero.  It extends
beyond both ends to a regular arc on a larger interval: in a chart at an end it is extended by
Seeley's theorem, and a short extension does not meet the rest of the arc.

## Main definitions

* `Skein.RogerYang.IsRegularArc γ a b`: the regular arcs.

## Main statements

* `Skein.RogerYang.IsRegularArc.exists_extension`: the extension beyond both ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- The map `γ` is a smooth injective curve on `[a, b]` with nonzero velocity. -/
structure IsRegularArc (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- The interval is not trivial. -/
  lt : a < b
  /-- The curve is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc a b)
  /-- The velocity is not zero. -/
  mfderivWithin_ne_zero : ∀ t ∈ Icc a b,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc a b) t (1 : ℝ) ≠ 0
  /-- The curve is injective. -/
  injOn : InjOn γ (Icc a b)

variable {γ : ℝ → M} {a b : ℝ}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A regular arc in an affine parameter. -/
theorem IsRegularArc.comp_affine (h : IsRegularArc γ a b) {c d a' b' : ℝ} (hab' : a' < b')
    (hc : c ≠ 0) (hm : MapsTo (fun t => c * t + d) (Icc a' b') (Icc a b)) :
    IsRegularArc (fun t => γ (c * t + d)) a' b' := by
  have hA : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c * t + d :=
    (contDiff_const.mul contDiff_id |>.add contDiff_const).contMDiff
  refine ⟨hab', h.contMDiffOn.comp hA.contMDiffOn hm, fun t ht h0 => ?_,
    fun s hs t ht e => mul_left_cancel₀ hc (by linarith [h.injOn (hm hs) (hm ht) e])⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a' b') t :=
    (uniqueDiffOn_Icc hab' t ht).uniqueMDiffWithinAt
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 2) (g := γ)
    (f := fun t : ℝ => c * t + d) t ((h.contMDiffOn _ (hm ht)).mdifferentiableWithinAt (by simp))
    (hA.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt hm hu
  have hd : HasDerivAt (fun t : ℝ => c * t + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  rw [mfderivWithin_eq_fderivWithin, hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc hab' t ht)] at hcomp
  have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => γ (c * t + d)) (Icc a' b') t (1 : ℝ) =
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc a b) (c * t + d)
      (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) at h1
  rw [h0, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at h1
  refine h.mfderivWithin_ne_zero _ (hm ht) ?_
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc a b) (c * t + d)
  have h2 : (0 : EuclideanSpace ℝ (Fin 2)) = D c := h1
  have h3 : D c = c • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  show D 1 = 0
  exact (smul_eq_zero.1 (h2.trans h3).symm).resolve_left hc

omit [IsManifold (𝓡 2) ∞ M] in
/-- A regular arc backwards. -/
theorem IsRegularArc.neg (h : IsRegularArc γ a b) : IsRegularArc (fun t => γ (-t)) (-b) (-a) := by
  simpa using h.comp_affine (c := -1) (d := 0) (a' := -b) (b' := -a) (neg_lt_neg h.lt) (by norm_num)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- A regular arc extends beyond its first end. -/
theorem IsRegularArc.exists_extension_left [T2Space M] (h : IsRegularArc γ a b) :
    ∃ (a' : ℝ) (K : ℝ → M), a' < a ∧ IsRegularArc K a' b ∧ EqOn K γ (Icc a b) := by
  have hab := h.lt
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) (γ a)
  obtain ⟨δ, hδ, hδb, hsrc⟩ : ∃ δ > 0, δ ≤ b - a ∧ ∀ t ∈ Icc a (a + δ), γ t ∈ e.source := by
    have hc := (h.contMDiffOn.continuousOn a (left_mem_Icc.2 hab.le)).preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (mem_chart_source _ _))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hc
    refine ⟨min (δ / 2) (b - a), lt_min (half_pos hδ) (sub_pos.2 hab), min_le_right _ _,
      fun t ht => hball ⟨?_, ht.1, by linarith [ht.2, min_le_right (δ / 2) (b - a)]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_left (δ / 2) (b - a)]
  have hδsub : Icc a (a + δ) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have heγ : ContDiffOn ℝ ∞ (e ∘ γ) (Icc a (a + δ)) :=
    ((contMDiffOn_chart (x := γ a)).comp (h.contMDiffOn.mono hδsub) hsrc).contDiffOn
  obtain ⟨g₂, hg₂, hg₂e⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) (V := EuclideanSpace ℝ (Fin 2)) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ (show a < a + δ by linarith) (f := fun q => e (γ q.2))
    (heγ.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg₂
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => g₂ (0, t)
  have hg : ContDiff ℝ ∞ g := hg₂.comp (contDiff_const.prodMk contDiff_id)
  have hge : ∀ t ∈ Icc a (a + δ), g t = e (γ t) := fun t ht => hg₂e 0 trivial t ht
  have hga : g a = e (γ a) := hge a (left_mem_Icc.2 (by linarith))
  have htarget : g a ∈ e.target := hga ▸ e.map_source (mem_chart_source _ _)
  have hg' : deriv g a ≠ 0 := by
    intro h0
    have ha : a ∈ Icc a (a + δ) := left_mem_Icc.2 (by linarith)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a (a + δ)) a :=
      (uniqueDiffOn_Icc (by linarith) a ha).uniqueMDiffWithinAt
    have hγa : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc a b) a :=
      (h.contMDiffOn a (left_mem_Icc.2 hab.le)).mdifferentiableWithinAt (by simp)
    refine h.mfderivWithin_ne_zero a (left_mem_Icc.2 hab.le) ?_
    rw [← mfderivWithin_subset hδsub hu hγa,
      mfderivWithin_congr (f := e.symm ∘ g) (fun t ht => by
        rw [Function.comp_apply, hge t ht, e.left_inv (hsrc t ht)]) (by
        rw [Function.comp_apply, hga, e.left_inv (mem_chart_source _ _)]),
      mfderiv_comp_mfderivWithin a ((contMDiffOn_chart_symm.contMDiffAt
        (e.open_target.mem_nhds htarget)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        ((hg.differentiable (by simp) a).mdifferentiableAt.mdifferentiableWithinAt) hu,
      mfderivWithin_eq_fderivWithin, (hg.differentiable (by simp) a).fderivWithin
        (uniqueDiffOn_Icc (by linarith) a ha)]
    show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (g a) (fderiv ℝ g a 1) = 0
    rw [show fderiv ℝ g a 1 = 0 from h0]
    exact map_zero _
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg'
  have hg'c : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hg.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget))
    ((ℓ.continuous.comp hg'c).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hℓ)))
  set r₁ := min (r / 2) δ
  have hr₁ : 0 < r₁ := lt_min (half_pos hr) hδ
  have hball : ∀ t ∈ Icc (a - r₁) (a + r₁), g t ∈ e.target ∧ ℓ (deriv g t) ≠ 0 := fun t ht =>
    hrball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (r / 2) δ, half_lt_self hr])
  have hginj : InjOn g (Icc (a - r₁) (a + r₁)) := by
    have hinj : InjOn (ℓ ∘ g) (Icc (a - r₁) (a + r₁)) := by
      have hd : ∀ t, HasDerivAt (ℓ ∘ g) (ℓ (deriv g t)) t := fun t =>
        ℓ.hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt
      intro s hs t ht est
      by_contra hst
      rcases lt_or_gt_of_ne hst with hlt | hlt
      · obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hlt
          (fun x _ => (hd x).continuousAt.continuousWithinAt) est fun x _ => hd x
        exact (hball u ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩).2 hu0
      · obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hlt
          (fun x _ => (hd x).continuousAt.continuousWithinAt) est.symm fun x _ => hd x
        exact (hball u ⟨ht.1.trans hu.1.le, hu.2.le.trans hs.2⟩).2 hu0
    exact fun s hs t ht est => hinj hs ht (congrArg ℓ est)
  -- stay away from the rest of the arc
  obtain ⟨η, hη, hηr, haway⟩ : ∃ η > 0, η ≤ r₁ ∧
      ∀ t ∈ Icc (a - η) a, e.symm (g t) ∉ γ '' Icc (a + r₁) b := by
    have hcl : IsClosed (γ '' Icc (a + r₁) b) :=
      (isCompact_Icc.image_of_continuousOn
        (h.contMDiffOn.continuousOn.mono (Icc_subset_Icc (by linarith) le_rfl))).isClosed
    have hna : γ a ∉ γ '' Icc (a + r₁) b := by
      rintro ⟨t, ht, e'⟩
      have := h.injOn ⟨(by linarith [ht.1] : a ≤ t), ht.2⟩ (left_mem_Icc.2 hab.le) e'
      linarith [ht.1]
    have hc : ContinuousAt (fun t => e.symm (g t)) a :=
      (e.continuousAt_symm htarget).comp hg.continuous.continuousAt
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1
      (hc.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds (by
        rw [hga, e.left_inv (mem_chart_source _ _)]; exact hna)))
    refine ⟨min (η / 2) r₁, lt_min (half_pos hη) hr₁, min_le_right _ _, fun t ht => hb ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (η / 2) r₁, half_lt_self hη]
  set K : ℝ → M := fun t => if a ≤ t then γ t else e.symm (g t)
  have hKl : ∀ t ∈ Icc (a - r₁) (a + r₁), K t = e.symm (g t) := fun t ht => by
    by_cases hat : a ≤ t
    · have htδ : t ∈ Icc a (a + δ) := ⟨hat, ht.2.trans (by linarith [min_le_right (r / 2) δ])⟩
      simp only [K, if_pos hat, hge t htδ, e.left_inv (hsrc t htδ)]
    · simp only [K, if_neg hat]
  have hKγ : EqOn K γ (Icc a b) := fun t ht => if_pos ht.1
  have hab' : a - η < b := by linarith
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ K (Icc (a - η) b) := by
    intro t ht
    rcases lt_or_ge t (a + r₁ / 2) with htl | htl
    · have htr : t ∈ Icc (a - r₁) (a + r₁) := ⟨by linarith [ht.1], by linarith⟩
      refine (ContMDiffAt.comp t ((contMDiffOn_chart_symm (x := γ a)).contMDiffAt
        (e.open_target.mem_nhds (hball t htr).1)) hg.contMDiff.contMDiffAt).contMDiffWithinAt
          |>.congr_of_eventuallyEq ?_ (hKl t htr)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show t < a + r₁ by linarith))] with u hu hu'
      exact hKl u ⟨by linarith [hu.1], (mem_Iio.1 hu').le⟩
    · have hat : a < t := by linarith
      have hmem : Icc a b ∈ 𝓝[Icc (a - η) b] t := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with u hu hu'
        exact ⟨(mem_Ioi.1 hu').le, hu.2⟩
      refine ((h.contMDiffOn t ⟨hat.le, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        ?_ (hKγ ⟨hat.le, ht.2⟩)
      filter_upwards [hmem] with u hu using hKγ hu
  refine ⟨a - η, K, by linarith, ⟨hab', hsm, fun t ht h0 => ?_, ?_⟩, hKγ⟩
  · rcases le_or_gt a t with hat | hat
    · refine h.mfderivWithin_ne_zero t ⟨hat, ht.2⟩ ?_
      rw [mfderivWithin_congr (fun u hu => (hKγ hu).symm) (hKγ ⟨hat, ht.2⟩).symm,
        mfderivWithin_subset (Icc_subset_Icc (by linarith) le_rfl)
          (uniqueDiffOn_Icc hab t ⟨hat, ht.2⟩).uniqueMDiffWithinAt
          ((hsm t ht).mdifferentiableWithinAt (by simp))]
      exact h0
    · have htr : t ∈ Icc (a - r₁) (a + r₁) := ⟨by linarith [ht.1], by linarith⟩
      have hts : t ∈ Icc (a - η) a := ⟨ht.1, hat.le⟩
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (a - η) a) t :=
        (uniqueDiffOn_Icc (by linarith) t hts).uniqueMDiffWithinAt
      have hsub : Icc (a - η) a ⊆ Icc (a - η) b := Icc_subset_Icc le_rfl hab.le
      have hKd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) K (Icc (a - η) b) t :=
        (hsm t ht).mdifferentiableWithinAt (by simp)
      have hKs : K t ∈ e.source := by rw [hKl t htr]; exact e.map_target (hball t htr).1
      have hcomp := mfderiv_comp_mfderivWithin (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) t
        (((contMDiffOn_chart (x := γ a)).contMDiffAt (e.open_source.mem_nhds hKs)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (hKd.mono hsub) hu
      rw [mfderivWithin_congr (f₁ := e ∘ K) (f := g) (fun u hu => by
          have hur : u ∈ Icc (a - r₁) (a + r₁) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [Function.comp_apply, hKl u hur, e.right_inv (hball u hur).1]) (by
          rw [Function.comp_apply, hKl t htr, e.right_inv (hball t htr).1]),
        mfderivWithin_eq_fderivWithin, (hg.differentiable (by simp) t).fderivWithin
          (uniqueDiffOn_Icc (by linarith) t hts), mfderivWithin_subset hsub hu hKd] at hcomp
      refine (hball t htr).2 ?_
      have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
      change fderiv ℝ g t 1 = mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (K t)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) K (Icc (a - η) b) t (1 : ℝ)) at h1
      rw [h0] at h1
      have h2 : deriv g t = 0 := h1.trans (map_zero _)
      rw [h2, map_zero]
  · intro s hs t ht est
    have key : ∀ u ∈ Icc (a - η) b, u ∈ Icc (a - r₁) (a + r₁) ∨ u ∈ Icc (a + r₁) b := fun u hu => by
      rcases le_or_gt u (a + r₁) with hu' | hu'
      · exact Or.inl ⟨by linarith [hu.1], hu'⟩
      · exact Or.inr ⟨hu'.le, hu.2⟩
    have cross : ∀ u ∈ Icc (a - η) b, ∀ w ∈ Icc (a + r₁) b, K u = K w → u = w := by
      intro u hu w hw e'
      have hwab : w ∈ Icc a b := ⟨by linarith [hw.1], hw.2⟩
      rw [hKγ hwab] at e'
      by_cases hua : a ≤ u
      · rw [hKγ ⟨hua, hu.2⟩] at e'
        exact h.injOn ⟨hua, hu.2⟩ hwab e'
      · refine absurd (mem_image_of_mem γ hw) ?_
        rw [← e']
        simp only [K, if_neg hua]
        exact haway u ⟨hu.1, (not_le.1 hua).le⟩
    rcases key t ht with ht' | ht'
    · rcases key s hs with hs' | hs'
      · rw [hKl s hs', hKl t ht'] at est
        exact hginj hs' ht' (e.symm.injOn (hball s hs').1 (hball t ht').1 est)
      · exact (cross t ht s hs' est.symm).symm
    · exact cross s hs t ht' est

/-- **A regular arc extends beyond both ends.** -/
theorem IsRegularArc.exists_extension [T2Space M] (h : IsRegularArc γ a b) :
    ∃ (a' b' : ℝ) (K : ℝ → M), a' < a ∧ b < b' ∧ IsRegularArc K a' b' ∧ EqOn K γ (Icc a b) := by
  obtain ⟨a', K, ha', hK, hKγ⟩ := h.exists_extension_left
  obtain ⟨c, K', hc, hK', hK'K⟩ := hK.neg.exists_extension_left
  refine ⟨a', -c, fun t => K' (-t), ha', by linarith, by simpa using hK'.neg, fun t ht => ?_⟩
  rw [← hKγ ht]
  have hmem : -t ∈ Icc (-b) (-a') := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using hK'K hmem

end Skein.RogerYang

end
