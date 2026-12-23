/-
The direction in which an annulus in `R(γ)` leaves a boundary curve of a decomposing surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Regions
import Canon.Lemmas.Sutured.NiceSurface.Proofs.Direction
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.TriangleDiscSign

/-!
# The ends of an annulus in `R(γ)`

An annulus that is embedded in a component of `R(γ)` and one end of which is a boundary curve of a
decomposing surface contains one side of this curve.  If it runs in the direction of the curve, then
it preserves the orientation of the boundary of the manifold exactly when this is the positive side.

## Main results

* `Sutured.NiceSurface.exists_forall_mem_range`, `Sutured.NiceSurface.eventually_notMem_range`: the
  annulus contains one side of the curve.
* `Sutured.NiceSurface.preservesOrientationAt_iff`: which side this is.
* `Sutured.NiceSurface.preservesOrientationAt_swapEnds_iff`,
  `Sutured.NiceSurface.preservesOrientationAt_halfTurn_iff`: the annulus from its other end.
-/

open Set Function Filter Topology FloerAnalysis Manifold.BoundaryStatement
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Sutured.NiceSurface

open TraceClass GoodSurface Checks.CurveSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [cs : ChartedSpace E2 ((𝓡∂ 3).boundary M)] [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M)]
  {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary M)}

/-- A positive plane preserves the orientation of the boundary. -/
theorem preservesOrientationAt_plane (hcs : ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) {q : ℂ → M} (hq : IsPositivePlane o q) {U : Set ℂ}
    (hU : IsOpen U) (hi : InjOn q U) {z : ℂ} (hz : z ∈ U) :
    Surface.PreservesOrientationAt oB
      (fun w => (⟨q w, hq.mem_boundary w⟩ : (𝓡∂ 3).boundary M)) z := by
  obtain ⟨y, rfl⟩ : ∃ y, conj y = z := ⟨conj z, Complex.conj_conj z⟩
  set g : ℂ → (𝓡∂ 3).boundary M := fun w => ⟨q w, hq.mem_boundary w⟩
  have hgs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g := fun w =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) hcs).2 (hq.contMDiff w)
  have hgi : InjOn g U := fun a ha b hb h => hi ha hb (congrArg Subtype.val h)
  refine (BordismPresentation.preservesOrientationAt_or_conj (by simp) oB hU
    hgs.continuous.continuousOn hgi hz).resolve_right fun hconj => ?_
  rw [Complex.conj_conj] at hconj
  have hgc : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ conj) y :=
    (hgs.comp Complex.conjCLE.contDiff.contMDiff).mdifferentiableAt (by simp)
  -- the differential
  have hD : ∀ v : ℂ, (insertZero 3 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ conj) y v : E2) : E3) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (conj y) (starRingEnd ℂ v) := fun v => by
    refine (Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) cs hcs ((g ∘ conj) y)
      _).symm.trans ?_
    have hval : MDifferentiableAt (𝓡 2) (𝓡∂ 3)
        (Subtype.val : (𝓡∂ 3).boundary M → M) ((g ∘ conj) y) :=
      ((Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs) _).mdifferentiableAt (by simp)
    have h1 := (hval.hasMFDerivAt.comp y hgc.hasMFDerivAt).mfderiv
    have h2 := (((hq.contMDiff (conj y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      Complex.conjCLE.hasFDerivAt.hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun (h1.symm.trans h2) v
  have hDi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ conj) y) := fun v w h => by
    have h1 := (hD v).symm.trans ((congrArg (fun r : E2 => (insertZero 3 r : E3)) h).trans (hD w))
    exact (starRingEnd ℂ).injective (hq.injective_mfderiv _ h1)
  have hDb : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ conj) y) := by
    let G : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (g ∘ conj) y
    exact ⟨hDi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (G : ℂ →ₗ[ℝ] E2)) (by simp [Complex.finrank_real_complex])).1 hDi⟩
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (hq.mem_boundary (conj y))
  let n : E3 := ν
  have hn : 0 < (-n) 0 := by
    have h1 : n 0 < 0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ ν).1 hν).2
    simpa using h1
  have h1 := (isPositiveFrame_iff_det _ _).1
    (BorderedFloer.isPositiveFrame_of_preservesOrientationAt hcs hoB hconj hgc hDb hn)
  rw [hD, hD] at h1
  have h2 := (isPositiveFrame_iff_det _ _).1 (hq.positive (conj y) ν hν)
  let D : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) q (conj y)
  have h3 : spaceDet ![-n, D (conj Complex.I), D (conj 1)] = -spaceDet ![n, D 1, D Complex.I] := by
    rw [Complex.conj_I, map_neg, map_one]
    simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
    ring
  have h4 := h1.trans_eq (congrArg (_ * ·) h3)
  rw [mul_neg] at h4
  exact lt_asymm (neg_pos.1 h4) h2

end Plane

section Band

variable {X : Type} [TopologicalSpace X] {u : Circle × ℝ → X} {e : C(Circle × unitInterval, X)}
  {ψ : Circle ≃ₜ Circle}

/-- Near an end that is the middle circle of a band an annulus runs on one side of the band. -/
theorem exists_endBand (hu : IsOpenEmbedding u) (he : IsEmbedding e)
    (h0 : ∀ z, e (z, 0) = u (ψ z, 0)) :
    ∃ (η : unitInterval) (K : C(Circle × unitInterval, Circle × ℝ)) (ε : ℤˣ), 0 < η ∧
      (∀ p, u (K p) = e (p.1, η * p.2)) ∧ ∀ p, p.2 ≠ 0 → 0 < ((ε : ℤ) : ℝ) * (K p).2 := by
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : unitInterval))) (hu.isOpen_range.preimage e.continuous) (by
      rintro ⟨z, s⟩ ⟨-, hs⟩
      obtain rfl : s = 0 := hs
      exact ⟨_, (h0 z).symm⟩)
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  have hm : min (r / 2) 1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
  let η : unitInterval := ⟨min (r / 2) 1, hm⟩
  have hη : 0 < η := show (0 : ℝ) < min (r / 2) 1 by positivity
  have hK : ∀ p : Circle × unitInterval, e (p.1, η * p.2) ∈ range u := fun p => by
    refine hAB ⟨hA (mem_univ _), hrB ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : ((η * p.2 : unitInterval) : ℝ) ≤ r / 2 :=
      (mul_le_of_le_one_right hm.1 p.2.2.2).trans (min_le_left _ _)
    have h2 : (0 : ℝ) ≤ (η * p.2 : unitInterval) := (η * p.2).2.1
    rw [Icc.coe_zero, sub_zero, abs_of_nonneg h2]
    linarith
  choose K hK using hK
  have hKc : Continuous K := by
    rw [hu.isInducing.continuous_iff]
    exact (e.continuous.comp (by fun_prop)).congr fun p => (hK p).symm
  have hne : ∀ p : Circle × unitInterval, p.2 ≠ 0 → (K p).2 ≠ 0 := fun p hp h => by
    have h1 : e (p.1, η * p.2) = e (ψ.symm (K p).1, 0) := by
      rw [← hK, h0, ψ.apply_symm_apply, ← h]
    exact hp ((mul_eq_zero.1 (congrArg Prod.snd (he.injective h1))).resolve_left hη.ne')
  have hP : IsPreconnected {p : Circle × unitInterval | p.2 ≠ 0} := by
    have h1 : {p : Circle × unitInterval | p.2 ≠ 0} = univ ×ˢ Ioi 0 := by
      ext p
      simp [unitInterval.pos_iff_ne_zero]
    rw [h1]
    exact isPreconnected_univ.prod isPreconnected_Ioi
  have hc : ContinuousOn (fun p => (K p).2) {p : Circle × unitInterval | p.2 ≠ 0} :=
    (continuous_snd.comp hKc).continuousOn
  have h1 : ((1, 1) : Circle × unitInterval) ∈ {p : Circle × unitInterval | p.2 ≠ 0} :=
    one_ne_zero
  rcases lt_or_gt_of_ne (hne (1, 1) h1) with h | h
  · refine ⟨η, ⟨K, hKc⟩, -1, hη, hK, fun p hp => ?_⟩
    by_contra hn
    obtain ⟨p', hp', h2⟩ := hP.intermediate_value h1 hp hc ⟨h.le, by simpa using hn⟩
    exact hne p' hp' h2
  · refine ⟨η, ⟨K, hKc⟩, 1, hη, hK, fun p hp => ?_⟩
    by_contra hn
    obtain ⟨p', hp', h2⟩ := hP.intermediate_value hp h1 hc ⟨by simpa using hn, h.le⟩
    exact hne p' hp' h2

variable {η : unitInterval} {K : C(Circle × unitInterval, Circle × ℝ)} {ε : ℤˣ}

/-- The end in the coordinates of the band. -/
theorem endBand_zero (hu : IsOpenEmbedding u) (h0 : ∀ z, e (z, 0) = u (ψ z, 0))
    (hK : ∀ p, u (K p) = e (p.1, η * p.2)) (z : Circle) : K (z, 0) = (ψ z, 0) :=
  hu.injective (by rw [hK, mul_zero, h0])

/-- An annulus contains the side of the band on which it runs near its end. -/
theorem exists_forall_mem_range [T2Space X] (hu : IsOpenEmbedding u) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})) (h0 : ∀ z, e (z, 0) = u (ψ z, 0))
    (hη : 0 < η) (hK : ∀ p, u (K p) = e (p.1, η * p.2))
    (hε : ∀ p, p.2 ≠ 0 → 0 < ((ε : ℤ) : ℝ) * (K p).2) :
    ∃ a > 0, ∀ p : Circle × ℝ, 0 < ((ε : ℤ) : ℝ) * p.2 → |p.2| < a → u p ∈ range e := by
  have hP : IsClosed (e '' {p | p.2 = 1}) :=
    ((isClosed_singleton.preimage continuous_snd).isCompact.image e.continuous).isClosed
  have hPu : ∀ z, u (z, 0) ∉ e '' {p | p.2 = 1} := by
    rintro z ⟨p, hp, hpz⟩
    have h1 : e p = e (ψ.symm z, 0) := by rw [hpz, h0, ψ.apply_symm_apply]
    have h2 : p.2 = 0 := congrArg Prod.snd (he.injective h1)
    exact zero_ne_one (h2.symm.trans hp)
  obtain ⟨a, ha, -, haP⟩ := exists_subset_interior_compl_band hu.continuous hP hPu
  refine ⟨a, ha, fun p hp hpa => ?_⟩
  have hH : IsPreconnected {p : Circle × ℝ | 0 < ((ε : ℤ) : ℝ) * p.2 ∧ |p.2| < a} := by
    have h1 : IsPreconnected {t : ℝ | 0 < ((ε : ℤ) : ℝ) * t ∧ |t| < a} := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · convert isPreconnected_Ioo (a := (0 : ℝ)) (b := a) using 1
        ext t
        simp only [Units.val_one, Int.cast_one, one_mul, mem_ofPred_eq, mem_Ioo]
        exact and_congr_right fun h => by rw [abs_of_pos h]
      · convert isPreconnected_Ioo (a := -a) (b := (0 : ℝ)) using 1
        ext t
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          mem_ofPred_eq, mem_Ioo, neg_pos]
        exact ⟨fun h => ⟨by linarith [abs_of_neg h.1, h.2], h.1⟩,
          fun h => ⟨h.2, by linarith [abs_of_neg h.2, h.1]⟩⟩
    convert (isPreconnected_univ (α := Circle)).prod h1 using 1
    ext q
    simp
  refine image_subset_range e {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}
    ((hH.image u hu.continuous.continuousOn).subset_left_of_subset_union hopen
      (isCompact_range e.continuous).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) ?_ ?_ ⟨p, ⟨hp, hpa⟩, rfl⟩)
  · rintro _ ⟨q, ⟨hq, hqa⟩, rfl⟩
    by_cases hqe : u q ∈ range e
    · obtain ⟨⟨z, s⟩, hzs⟩ := hqe
      refine .inl ⟨(z, s), ⟨lt_of_le_of_ne s.2.1 fun h => ?_,
        lt_of_le_of_ne s.2.2 fun h => ?_⟩, hzs⟩
      · obtain rfl : s = 0 := Subtype.ext h.symm
        have h1 : q.2 = 0 := (congrArg Prod.snd (hu.injective ((h0 z).symm.trans hzs))).symm
        rw [h1, mul_zero] at hq
        exact lt_irrefl _ hq
      · exact interior_subset (haP ⟨(z, s), Subtype.ext h, hzs⟩) ⟨q, hqa, rfl⟩
    · exact .inr hqe
  · have hlim : Tendsto (fun s : unitInterval => |(K (1, s)).2|) (𝓝 0) (𝓝 0) := by
      have h1 : Continuous fun s : unitInterval => |(K (1, s)).2| := by fun_prop
      simpa [endBand_zero hu h0 hK] using h1.tendsto 0
    have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, one_pos⟩
    have hev : ∀ᶠ s in 𝓝[>] (0 : unitInterval), (|(K (1, s)).2| < a ∧ s < 1) ∧ 0 < s :=
      (((hlim.eventually_lt_const ha).and (eventually_lt_nhds one_pos)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨s, ⟨hs, hs1⟩, hs0'⟩ := hev.exists
    refine ⟨u (K (1, s)), ⟨K (1, s), ⟨hε _ hs0'.ne', hs⟩, rfl⟩, (1, η * s), ⟨?_, ?_⟩,
      (hK (1, s)).symm⟩
    · exact mul_pos hη hs0'
    · exact (mul_le_of_le_one_left s.2.1 η.2.2).trans_lt hs1

/-- An annulus does not meet the other side of the band near its end. -/
theorem eventually_notMem_range (hu : IsOpenEmbedding u) (he : IsEmbedding e)
    (h0 : ∀ z, e (z, 0) = u (ψ z, 0)) (hη : 0 < η) (hK : ∀ p, u (K p) = e (p.1, η * p.2))
    (hε : ∀ p, p.2 ≠ 0 → 0 < ((ε : ℤ) : ℝ) * (K p).2) (z : Circle) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), u (z, -((ε : ℤ) : ℝ) * s) ∉ range e := by
  have hN : {p : Circle × unitInterval | p.2 < η} ∈ 𝓝 (ψ.symm z, (0 : unitInterval)) :=
    (isOpen_Iio.preimage continuous_snd).mem_nhds hη
  rw [he.isInducing.nhds_eq_comap] at hN
  obtain ⟨W, hW, hWN⟩ := hN
  rw [h0, ψ.apply_symm_apply] at hW
  have hlim : Tendsto (fun s : ℝ => u (z, -((ε : ℤ) : ℝ) * s)) (𝓝 0) (𝓝 (u (z, 0))) := by
    have h1 : Continuous fun s : ℝ => u (z, -((ε : ℤ) : ℝ) * s) := hu.continuous.comp (by fun_prop)
    simpa using h1.tendsto 0
  filter_upwards [(hlim.mono_left nhdsWithin_le_nhds) hW, self_mem_nhdsWithin] with s hs hs0
  rintro ⟨⟨z', s'⟩, h⟩
  have h1 : s' < η := hWN (show e (z', s') ∈ W from h ▸ hs)
  have h1' : (s' : ℝ) < η := h1
  have hη' : (0 : ℝ) < η := hη
  let t : unitInterval := ⟨s' / η, div_nonneg s'.2.1 η.2.1, (div_le_one hη').2 h1'.le⟩
  have ht : η * t = s' := Subtype.ext (mul_div_cancel₀ (s' : ℝ) hη'.ne')
  have h2 : K (z', t) = (z, -((ε : ℤ) : ℝ) * s) := hu.injective (by rw [hK, ht, h])
  have hs0' : 0 < s := hs0
  have hε2 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
  by_cases ht0 : t = 0
  · rw [ht0, endBand_zero hu h0 hK] at h2
    have h3 : ((ε : ℤ) : ℝ) * 0 = ((ε : ℤ) : ℝ) * (-((ε : ℤ) : ℝ) * s) :=
      congrArg (fun p : Circle × ℝ => ((ε : ℤ) : ℝ) * p.2) h2
    rw [mul_zero, ← mul_assoc, mul_neg, hε2] at h3
    linarith
  · have h3 := hε (z', t) ht0
    rw [h2] at h3
    have h4 : 0 < ((ε : ℤ) : ℝ) * (-((ε : ℤ) : ℝ) * s) := h3
    rw [← mul_assoc, mul_neg, hε2] at h4
    linarith

end Band

section End

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {v : M}
  {e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v)}

/-- The points of an annulus in `R(γ)`, as points of the boundary of the manifold over a strip. -/
def annulusPoint (e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v)) (w : ℂ) :
    (𝓡∂ 3).boundary M :=
  ⟨e (Circle.exp w.re, projIcc 0 1 zero_le_one w.im),
    surfaceR_subset_boundary (connectedComponentIn_subset _ _ (e _).2)⟩

theorem continuous_annulusPoint : Continuous (annulusPoint e) :=
  (continuous_subtype_val.comp (e.continuous.comp ((Circle.exp.continuous.comp
    Complex.continuous_re).prodMk (continuous_projIcc.comp Complex.continuous_im)))).subtype_mk _

/-- The open rectangle over an annulus. -/
def rect : Set ℂ := Ioo (-2) 2 ×ℂ Ioo 0 1

theorem isOpen_rect : IsOpen rect := isOpen_Ioo.reProdIm isOpen_Ioo

/-- The exponential is injective on short intervals. -/
theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| < 2 * π) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    have h2 : |s - t| = |(m : ℝ)| * (2 * π) := by
      rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
    rw [h2] at hst
    exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hst
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hm, h3, Int.cast_zero, zero_mul, add_zero]

theorem injOn_annulusPoint (he : IsEmbedding e) : InjOn (annulusPoint e) rect := by
  rintro w ⟨hw1, hw2⟩ w' ⟨hw1', hw2'⟩ h
  have h1 : (Circle.exp w.re, projIcc 0 1 zero_le_one w.im) =
      (Circle.exp w'.re, projIcc 0 1 zero_le_one w'.im) :=
    he.injective (Subtype.ext (congrArg (fun y : (𝓡∂ 3).boundary M => (y : M)) h))
  refine Complex.ext (eq_of_exp_eq (congrArg Prod.fst h1) ?_) ?_
  · have := Real.pi_gt_three
    rw [abs_lt]
    constructor <;> linarith [hw1.1, hw1.2, hw1'.1, hw1'.2]
  · exact (strictMonoOn_projIcc zero_le_one).injOn (Ioo_subset_Icc_self hw2)
      (Ioo_subset_Icc_self hw2') (congrArg Prod.snd h1)

/-- The annulus from its other end. -/
def swapEnds : Circle × unitInterval ≃ₜ Circle × unitInterval :=
  (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph

/-- The annulus from its other end, in the other direction. -/
def halfTurn : Circle × unitInterval ≃ₜ Circle × unitInterval :=
  (Homeomorph.inv Circle).prodCongr unitInterval.symmHomeomorph

theorem annulusPoint_swapEnds (w : ℂ) :
    annulusPoint (e.comp swapEnds) w = annulusPoint e (conj w + Complex.I) := by
  refine Subtype.ext (congrArg (fun p => (e p : M)) (Prod.ext ?_ ?_))
  · simp [swapEnds]
  · simp [swapEnds, neg_add_eq_sub]

theorem annulusPoint_halfTurn (w : ℂ) :
    annulusPoint (e.comp halfTurn) w = annulusPoint e (-w + Complex.I) := by
  refine Subtype.ext (congrArg (fun p => (e p : M)) (Prod.ext ?_ ?_))
  · simp [halfTurn, Circle.exp_neg]
  · simp [halfTurn, neg_add_eq_sub]

theorem I_div_two_mem : Complex.I / 2 ∈ rect :=
  ⟨by rw [mem_preimage]; norm_num, by rw [mem_preimage]; norm_num⟩

variable [cs : ChartedSpace E2 ((𝓡∂ 3).boundary M)] [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M)]
  {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary M)}

/-- An annulus preserves orientation at all points or at none. -/
theorem preservesOrientationAt_annulusPoint (he : IsEmbedding e) {w w' : ℂ} (hw : w ∈ rect)
    (hw' : w' ∈ rect) (h : Surface.PreservesOrientationAt oB (annulusPoint e) w) :
    Surface.PreservesOrientationAt oB (annulusPoint e) w' :=
  BordismPresentation.preservesOrientationAt_of_isPreconnected (by simp) isOpen_rect
    continuous_annulusPoint.continuousOn (injOn_annulusPoint he)
    (((convex_Ioo (-2 : ℝ) 2).linear_preimage Complex.reLm).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected subset_rfl hw h hw'

/-- From its other end an annulus has the opposite orientation. -/
theorem preservesOrientationAt_swapEnds_iff (he : IsEmbedding e) :
    Surface.PreservesOrientationAt oB (annulusPoint (e.comp swapEnds)) (Complex.I / 2) ↔
      ¬Surface.PreservesOrientationAt oB (annulusPoint e) (Complex.I / 2) := by
  have hadd : ∀ c z : ℂ, IsOrientationPreservingAt (fun w => w + c) z := fun c z =>
    Complex.isOrientationPreservingAt_of_hasDerivAt ((hasDerivAt_id z).add_const _) one_ne_zero
      (.of_forall fun y => by fun_prop)
  set φ : ℂ → (𝓡∂ 3).boundary M := fun w => annulusPoint e (w + Complex.I)
  have h2 : conj (Complex.I / 2) + Complex.I = Complex.I / 2 := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofNat]
    ring
  have h1 : Surface.PreservesOrientationAt oB φ (conj (Complex.I / 2)) ↔
      Surface.PreservesOrientationAt oB (annulusPoint e) (Complex.I / 2) := by
    constructor
    · intro h
      rw [eq_add_neg_of_add_eq h2] at h
      exact (h.comp_right (g := fun w => w + -Complex.I) (hadd _ _)).congr
        (.of_forall fun w => congrArg (annulusPoint e) (neg_add_cancel_right w _))
    · intro h
      rw [← h2] at h
      exact h.comp_right (g := fun w => w + Complex.I) (hadd _ _)
  have h4 : annulusPoint (e.comp swapEnds) = φ ∘ conj := funext annulusPoint_swapEnds
  have hU : IsOpen ((fun w => w + Complex.I) ⁻¹' rect) := isOpen_rect.preimage (by fun_prop)
  have hz : conj (Complex.I / 2) ∈ (fun w => w + Complex.I) ⁻¹' rect := by
    rw [mem_preimage, h2]
    exact I_div_two_mem
  rw [← h1, h4]
  constructor
  · intro h h'
    refine BordismPresentation.not_preservesOrientationAt_conj h' ?_
    rwa [Complex.conj_conj]
  · intro h
    have h5 := (BordismPresentation.preservesOrientationAt_or_conj (by simp) oB hU
      (continuous_annulusPoint.comp (continuous_add_const _)).continuousOn
      (fun x hx y hy hxy => add_right_cancel (injOn_annulusPoint he hx hy hxy)) hz).resolve_left h
    rwa [Complex.conj_conj] at h5

/-- From its other end an annulus has the same orientation in the other direction. -/
theorem preservesOrientationAt_halfTurn_iff :
    Surface.PreservesOrientationAt oB (annulusPoint (e.comp halfTurn)) (Complex.I / 2) ↔
      Surface.PreservesOrientationAt oB (annulusPoint e) (Complex.I / 2) := by
  have h1 : ∀ z : ℂ, IsOrientationPreservingAt (fun w => -w + Complex.I) z := fun z =>
    Complex.isOrientationPreservingAt_of_hasDerivAt (((hasDerivAt_id z).neg).add_const _)
      (by norm_num) (.of_forall fun y => by fun_prop)
  have h2 : -(Complex.I / 2) + Complex.I = Complex.I / 2 := by ring
  constructor
  · intro h
    rw [← h2] at h
    refine (h.comp_right (g := fun w => -w + Complex.I) (h1 _)).congr (.of_forall fun w => ?_)
    rw [comp_apply, annulusPoint_halfTurn]
    congr 1
    ring
  · intro h
    rw [← h2] at h
    exact (h.comp_right (g := fun w => -w + Complex.I) (h1 _)).congr
      (.of_forall fun w => (annulusPoint_halfTurn w).symm)

variable (S : DecomposingSurface γ) {b : Circle → S.Surface} {u : Circle × ℝ →
  connectedComponentIn γ.surfaceR v} {ψ : Circle ≃ₜ Circle} {η : unitInterval}
  {K : C(Circle × unitInterval, Circle × ℝ)} {ε : ℤˣ}

/-- **The direction of an end.**  If the first end of an annulus is a boundary curve with its
orientation, then the annulus preserves orientation exactly when it runs on the positive side. -/
theorem preservesOrientationAt_iff (hcs : ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) (hb : IsBoundaryLoop o S.tube b) (hu : IsOpenEmbedding u)
    (hub : ∀ p, (u p : M) = S.tube (b p.1, squeeze p.2)) (he : IsEmbedding e)
    (h0 : ∀ z, e (z, 0) = u (ψ z, 0)) (hψ : Circle.degree (ψ : C(Circle, Circle)) = 1)
    (hη : 0 < η) (hK : ∀ p, u (K p) = e (p.1, η * p.2))
    (hε : ∀ p, p.2 ≠ 0 → 0 < ((ε : ℤ) : ℝ) * (K p).2) :
    Surface.PreservesOrientationAt oB (annulusPoint e) (Complex.I / 2) ↔ ε = 1 := by
  have hη' : (0 : ℝ) < η := hη
  have hc := isTube S
  have hq := isPositivePlane_tube S hb
  set q : ℂ → M := fun w => S.tube (b (Circle.exp w.re), w.im) with hqdef
  -- the annulus in the coordinates of the plane
  let k : ℝ × ℝ → Circle × ℝ := fun p => K (Circle.exp (η * p.1), projIcc 0 1 zero_le_one p.2)
  have hkc : Continuous k := by fun_prop
  obtain ⟨F, hF, hFe⟩ := exists_angle (f := fun p => (k p).1) (continuous_fst.comp hkc)
  let g : ℂ → ℂ := fun w => (F (w.re, w.im) : ℂ) + (squeeze (k (w.re, w.im)).2 : ℂ) * Complex.I
  have hgc : Continuous g := by
    have h1 : Continuous fun w : ℂ => squeeze (k (w.re, w.im)).2 :=
      isOpenEmbedding_squeeze.continuous.comp (continuous_snd.comp (hkc.comp (by fun_prop)))
    fun_prop
  have hqg : ∀ w, q (g w) =
      e (Circle.exp (η * w.re), η * projIcc 0 1 zero_le_one w.im) := fun w => by
    refine Eq.trans ?_ (congrArg Subtype.val
      (hK (Circle.exp (η * w.re), projIcc 0 1 zero_le_one w.im)))
    have h1 := hFe (w.re, w.im)
    simp only [k] at h1
    rw [hub, ← h1]
    simp [hqdef, g, k]
  have hgim : ∀ w : ℂ, (g w).im = squeeze (k (w.re, w.im)).2 := fun w => by simp [g]
  -- the triangle
  have hT : ∀ w : ℂ, 0 < w.re → 0 ≤ w.im → w.re + w.im < 1 → w.im ∈ Icc (0 : ℝ) 1 ∧
      w.re ∈ Ioo (0 : ℝ) 1 := fun w h1 h2 h3 => ⟨⟨h2, by linarith⟩, h1, by linarith⟩
  have hinj : InjOn g {w | 0 < w.re ∧ 0 ≤ w.im ∧ w.re + w.im < 1} := by
    rintro w ⟨h1, h2, h3⟩ w' ⟨h1', h2', h3'⟩ h
    obtain ⟨hi, hr⟩ := hT w h1 h2 h3
    obtain ⟨hi', hr'⟩ := hT w' h1' h2' h3'
    have h4 := he.injective (Subtype.ext ((hqg w).symm.trans ((congrArg q h).trans (hqg w'))))
    have h5 : (η : ℝ) * w.re = η * w'.re := by
      refine eq_of_exp_eq (congrArg Prod.fst h4) ?_
      rw [← mul_sub, abs_mul, abs_of_pos hη']
      have h6 : |w.re - w'.re| ≤ 1 :=
        abs_le.2 ⟨by linarith [hr.1, hr'.2], by linarith [hr.2, hr'.1]⟩
      have := Real.pi_gt_three
      nlinarith [η.2.2, abs_nonneg (w.re - w'.re)]
    have h7 : η * projIcc 0 1 zero_le_one w.im = η * projIcc 0 1 zero_le_one w'.im :=
      congrArg Prod.snd h4
    refine Complex.ext (mul_left_cancel₀ hη'.ne' h5)
      ((strictMonoOn_projIcc zero_le_one).injOn hi hi' (mul_left_cancel₀ hη.ne' h7))
  have hk0 : ∀ x, k (x, 0) = (ψ (Circle.exp (η * x)), 0) := fun x => by
    simp only [k, projIcc_left]
    exact endBand_zero hu h0 hK _
  have hkpos : ∀ x y, y ∈ Icc (0 : ℝ) 1 → y ≠ 0 → 0 < ((ε : ℤ) : ℝ) * (k (x, y)).2 :=
    fun x y hy hy0 => hε _ fun h => hy0 ((strictMonoOn_projIcc zero_le_one).injOn hy
      (left_mem_Icc.2 zero_le_one) (h.trans (projIcc_left _).symm))
  have haxis : ∀ w : ℂ, 0 < w.re → 0 ≤ w.im → w.re + w.im < 1 → ((g w).im = 0 ↔ w.im = 0) := by
    intro w h1 h2 h3
    rw [hgim]
    constructor
    · intro h
      by_contra hw
      have h4 := hkpos w.re w.im (hT w h1 h2 h3).1 hw
      rw [isOpenEmbedding_squeeze.injective (h.trans squeeze_zero.symm), mul_zero] at h4
      exact lt_irrefl _ h4
    · intro h
      rw [h, hk0, squeeze_zero]
  obtain ⟨G, hGc, hGm, hG, -⟩ := Circle.exists_strictMono_lift ψ hψ
  have hmono : ∀ s t : ℝ, 0 < s → s < t → t < 1 → (g s).re < (g t).re := by
    intro s t _ hst _
    have h1 : ∀ r : ℝ, (g r).re = F (r, 0) := fun r => by simp [g]
    have h2 := BorderedFloer.sub_eq_sub_of_exp_eq
      (a := fun r => F (s + r * (t - s), 0)) (b := fun r => G (η * (s + r * (t - s))))
      (by fun_prop) (by fun_prop) fun r _ => by rw [hFe, hk0, hG]
    have h3 := hGm (mul_lt_mul_of_pos_left hst hη')
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero] at h2
    rw [h1, h1]
    linarith
  have hw0 : (0 : ℝ) < (⟨1 / 4, 1 / 4⟩ : ℂ).re := by norm_num
  have hw1 : (0 : ℝ) < (⟨1 / 4, 1 / 4⟩ : ℂ).im := by norm_num
  have hw2 : (⟨1 / 4, 1 / 4⟩ : ℂ).re + (⟨1 / 4, 1 / 4⟩ : ℂ).im < 1 := by norm_num
  have hsign := Complex.localSign_eq_one_iff_of_halfAxis hgc.continuousOn hinj haxis hmono hw0 hw1
    hw2
  have hup : (∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → 0 < (g z).im) ↔ ε = 1 := by
    have h1 : ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 →
        0 < ((ε : ℤ) : ℝ) * (k (z.re, z.im)).2 := fun z h1 h2 h3 =>
      hkpos _ _ (hT z h1 h2.le h3).1 h2.ne'
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine iff_of_true (fun z h2 h3 h4 => ?_) rfl
      rw [hgim]
      exact squeeze_pos (by simpa using h1 z h2 h3 h4)
    · refine iff_of_false (fun h => ?_) (by decide)
      have h2 := h _ hw0 hw1 hw2
      have h3 := squeeze_pos (show 0 < -(k (1 / 4, 1 / 4)).2 by simpa using h1 _ hw0 hw1 hw2)
      rw [squeeze_neg] at h3
      rw [hgim] at h2
      exact lt_asymm h2 (neg_pos.1 h3)
  set w₀ : ℂ := ⟨1 / 4, 1 / 4⟩
  have hop : Complex.localSign g w₀ = 1 ↔ IsOrientationPreservingAt g w₀ := by
    unfold Complex.localSign
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by norm_num) h
  -- the open triangle
  have hTo : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hqi : InjOn q {w | |w.re - (g w₀).re| < π} := fun w hw w' hw' h => by
    have h1 := hc.isOpenEmbedding.injective h
    refine Complex.ext (eq_of_exp_eq (hb.injective (congrArg Prod.fst h1)) ?_)
      (congrArg Prod.snd h1)
    have h2 := abs_lt.1 (show |w.re - (g w₀).re| < π from hw)
    have h3 := abs_lt.1 (show |w'.re - (g w₀).re| < π from hw')
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hinj' : InjOn g {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
    fun _ hx _ hy h => hinj ⟨hx.1, hx.2.1.le, hx.2.2⟩ ⟨hy.1, hy.2.1.le, hy.2.2⟩ h
  have hw₀ : w₀ ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} := ⟨hw0, hw1, hw2⟩
  have hcomp := BordismPresentation.preservesOrientationAt_comp_iff
    (preservesOrientationAt_plane hcs hoB hq (isOpen_lt (by fun_prop) continuous_const) hqi
      (z := g w₀) (by simp [Real.pi_pos])) hTo hgc.continuousOn
      hinj' hw₀
  rw [← hup, ← hsign, hop, ← hcomp]
  -- the change of scale
  have hηw : (η : ℂ) * w₀ ∈ rect := by
    have h1 : ((η : ℂ) * w₀).re = η * (1 / 4) := by simp [w₀]
    have h2 : ((η : ℂ) * w₀).im = η * (1 / 4) := by simp [w₀]
    have := η.2.2
    exact ⟨by rw [mem_preimage, h1]; exact ⟨by linarith, by linarith⟩,
      by rw [mem_preimage, h2]; exact ⟨by linarith, by linarith⟩⟩
  have hscale : ∀ (c : ℂ) z, c ≠ 0 → IsOrientationPreservingAt (fun w => c * w) z := fun c z hc =>
    Complex.isOrientationPreservingAt_of_hasDerivAt
      (by simpa using (hasDerivAt_id z).const_mul c) hc (.of_forall fun y => by fun_prop)
  have hev : (fun w => (⟨q w, hq.mem_boundary w⟩ : (𝓡∂ 3).boundary M)) ∘ g =ᶠ[𝓝 w₀]
      annulusPoint e ∘ fun w => (η : ℂ) * w := by
    filter_upwards [hTo.mem_nhds hw₀] with w hw
    have hi := (hT w hw.1 hw.2.1.le hw.2.2).1
    have hi' : (η : ℝ) * w.im ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem η.2 hi
    refine Subtype.ext ((hqg w).trans ?_)
    show _ = ((e (Circle.exp ((η : ℂ) * w).re, projIcc 0 1 zero_le_one ((η : ℂ) * w).im) :
      connectedComponentIn γ.surfaceR v) : M)
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, projIcc_of_mem _ hi, projIcc_of_mem _ hi']
    rfl
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη'.ne'
  constructor
  · intro h
    exact ((preservesOrientationAt_annulusPoint he I_div_two_mem hηw h).comp_right
      (hscale _ _ hηc)).congr hev.symm
  · intro h
    refine preservesOrientationAt_annulusPoint he hηw I_div_two_mem ?_
    have h1 : Surface.PreservesOrientationAt oB (annulusPoint e ∘ fun w => (η : ℂ) * w)
        ((η : ℂ)⁻¹ * ((η : ℂ) * w₀)) := by
      rw [inv_mul_cancel_left₀ hηc]
      exact h.congr hev
    exact (h1.comp_right (g := fun w => (η : ℂ)⁻¹ * w) (hscale _ _ (inv_ne_zero hηc))).congr
      (.of_forall fun w => congrArg (annulusPoint e) (mul_inv_cancel_left₀ hηc w))

end End

end Sutured.NiceSurface
