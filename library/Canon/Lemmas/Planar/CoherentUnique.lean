/-
The coherent orientation of the regions of a planar network is unique.
-/
import Canon.Skein.Planar.Tangle
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Topology

/-!
# Uniqueness of the coherent orientation of a planar network

An orientation of the regions of a planar network is coherent when every curve has, from both
sides, the direction induced by the adjacent regions: the region on the left of the curve is
positively oriented and the region on the right is negatively oriented
(`PlanarAlgebra.CurveSystem.IsCoherent`).  A network without curves has one region, the
complement of its boxes, which may be oriented either way.  This file proves that a network
with at least one curve has only one coherent orientation.

The proof has a local and a global part.  Locally, a regular smooth curve has two sides: by
the inverse function theorem the map `(t, r) ↦ c t + r * I * c' t` is a homeomorphism near
`(t₀, 0)`, so that the points of a neighbourhood of `c t₀` off the curve form two connected
sets, the left side `r > 0` and the right side `r < 0`.  A region whose closure contains
`c t₀` contains one of the two sides, and a coherent orientation must give it the sign of that
side.  Globally, the complement of the boxes of a network is connected, since removing a
closed rectangle from a connected open set of the plane leaves a connected set; hence the
closure of every region contains a point of a curve outside the boxes.

## Main statements

* `PlanarAlgebra.exists_sides_of_regular`: the two sides of a regular smooth curve.
* `PlanarAlgebra.CurveSystem.IsCoherent.mem_iff_of_mem_closure`: two coherent orientations
  agree on every region that touches a curve.
* `PlanarAlgebra.PlanarNetwork.isPreconnected_compl_boxUnion`: the complement of the boxes of a
  planar network is connected.
* `PlanarAlgebra.PlanarNetwork.isCoherent_unique`: a planar network with at least one curve
  has only one coherent orientation.
* `PlanarAlgebra.PlanarNetwork.isCoherent_unique_of_mem`: two coherent orientations of a planar
  network with a common positively oriented point are equal.
-/

open Set Filter Topology Complex Metric
open scoped ContDiff

namespace PlanarAlgebra

/-! ### The two sides of a curve -/

/-- The two sides of a regular smooth curve `c` at a parameter `t₀`, in the complement of a set
`X` that contains the curve near `c t₀` and is otherwise closed away from this point: there are
connected subsets `L` and `R` of the complement of `X` which contain the points just to the
left and just to the right of the curve at `c t₀` and which, together with `X`, cover a
neighbourhood of `c t₀`. -/
theorem exists_sides_of_regular {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {t₀ : ℝ}
    (hd : deriv c t₀ ≠ 0) {X : Set ℂ} (hnear : ∀ᶠ t in 𝓝 t₀, c t ∈ X)
    (hfar : ∀ ρ > 0, ∃ S : Set ℂ, IsClosed S ∧ c t₀ ∉ S ∧ X ⊆ S ∪ c '' ball t₀ ρ) :
    ∃ L R : Set ℂ, IsPreconnected L ∧ IsPreconnected R ∧ L ⊆ Xᶜ ∧ R ⊆ Xᶜ ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, c t₀ + r * I * deriv c t₀ ∈ L ∧ c t₀ - r * I * deriv c t₀ ∈ R) ∧
      L ∪ R ∪ X ∈ 𝓝 (c t₀) := by
  set Φ : ℝ × ℝ → ℂ := fun p => c p.1 + (p.2 : ℂ) * I * deriv c p.1 with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1) := hc.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv c p.1) :=
      ((contDiff_infty_iff_deriv.1 hc).2).comp contDiff_fst
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact h1.add ((h3.mul contDiff_const).mul h2)
  set p₀ : ℝ × ℝ := (t₀, 0) with hp₀
  have hΦ0 : ∀ t, Φ (t, 0) = c t := fun t => by simp [hΦ]
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ p₀) p₀ := hΦc.hasStrictFDerivAt (by simp)
  have hD1 : fderiv ℝ Φ p₀ (1, 0) = deriv c t₀ := by
    have h := hstrict.hasFDerivAt.comp_hasDerivAt t₀ (f := fun t : ℝ => (t, (0 : ℝ)))
      ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ)))
    have h' : (Φ ∘ fun t : ℝ => (t, (0 : ℝ))) = c := funext fun t => hΦ0 t
    rw [h'] at h
    exact h.deriv.symm
  have hD2 : fderiv ℝ Φ p₀ (0, 1) = I * deriv c t₀ := by
    have h := hstrict.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => (t₀, r))
      ((hasDerivAt_const (0 : ℝ) t₀).prodMk (hasDerivAt_id (0 : ℝ)))
    have h' : (Φ ∘ fun r : ℝ => (t₀, r)) = fun r : ℝ => c t₀ + (r : ℂ) * (I * deriv c t₀) :=
      funext fun r => by simp [hΦ, mul_assoc]
    rw [h'] at h
    have h2 : HasDerivAt (fun r : ℝ => c t₀ + (r : ℂ) * (I * deriv c t₀))
        (1 * (I * deriv c t₀)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (I * deriv c t₀)).const_add (c t₀)
    rw [one_mul] at h2
    exact h.unique h2
  have hL : ∀ a b : ℝ, fderiv ℝ Φ p₀ (a, b) = ((a : ℂ) + b * I) * deriv c t₀ := by
    intro a b
    have : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, hD1, hD2]
    simp only [Complex.real_smul]
    ring
  let E : (ℝ × ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ Φ p₀)
    ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (ContinuousLinearMap.mul ℝ ℂ (deriv c t₀)⁻¹))
    (by
      rintro ⟨a, b⟩
      have h : (deriv c t₀)⁻¹ * (((a : ℂ) + b * I) * deriv c t₀) = (a : ℂ) + b * I := by
        field_simp
      simp [hL, h])
    (by
      intro w
      have h : ((((deriv c t₀)⁻¹ * w).re : ℝ) : ℂ) + (((deriv c t₀)⁻¹ * w).im : ℝ) * I =
          (deriv c t₀)⁻¹ * w := Complex.re_add_im _
      show fderiv ℝ Φ p₀ (((deriv c t₀)⁻¹ * w).re, ((deriv c t₀)⁻¹ * w).im) = w
      rw [hL, h, mul_comm _ w, mul_assoc, inv_mul_cancel₀ hd, mul_one])
  have hstrict' : HasStrictFDerivAt Φ (E : ℝ × ℝ →L[ℝ] ℂ) p₀ := hstrict
  set e := hstrict'.toOpenPartialHomeomorph Φ with he
  have hecoe : ⇑e = Φ := hstrict'.toOpenPartialHomeomorph_coe
  have hp₀s : p₀ ∈ e.source := hstrict'.mem_toOpenPartialHomeomorph_source
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 e.open_source p₀ hp₀s
  obtain ⟨S, hS, hzS, hXS⟩ := hfar ρ₁ hρ₁
  have hcont : ContinuousAt Φ p₀ := hΦc.continuous.continuousAt
  have hSn : Φ ⁻¹' Sᶜ ∈ 𝓝 p₀ :=
    hcont (hS.isOpen_compl.mem_nhds (by rw [hp₀, hΦ0]; exact hzS))
  obtain ⟨ρa, hρa, hballa⟩ := Metric.mem_nhds_iff.1 hSn
  obtain ⟨ρb, hρb, hballb⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ₂ := min ρ₁ (min ρa ρb) with hρ₂def
  have hρ₂ : 0 < ρ₂ := lt_min hρ₁ (lt_min hρa hρb)
  have h21 : ρ₂ ≤ ρ₁ := min_le_left _ _
  have h2a : ρ₂ ≤ ρa := (min_le_right _ _).trans (min_le_left _ _)
  have h2b : ρ₂ ≤ ρb := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ {t r ρ : ℝ}, (t, r) ∈ ball p₀ ρ ↔ |t - t₀| < ρ ∧ |r| < ρ := by
    intro t r ρ
    rw [hp₀, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
  have hside : ∀ {t r : ℝ}, |t - t₀| < ρ₂ → |r| < ρ₂ → r ≠ 0 → Φ (t, r) ∉ X := by
    intro t r ht hr hr0 hX
    rcases hXS hX with h | ⟨t', ht', h'⟩
    · exact hballa (hmem.2 ⟨ht.trans_le h2a, hr.trans_le h2a⟩) h
    · have h1 : (t', (0 : ℝ)) ∈ e.source :=
        hball₁ (hmem.2 ⟨by rwa [mem_ball, Real.dist_eq] at ht', by simpa using hρ₁⟩)
      have h2 : (t, r) ∈ e.source := hball₁ (hmem.2 ⟨ht.trans_le h21, hr.trans_le h21⟩)
      have h3 : e (t', (0 : ℝ)) = e (t, r) := by rw [hecoe, hΦ0, h']
      exact hr0 (congrArg Prod.snd (e.injOn h1 h2 h3)).symm
  have hpre : ∀ a b : ℝ, IsPreconnected (Φ '' (ball t₀ ρ₂ ×ˢ Ioo a b)) :=
    fun a b => (((convex_ball t₀ ρ₂).prod (convex_Ioo a b)).isPreconnected).image Φ
      hΦc.continuous.continuousOn
  have hball : ∀ {t : ℝ}, t ∈ ball t₀ ρ₂ ↔ |t - t₀| < ρ₂ := by
    intro t
    rw [mem_ball, Real.dist_eq]
  refine ⟨Φ '' (ball t₀ ρ₂ ×ˢ Ioo 0 ρ₂), Φ '' (ball t₀ ρ₂ ×ˢ Ioo (-ρ₂) 0), hpre _ _, hpre _ _,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    exact hside (hball.1 ht) (by rw [abs_of_pos hr.1]; exact hr.2) hr.1.ne'
  · rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    exact hside (hball.1 ht) (by rw [abs_of_neg hr.2]; linarith [hr.1]) hr.2.ne
  · filter_upwards [Ioo_mem_nhdsGT hρ₂] with r hr
    refine ⟨⟨(t₀, r), ⟨mem_ball_self hρ₂, hr⟩, rfl⟩, ⟨(t₀, -r), ⟨mem_ball_self hρ₂, ?_⟩, ?_⟩⟩
    · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · simp only [hΦ]
      push_cast
      ring
  · have hsub : ball p₀ ρ₂ ⊆ e.source := (ball_subset_ball h21).trans hball₁
    have hopen : IsOpen (Φ '' ball p₀ ρ₂) := by
      rw [← hecoe]
      exact e.isOpen_image_of_subset_source isOpen_ball hsub
    refine mem_of_superset (hopen.mem_nhds ⟨p₀, mem_ball_self hρ₂, hΦ0 t₀⟩) ?_
    rintro _ ⟨⟨t, r⟩, hp, rfl⟩
    obtain ⟨ht, hr⟩ := hmem.1 hp
    rcases lt_trichotomy r 0 with h | h | h
    · exact Or.inl (Or.inr ⟨(t, r), ⟨hball.2 ht, ⟨by linarith [(abs_lt.1 hr).1], h⟩⟩, rfl⟩)
    · subst h
      refine Or.inr ?_
      rw [hΦ0]
      exact hballb (by rw [Real.dist_eq]; exact ht.trans_le h2b)
    · exact Or.inl (Or.inl ⟨(t, r), ⟨hball.2 ht, ⟨h, (abs_lt.1 hr).2⟩⟩, rfl⟩)

/-- A smooth map of period `1` which is injective on `[0, 1)` takes the same value at two
parameters only if they differ by an integer. -/
theorem exists_int_sub_eq_of_periodic {c : ℝ → ℂ} (hp : Function.Periodic c 1)
    (hi : InjOn c (Ico 0 1)) {t t' : ℝ} (h : c t = c t') : ∃ n : ℤ, t - t' = n := by
  have hf : ∀ u : ℝ, c (Int.fract u) = c u := fun u => by
    have := (hp.int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  have h' : Int.fract t = Int.fract t' :=
    hi ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      (by rw [hf, hf, h])
  refine ⟨⌊t⌋ - ⌊t'⌋, ?_⟩
  have h1 := Int.fract_add_floor t
  have h2 := Int.fract_add_floor t'
  push_cast
  linarith

/-- At a point of a curve of a curve system which is not an end point of an arc and does not
lie in the closed set `B`, the curve has two sides: connected subsets `L` and `R` of the
complement of the curves and of `B` which contain the points just to the left and just to the
right of the curve and which, together with the curves, cover a neighbourhood of the point. -/
theorem CurveSystem.exists_sides (C : CurveSystem) {B : Set ℂ} (hB : IsClosed B)
    (s : Fin C.m ⊕ Fin C.l) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hne : C.curve s t₀ ∉ range C.endpoint) (hzB : C.curve s t₀ ∉ B) :
    ∃ L R : Set ℂ, IsPreconnected L ∧ IsPreconnected R ∧ L ⊆ (C.support ∪ B)ᶜ ∧
      R ⊆ (C.support ∪ B)ᶜ ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, C.curve s t₀ + r * I * deriv (C.curve s) t₀ ∈ L ∧
        C.curve s t₀ - r * I * deriv (C.curve s) t₀ ∈ R) ∧
      L ∪ R ∪ (C.support ∪ B) ∈ 𝓝 (C.curve s t₀) := by
  -- a compact set of parameters of the curve `s` on which the point is taken once
  obtain ⟨J, hJ, hJim, hJinj, hnear⟩ : ∃ J : Set ℝ, IsCompact J ∧
      C.curve s '' Icc 0 1 = C.curve s '' J ∧ (∀ t ∈ J, C.curve s t = C.curve s t₀ → t = t₀) ∧
      ∀ᶠ t in 𝓝 t₀, C.curve s t ∈ C.curve s '' Icc 0 1 := by
    rcases s with a | l
    · refine ⟨Icc 0 1, isCompact_Icc, rfl, fun t ht h => C.injOn_arc a ht ht₀ h, ?_⟩
      have h0 : t₀ ≠ 0 := by
        rintro rfl
        exact hne ⟨(a, false), rfl⟩
      have h1 : t₀ ≠ 1 := by
        rintro rfl
        exact hne ⟨(a, true), rfl⟩
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm h0))
        (lt_of_le_of_ne ht₀.2 h1)] with t ht
      exact mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩
    · have him : ∀ u : ℝ, C.curve (.inr l) '' Icc u (u + 1) = range (C.curve (.inr l)) :=
        fun u => (C.periodic l).image_Icc one_pos u
      refine ⟨Icc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), isCompact_Icc, ?_, fun t ht h => ?_, ?_⟩
      · rw [him, ← zero_add (1 : ℝ), him]
      · obtain ⟨n, hn⟩ := exists_int_sub_eq_of_periodic (C.periodic l) (C.injOn_loop l) h
        have h1 : (-1 : ℝ) < n := by linarith [ht.1]
        have h2 : (n : ℝ) < 1 := by linarith [ht.2]
        have h3 : -1 < n := by exact_mod_cast h1
        have h4 : n < 1 := by exact_mod_cast h2
        have h5 : n = 0 := by omega
        rw [h5, Int.cast_zero] at hn
        linarith
      · refine Eventually.of_forall fun t => ?_
        rw [← zero_add (1 : ℝ), him]
        exact mem_range_self t
  refine exists_sides_of_regular (C.smooth s) (C.regular s t₀) ?_ fun ρ hρ => ?_
  · filter_upwards [hnear] with t ht
    exact Or.inl (mem_iUnion.2 ⟨s, ht⟩)
  · refine ⟨B ∪ (⋃ s' : {s' // s' ≠ s}, C.curve s' '' Icc 0 1) ∪ C.curve s '' (J \ ball t₀ ρ),
      (hB.union (isClosed_iUnion_of_finite fun s' : {s' // s' ≠ s} =>
        (isCompact_Icc.image (C.smooth s'.1).continuous).isClosed)).union
        ((hJ.diff isOpen_ball).image (C.smooth s).continuous).isClosed, ?_, ?_⟩
    · rintro ((h | h) | ⟨t, ⟨htJ, hnb⟩, h⟩)
      · exact hzB h
      · obtain ⟨⟨s', hs'⟩, h⟩ := mem_iUnion.1 h
        exact Set.disjoint_left.1 (C.disjoint hs') h (mem_image_of_mem _ ht₀)
      · rw [hJinj t htJ h] at hnb
        exact hnb (mem_ball_self hρ)
    · rintro x (hx | hx)
      · obtain ⟨s', hs'⟩ := mem_iUnion.1 hx
        by_cases hss : s' = s
        · subst hss
          rw [hJim] at hs'
          obtain ⟨t, htJ, rfl⟩ := hs'
          by_cases hb : t ∈ ball t₀ ρ
          · exact Or.inr (mem_image_of_mem _ hb)
          · exact Or.inl (Or.inr (mem_image_of_mem _ ⟨htJ, hb⟩))
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨s', hss⟩, hs'⟩)))
      · exact Or.inl (Or.inl (Or.inl hx))

/-- Two coherent orientations agree on every region whose closure contains a point of a curve
which is not an end point of an arc and does not lie in the closed set `B`. -/
theorem CurveSystem.IsCoherent.mem_iff_of_mem_closure {C : CurveSystem} {B P P' : Set ℂ}
    (hB : IsClosed B) (hP : C.IsCoherent B P) (hP' : C.IsCoherent B P') {x : ℂ}
    {s : Fin C.m ⊕ Fin C.l} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hne : C.curve s t₀ ∉ range C.endpoint) (hzB : C.curve s t₀ ∉ B)
    (hcl : C.curve s t₀ ∈ closure (connectedComponentIn (C.support ∪ B)ᶜ x)) :
    x ∈ P ↔ x ∈ P' := by
  obtain ⟨L, R, hL, hR, hLK, hRK, hev, hnb⟩ := C.exists_sides hB s ht₀ hne hzB
  obtain ⟨y, hy, hyc⟩ := mem_closure_iff_nhds.1 hcl _ hnb
  have hx : x ∈ (C.support ∪ B)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hyc⟩
  have hxy := connectedComponentIn_eq hyc
  have key : ∀ Q, C.IsCoherent B Q → (y ∈ L → x ∈ Q) ∧ (y ∈ R → x ∉ Q) := by
    intro Q hQ
    obtain ⟨r, ⟨hrL, hrR⟩, hrQ, hrQ'⟩ := (hev.and (hQ.2.2 s t₀ ht₀ hne)).exists
    constructor
    · intro hyL
      have h1 : C.curve s t₀ + r * I * deriv (C.curve s) t₀ ∈
          connectedComponentIn (C.support ∪ B)ᶜ x := by
        rw [hxy]
        exact hL.subset_connectedComponentIn hyL hLK hrL
      have h2 := hQ.2.1 _ hrQ
      rw [← connectedComponentIn_eq h1] at h2
      exact h2 (mem_connectedComponentIn hx)
    · intro hyR hxQ
      have h1 : C.curve s t₀ - r * I * deriv (C.curve s) t₀ ∈
          connectedComponentIn (C.support ∪ B)ᶜ x := by
        rw [hxy]
        exact hR.subset_connectedComponentIn hyR hRK hrR
      exact hrQ'.2 (hQ.2.1 x hxQ h1)
  rcases hy with (hyL | hyR) | hyX
  · exact iff_of_true ((key P hP).1 hyL) ((key P' hP').1 hyL)
  · exact iff_of_false ((key P hP).2 hyR) ((key P' hP').2 hyR)
  · exact absurd hyX (connectedComponentIn_subset _ _ hyc)

/-! ### The complement of the boxes -/

/-- The open collar of width `ε` around the rectangle with corners `(0, 0)` and `(a, 1)` is
connected: it is made of four open strips, each of which meets the next. -/
theorem isPreconnected_collar {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    IsPreconnected ({z : ℂ | z.re ∈ Ioo (-ε) (a + ε) ∧ z.im ∈ Ioo (-ε) (1 + ε)} \
      {z : ℂ | z.re ∈ Icc 0 a ∧ z.im ∈ Icc (0 : ℝ) 1}) := by
  have hs : ∀ s t : Set ℝ, Convex ℝ s → Convex ℝ t →
      IsPreconnected {z : ℂ | z.re ∈ s ∧ z.im ∈ t} := fun s t hs ht =>
    ((hs.linear_preimage Complex.reLm).inter (ht.linear_preimage Complex.imLm)).isPreconnected
  have h1 := hs _ _ (convex_Ioo (-ε) 0) (convex_Ioo (-ε) (1 + ε))
  have h2 := hs _ _ (convex_Ioo (-ε) (a + ε)) (convex_Ioo (-ε) 0)
  have h3 := hs _ _ (convex_Ioo a (a + ε)) (convex_Ioo (-ε) (1 + ε))
  have h4 := hs _ _ (convex_Ioo (-ε) (a + ε)) (convex_Ioo 1 (1 + ε))
  have h12 := IsPreconnected.union (⟨-(ε / 2), -(ε / 2)⟩ : ℂ)
    (by constructor <;> constructor <;> simp <;> linarith)
    (by constructor <;> constructor <;> simp <;> linarith) h1 h2
  have h123 := IsPreconnected.union (⟨a + ε / 2, -(ε / 2)⟩ : ℂ)
    (Or.inr (by constructor <;> constructor <;> simp <;> linarith))
    (by constructor <;> constructor <;> simp <;> linarith) h12 h3
  have h1234 := IsPreconnected.union (⟨-(ε / 2), 1 + ε / 2⟩ : ℂ)
    (Or.inl (Or.inl (by constructor <;> constructor <;> simp <;> linarith)))
    (by constructor <;> constructor <;> simp <;> linarith) h123 h4
  convert h1234 using 1
  ext z
  simp only [Set.mem_sdiff, mem_union, mem_ofPred_eq, mem_Ioo, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩
    rcases lt_or_ge z.re 0 with h | h
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h⟩, h3, h4⟩))
    rcases lt_or_ge z.im 0 with hb | hb
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, hb⟩))
    rcases lt_or_ge a z.re with hc | hc
    · exact Or.inl (Or.inr ⟨⟨hc, h2⟩, h3, h4⟩)
    rcases lt_or_ge 1 z.im with hd | hd
    · exact Or.inr ⟨⟨h1, h2⟩, hd, h4⟩
    · exact absurd ⟨⟨h, hc⟩, hb, hd⟩ hn
  · rintro (((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
      ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, fun h => by linarith [h.1.1]⟩
    · exact ⟨⟨⟨h1, h2⟩, h3, by linarith⟩, fun h => by linarith [h.2.1]⟩
    · exact ⟨⟨⟨by linarith, h2⟩, h3, h4⟩, fun h => by linarith [h.1.2]⟩
    · exact ⟨⟨⟨h1, h2⟩, by linarith, h4⟩, fun h => by linarith [h.2.2]⟩

/-- The distance of a number in `(-ε, a + ε)` to the interval `[0, a]`. -/
theorem abs_sub_max_min_lt {x a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hx : x ∈ Ioo (-ε) (a + ε)) :
    max 0 (min x a) ∈ Icc 0 a ∧ |x - max 0 (min x a)| < ε := by
  rcases le_total x a with h | h
  · rw [min_eq_left h]
    rcases le_total 0 x with hb | hb
    · rw [max_eq_right hb, sub_self, abs_zero]
      exact ⟨⟨hb, h⟩, hε⟩
    · rw [max_eq_left hb, sub_zero, abs_of_nonpos hb]
      exact ⟨⟨le_rfl, ha⟩, by linarith [hx.1]⟩
  · rw [min_eq_right h, max_eq_right ha, abs_of_nonneg (sub_nonneg.2 h)]
    exact ⟨⟨ha, le_rfl⟩, by linarith [hx.2]⟩

/-- Removing a standard box from a connected open set which contains it leaves a connected
set. -/
theorem isPreconnected_diff_standardBox {U : Set ℂ} (hU : IsPreconnected U) (hUo : IsOpen U)
    {k : ℕ} (h : standardBox k ⊆ U) : IsPreconnected (U \ standardBox k) := by
  have ha : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hQc : IsCompact (standardBox k) :=
    isCompact_Icc.reProdIm (s := Icc (0 : ℝ) ((k : ℝ) + 1)) (t := Icc (0 : ℝ) 1) isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hQc.exists_thickening_subset_open hUo h
  have hε : 0 < δ / 2 := by positivity
  set V : Set ℂ := {z : ℂ | z.re ∈ Ioo (-(δ / 2)) ((k : ℝ) + 1 + δ / 2) ∧
    z.im ∈ Ioo (-(δ / 2)) (1 + δ / 2)} with hV
  have hVU : V ⊆ U := by
    intro z hz
    obtain ⟨h1, h1'⟩ := abs_sub_max_min_lt ha hε hz.1
    obtain ⟨h2, h2'⟩ := abs_sub_max_min_lt zero_le_one hε hz.2
    refine hthick (mem_thickening_iff.2
      ⟨⟨max 0 (min z.re ((k : ℝ) + 1)), max 0 (min z.im 1)⟩, ⟨h1, h2⟩, ?_⟩)
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, sub_im]
    linarith
  have hQV : standardBox k ⊆ V := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hcollar : IsPreconnected (V \ standardBox k) := isPreconnected_collar ha hε
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → U \ standardBox k ⊆ u ∪ v →
      (U \ standardBox k) ∩ (u ∩ v) = ∅ → V \ standardBox k ⊆ u → U \ standardBox k ⊆ u := by
    intro u v hu hv hcov hdisj hCu
    have hVo : IsOpen V :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    rcases isPreconnected_iff_subset_of_disjoint.1 hU (u ∪ V) (v ∩ (standardBox k)ᶜ)
      (hu.union hVo) (hv.inter hQc.isClosed.isOpen_compl) (fun x hx => by
        by_cases hxQ : x ∈ standardBox k
        · exact Or.inl (Or.inr (hQV hxQ))
        · rcases hcov ⟨hx, hxQ⟩ with hxu | hxv
          · exact Or.inl (Or.inl hxu)
          · exact Or.inr ⟨hxv, hxQ⟩) (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hxu | hxV, hxv, hxQ⟩
        · exact (eq_empty_iff_forall_notMem.1 hdisj x) ⟨⟨hx, hxQ⟩, hxu, hxv⟩
        · exact (eq_empty_iff_forall_notMem.1 hdisj x) ⟨⟨hx, hxQ⟩, hCu ⟨hxV, hxQ⟩, hxv⟩)
      with hb | hb
    · rintro x ⟨hx, hxQ⟩
      rcases hb hx with hxu | hxV
      · exact hxu
      · exact hCu ⟨hxV, hxQ⟩
    · have h0 : (0 : ℂ) ∈ standardBox k := ⟨⟨le_rfl, ha⟩, le_rfl, zero_le_one⟩
      exact absurd h0 (hb (h h0)).2
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov hdisj => ?_
  have hsub : V \ standardBox k ⊆ U \ standardBox k := fun x hx => ⟨hVU hx.1, hx.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hcollar u v hu hv (hsub.trans hcov)
    (by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact (eq_empty_iff_forall_notMem.1 hdisj x) ⟨hsub hx.1, hx.2⟩) with hb | hb
  · exact Or.inl (key u v hu hv hcov hdisj hb)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hb)

/-- Removing the image of a standard box under a homeomorphism of the plane from a connected
open set which contains it leaves a connected set. -/
theorem isPreconnected_diff_image_standardBox {U : Set ℂ} (hU : IsPreconnected U)
    (hUo : IsOpen U) (φ : ℂ ≃ₜ ℂ) {k : ℕ} (h : φ '' standardBox k ⊆ U) :
    IsPreconnected (U \ φ '' standardBox k) := by
  have h1 : IsPreconnected (φ ⁻¹' U) := by
    rw [← φ.image_symm]
    exact hU.image _ φ.symm.continuous.continuousOn
  have h2 := (isPreconnected_diff_standardBox h1 (hUo.preimage φ.continuous)
    (image_subset_iff.1 h)).image φ φ.continuous.continuousOn
  rwa [image_sdiff φ.injective, φ.image_preimage] at h2

/-- The complement of the boxes of a planar network is connected. -/
theorem PlanarNetwork.isPreconnected_compl_boxUnion (N : PlanarNetwork) :
    IsPreconnected (boxUnion N.size N.chart)ᶜ := by
  have hc : ∀ i, IsCompact (N.chart i '' standardBox (N.size i)) := fun i =>
    (isCompact_Icc.reProdIm (s := Icc (0 : ℝ) ((N.size i : ℝ) + 1)) (t := Icc (0 : ℝ) 1)
      isCompact_Icc).image (N.chart i).continuous
  have key : ∀ I : Finset (Fin N.b),
      IsPreconnected (⋃ i ∈ I, N.chart i '' standardBox (N.size i))ᶜ ∧
        IsOpen (⋃ i ∈ I, N.chart i '' standardBox (N.size i))ᶜ := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | insert i I hi ih =>
      have he : (⋃ j ∈ insert i I, N.chart j '' standardBox (N.size j))ᶜ =
          (⋃ j ∈ I, N.chart j '' standardBox (N.size j))ᶜ \
            N.chart i '' standardBox (N.size i) := by
        rw [Finset.set_biUnion_insert, compl_union, inter_comm, sdiff_eq]
      rw [he]
      refine ⟨isPreconnected_diff_image_standardBox ih.1 ih.2 (N.chart i) fun x hx => ?_,
        ih.2.sdiff (hc i).isClosed⟩
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro j hj hxj
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact Set.disjoint_left.1 (N.disjoint hne) hx hxj
  have h := (key Finset.univ).1
  simpa [boxUnion] using h

/-! ### Uniqueness of the coherent orientation -/

/-- The marked points of the standard box lie in the box. -/
theorem standardBoxMark_mem_standardBox (k : ℕ) (i : Fin (2 * k)) :
    standardBoxMark k i ∈ standardBox k := by
  unfold standardBoxMark standardBox
  split_ifs with h
  · have h1 : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast h.le
    exact ⟨⟨by positivity, by linarith⟩, zero_le_one, le_rfl⟩
  · have h1 : 2 * k - (i : ℕ) ≤ k := by omega
    have h2 : ((2 * k - (i : ℕ) : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
    exact ⟨⟨by positivity, by linarith⟩, le_rfl, zero_le_one⟩

/-- A point of a curve of a curve system at a parameter in `[0, 1]`, other than the two ends
of the parameter interval of an arc, is not an end point of an arc. -/
theorem CurveSystem.notMem_range_endpoint (C : CurveSystem) {s : Fin C.m ⊕ Fin C.l} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ a, s = .inl a → t ≠ 0 ∧ t ≠ 1) :
    C.curve s t ∉ range C.endpoint := by
  rintro ⟨⟨a, b⟩, hab⟩
  have hb : (bif b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  by_cases hs : s = .inl a
  · subst hs
    have h' : (bif b then (1 : ℝ) else 0) = t := C.injOn_arc a hb ht hab
    cases b
    · exact (h a rfl).1 h'.symm
    · exact (h a rfl).2 h'.symm
  · exact Set.disjoint_left.1 (C.disjoint (Ne.symm hs)) (mem_image_of_mem _ hb) ⟨t, ht, hab.symm⟩

/-- A planar network with at least one curve has only one coherent orientation of its regions:
every region has on its boundary a point of a curve outside the boxes, since the complement of
the boxes is connected, and at such a point the direction of the curve tells which of the two
sides is positively oriented. -/
theorem PlanarNetwork.isCoherent_unique (N : PlanarNetwork) (h : 0 < N.curves.m + N.curves.l)
    {P P' : Set ℂ} (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    (hP' : N.curves.IsCoherent (boxUnion N.size N.chart) P') : P = P' := by
  set B := boxUnion N.size N.chart with hBdef
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.reProdIm (s := Icc (0 : ℝ) ((N.size i : ℝ) + 1)) (t := Icc (0 : ℝ) 1)
      isCompact_Icc).image (N.chart i).continuous).isClosed
  have hS : IsClosed N.curves.support := isClosed_iUnion_of_finite fun s =>
    (isCompact_Icc.image (N.curves.smooth s).continuous).isClosed
  have hK : IsOpen (N.curves.support ∪ B)ᶜ := (hS.union hB).isOpen_compl
  have hend : range N.curves.endpoint ⊆ B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, j, hij⟩ := N.ends.1 (mem_univ x)
    rw [← hij]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (standardBoxMark_mem_standardBox _ j)⟩
  obtain ⟨w, hwS, hwB⟩ : ∃ w ∈ N.curves.support, w ∉ B := by
    obtain ⟨s⟩ : Nonempty (Fin N.curves.m ⊕ Fin N.curves.l) := by
      by_cases hm : 0 < N.curves.m
      · exact ⟨.inl ⟨0, hm⟩⟩
      · exact ⟨.inr ⟨0, by omega⟩⟩
    have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hne := N.curves.notMem_range_endpoint (s := s) ht
      (fun a _ => by constructor <;> norm_num)
    have hmem : N.curves.curve s (1 / 2) ∈ N.curves.support :=
      mem_iUnion.2 ⟨s, mem_image_of_mem _ ht⟩
    exact ⟨_, hmem, fun hB' => Set.disjoint_left.1 N.interior ⟨hmem, hne⟩ hB'⟩
  have hU := N.isPreconnected_compl_boxUnion
  have key : ∀ x ∈ (N.curves.support ∪ B)ᶜ, (x ∈ P ↔ x ∈ P') := by
    intro x hx
    set R := connectedComponentIn (N.curves.support ∪ B)ᶜ x with hR
    have hRo : IsOpen R := hK.connectedComponentIn
    have hxR : x ∈ R := mem_connectedComponentIn hx
    have hRK : R ⊆ (N.curves.support ∪ B)ᶜ := connectedComponentIn_subset _ _
    obtain ⟨z, hzB, hzcl, hzR⟩ : ∃ z, z ∉ B ∧ z ∈ closure R ∧ z ∉ R := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, -, hyR, hyc⟩ := hU R (closure R)ᶜ hRo isClosed_closure.isOpen_compl
        (fun z hz => by
          by_cases hzc : z ∈ closure R
          · exact Or.inl (hcon z hz hzc)
          · exact Or.inr hzc)
        ⟨x, fun hxB => hx (Or.inr hxB), hxR⟩
        ⟨w, hwB, fun hwc => hRK (hcon w hwB hwc) (Or.inl hwS)⟩
      exact hyc (subset_closure hyR)
    have hzK : z ∉ (N.curves.support ∪ B)ᶜ := by
      intro hzK
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hzcl _
        ((hK.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzK))
      have e1 := connectedComponentIn_eq hy1
      have e2 := connectedComponentIn_eq hy2
      exact hzR (by rw [hR, e2, ← e1]; exact mem_connectedComponentIn hzK)
    have hzS : z ∈ N.curves.support := by
      rw [mem_compl_iff, not_not] at hzK
      exact hzK.resolve_right hzB
    obtain ⟨s, t₀, ht₀, rfl⟩ := mem_iUnion.1 hzS
    exact CurveSystem.IsCoherent.mem_iff_of_mem_closure hB hP hP' ht₀
      (fun he => hzB (hend he)) hzB hzcl
  ext x
  by_cases hx : x ∈ (N.curves.support ∪ B)ᶜ
  · exact key x hx
  · exact iff_of_false (fun h => hx (hP.1 h)) (fun h => hx (hP'.1 h))

/-- In a planar network without curves, a coherent orientation that has a positively oriented
point is the orientation whose positive region is the whole complement of the boxes, the only
region of the network. -/
theorem PlanarNetwork.eq_compl_boxUnion_of_isCoherent (N : PlanarNetwork)
    (h : N.curves.m + N.curves.l = 0) {P : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) {x : ℂ} (hx : x ∈ P) :
    P = (boxUnion N.size N.chart)ᶜ := by
  have hs : N.curves.support = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨s, -⟩ := mem_iUnion.1 hz
    rcases s with a | a
    · have := a.2
      omega
    · have := a.2
      omega
  obtain ⟨h1, h2, -⟩ := hP
  rw [hs, empty_union] at h1 h2
  exact subset_antisymm h1
    ((N.isPreconnected_compl_boxUnion.subset_connectedComponentIn (h1 hx) subset_rfl).trans
      (h2 x hx))

/-- Two coherent orientations of a planar network with a common positively oriented point are
equal. -/
theorem PlanarNetwork.isCoherent_unique_of_mem (N : PlanarNetwork) {P P' : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    (hP' : N.curves.IsCoherent (boxUnion N.size N.chart) P') {x : ℂ} (hx : x ∈ P)
    (hx' : x ∈ P') : P = P' := by
  rcases Nat.eq_zero_or_pos (N.curves.m + N.curves.l) with h | h
  · rw [N.eq_compl_boxUnion_of_isCoherent h hP hx, N.eq_compl_boxUnion_of_isCoherent h hP' hx']
  · exact N.isCoherent_unique h hP hP'

end PlanarAlgebra
