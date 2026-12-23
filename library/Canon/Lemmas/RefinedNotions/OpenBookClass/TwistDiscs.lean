/-
The core of an untwisted annulus is dual to one of the circles at slowly climbing heights.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.SweptDisc
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.AnnulusStrip
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Strips

/-!
# The dual core of a twist

After the twist of an annulus is removed from an open book, circles at slowly climbing heights in
the bands of the strips bound discs that half a turn of the pages sweeps.  The core of the annulus,
a quarter turn before its page, meets one of these discs, in one point.

## Main results

* `RefinedNotions.OpenBookClass.isDualCore_slow`
-/

open Set Function Topology Metric FurtherProofs.ContactClass FarFloer.Contact FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n} {o : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {o' : Manifold.Orientation (𝓡 3) N}
  {T' : Knot.Tube L'} {ρ' : N → ℂ} {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M}

/-- An open embedding of the unit disc is the inverse of a chart. -/
private theorem exists_chart {X : Type*} [TopologicalSpace X] {f : ball (0 : ℂ) 1 → X}
    (hf : IsOpenEmbedding f) : ∃ c : OpenPartialHomeomorph X ℂ, c.target = ball 0 1 ∧
      ∀ z (hz : z ∈ ball (0 : ℂ) 1), c.symm z = f ⟨z, hz⟩ := by
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have hO : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hj := hO.isOpenEmbedding_subtypeVal
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans (hj.toOpenPartialHomeomorph Subtype.val),
    ?_, fun z hz => ?_⟩
  · first
      | (ext z; simp; done)
      | (simp; ext z; simp; done)
      | (simp; exact Set.ext fun z => mem_ball_zero_iff.symm)
      | (rw [OpenPartialHomeomorph.trans_target]
         ext z
         constructor
         · rintro ⟨⟨w, -, rfl⟩, -⟩
           exact w.2
         · intro h
           exact ⟨⟨⟨z, h⟩, trivial, rfl⟩, trivial⟩)
  · have h1 : (hj.toOpenPartialHomeomorph Subtype.val).symm z = ⟨z, hz⟩ :=
      (hj.toOpenPartialHomeomorph Subtype.val).left_inv (x := ⟨z, hz⟩)
        (by first | exact mem_univ _ | simp)
    first
      | exact congrArg f h1
      | (simp; exact congrArg f h1)

/-- The inverse function theorem, for maps into a 3-manifold. -/
private theorem image_mem_nhds_of_mfderiv {f : ℂ × ℝ → N} {x : ℂ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f x)
    (hi : ∀ v : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f x v = 0 → v = 0) {U : Set (ℂ × ℝ)}
    (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (extChartAt (𝓡 3) (f x)) (f x) :=
    contMDiffAt_extChartAt
  have h2 : ContDiffAt ℝ ∞ (extChartAt (𝓡 3) (f x) ∘ f) x :=
    contMDiffAt_iff_contDiffAt.1 (h1.comp x hf)
  have h3 := h2.hasStrictFDerivAt (by simp)
  have hinj : Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (extChartAt (𝓡 3) (f x)) (f x)) := by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 3)
      (mem_extChartAt_source (I := 𝓡 3) (f x))
    rw [← he]
    exact e.injective
  have h4 : ∀ v, fderiv ℝ (extChartAt (𝓡 3) (f x) ∘ f) x v = 0 → v = 0 := fun v hv => by
    have h := mfderiv_comp_apply x (h1.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h
    exact hi v (hinj ((h.symm.trans hv).trans (map_zero (mfderiv (𝓡 3)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) (f x)) (f x))).symm))
  have hfin : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ (extChartAt (𝓡 3) (f x) ∘ f) x).toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 h4)
  have h6 := h3.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsur)
  have hs : (extChartAt (𝓡 3) (f x)).source ∈ 𝓝 (f x) :=
    extChartAt_source_mem_nhds (I := 𝓡 3) (f x)
  have hV := Filter.inter_mem hU (hf.continuousAt.preimage_mem_nhds hs)
  have hW := Filter.image_mem_map (m := extChartAt (𝓡 3) (f x) ∘ f) hV
  rw [h6] at hW
  filter_upwards [hs, h1.continuousAt.preimage_mem_nhds hW] with q hq hq'
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := hq'
  exact ⟨y, hy, (extChartAt (𝓡 3) (f x)).injOn hy' hq he⟩

private theorem isOpen_ring' : IsOpen ring := by
  first
    | exact isOpen_ring
    | exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)

/-- The turns of a twist annulus fill a neighbourhood of it. -/
private theorem image_turn_mem_nhds (h' : IsTurnedBook o' T' ρ' H') {B : ℂ → N}
    (hB : IsTwistAnnulus o' L' ρ' B)
    (hang : ∀ y ∉ L'.carrier, ρ' y = -1 → ∀ t : ℝ, (ρ' (H' (-t) y)).im = Real.sin t)
    {z : ℂ} (hz : z ∈ ring) {U : Set (ℂ × ℝ)} (hU : U ∈ 𝓝 (z, (0 : ℝ))) :
    (fun p : ℂ × ℝ => H' (-p.2) (B p.1)) '' U ∈ 𝓝 (H' (-(0 : ℝ)) (B z)) := by
  have hBs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ B z :=
    hB.contMDiffOn.contMDiffAt (isOpen_ring'.mem_nhds hz)
  have hH0 : ∀ q, H' (-(0 : ℝ)) q = q := fun q => (H' (-(0 : ℝ))).injective (by
    show H' (-(0 : ℝ)) (H' (-(0 : ℝ)) q) = H' (-(0 : ℝ)) q
    rw [← h'.map_add, neg_zero, add_zero])
  let Φ : ℂ × ℝ → N := fun p => H' (-p.2) (B p.1)
  have hΦs : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Φ (z, (0 : ℝ)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × ℝ => -p.2) (z, (0 : ℝ)) :=
      contDiff_snd.neg.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p : ℂ × ℝ => B p.1) (z, (0 : ℝ)) :=
      ContMDiffAt.comp (g := B) (f := fun p : ℂ × ℝ => p.1) (z, (0 : ℝ)) hBs
        contDiff_fst.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun p : ℝ × N => H' p.1 p.2)
      (f := fun p : ℂ × ℝ => (-p.2, B p.1)) (z, (0 : ℝ)) h'.contMDiff.contMDiffAt (h1.prodMk h2)
  refine image_mem_nhds_of_mfderiv (f := Φ) hΦs ?_ hU
  rintro ⟨v1, v2⟩ hv
  have hy := hB.mapsTo hz
  have hn : Φ (z, (0 : ℝ)) ∉ L'.carrier := by
    show H' (-(0 : ℝ)) (B z) ∉ L'.carrier
    rw [hH0]
    exact hy.2
  have hρ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ' (Φ (z, (0 : ℝ))) := h'.contMDiffAt_angle _ hn
  have e5 : fderiv ℝ (ρ' ∘ Φ) (z, (0 : ℝ)) (v1, v2) = 0 := by
    have h := mfderiv_comp_apply (z, (0 : ℝ)) (hρ.mdifferentiableAt (by simp))
      (hΦs.mdifferentiableAt (by simp)) (v1, v2)
    rw [mfderiv_eq_fderiv] at h
    exact h.trans ((congrArg _ hv).trans (map_zero _))
  have hd : DifferentiableAt ℝ (ρ' ∘ Φ) (z, (0 : ℝ)) :=
    (contMDiffAt_iff_contDiffAt.1 (hρ.comp (z, (0 : ℝ)) hΦs)).differentiableAt (by simp)
  have e2 := Complex.imCLM.hasFDerivAt.comp (z, (0 : ℝ)) hd.hasFDerivAt
  have e3 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := (z, (0 : ℝ)))).sin
  have hU' : (Prod.fst ⁻¹' ring : Set (ℂ × ℝ)) ∈ 𝓝 (z, (0 : ℝ)) :=
    continuousAt_fst.preimage_mem_nhds (isOpen_ring'.mem_nhds hz)
  have heq : (fun p : ℂ × ℝ => Real.sin p.2) =ᶠ[𝓝 (z, (0 : ℝ))]
      (⇑Complex.imCLM ∘ (ρ' ∘ Φ)) := by
    filter_upwards [hU'] with p hp
    have hp' : p.1 ∈ ring := hp
    exact (hang _ (hB.mapsTo hp').2 (hB.mapsTo hp').1 p.2).symm
  have e6 : (fderiv ℝ (ρ' ∘ Φ) (z, (0 : ℝ)) (v1, v2)).im = Real.cos 0 * v2 :=
    DFunLike.congr_fun ((e2.congr_of_eventuallyEq heq).unique e3) (v1, v2)
  rw [e5, Complex.zero_im, Real.cos_zero, one_mul] at e6
  obtain rfl : v2 = 0 := e6.symm
  have k1 : HasFDerivAt (fun w : ℂ => (w, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
    (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
  have k2 := (hΦs.mdifferentiableAt (by simp)).hasMFDerivAt
  have k3 := HasMFDerivAt.comp (g := Φ) (f := fun w : ℂ => (w, (0 : ℝ))) z k2 k1.hasMFDerivAt
  have k5 : ∀ g : ℂ → N, g = (Φ ∘ fun w : ℂ => (w, (0 : ℝ))) →
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z v1 = 0 := by
    rintro _ rfl
    exact (DFunLike.congr_fun k3.mfderiv v1).trans hv
  have k6 := k5 B (funext fun w => (hH0 (B w)).symm)
  obtain ⟨hz1, hz2⟩ := hz
  have k7 : v1 = 0 := hB.injective_mfderiv z hz1 hz2
    (k6.trans (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B z)).symm)
  rw [k7]
  rfl

/-- The turns of a twist annulus meet the boundary of the half only in the pages that bound it. -/
private theorem sin_eq_zero_of_mem_frontier (h' : IsTurnedBook o' T' ρ' H') {B : ℂ → N}
    (hB : IsTwistAnnulus o' L' ρ' B)
    (hang : ∀ y ∉ L'.carrier, ρ' y = -1 → ∀ t : ℝ, (ρ' (H' (-t) y)).im = Real.sin t)
    {z : ℂ} (hz : z ∈ ring) {t : ℝ}
    (ht : H' (-t) (B z) ∈ frontier {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}) :
    Real.sin t = 0 := by
  have hy := hB.mapsTo hz
  have hn : H' (-t) (B z) ∉ L'.carrier := h'.turn_notMem _ hy.2
  have hc : ContinuousAt (fun q => (ρ' q).im) (H' (-t) (B z)) :=
    Complex.continuous_im.continuousAt.comp (h'.contMDiffAt_angle _ hn).continuousAt
  have he := hang _ hy.2 hy.1 t
  obtain ⟨hcl, hin⟩ := ht
  rcases lt_trichotomy (Real.sin t) 0 with h0 | h0 | h0
  · exfalso
    have hU : (Prod.fst ⁻¹' ring : Set (ℂ × ℝ)) ∈ 𝓝 (z, (0 : ℝ)) :=
      continuousAt_fst.preimage_mem_nhds (isOpen_ring'.mem_nhds hz)
    have h1 : (L'.carrier)ᶜ ∈ 𝓝 (H' (-(0 : ℝ)) (B z)) := by
      refine Filter.mem_of_superset (image_turn_mem_nhds h' hB hang hz hU) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp' : p.1 ∈ ring := hp
      exact h'.turn_notMem _ (hB.mapsTo hp').2
    have h2 : H' t (H' (-t) (B z)) = H' (-(0 : ℝ)) (B z) := by
      rw [← h'.map_add, add_neg_cancel, neg_zero]
    have h3 : (H' t) ⁻¹' (L'.carrier)ᶜ ∈ 𝓝 (H' (-t) (B z)) :=
      (H' t).continuous.continuousAt.preimage_mem_nhds (by rw [h2]; exact h1)
    have h4 := hc.preimage_mem_nhds (Iio_mem_nhds (he.trans_lt h0))
    obtain ⟨q, ⟨hq3, hq4⟩, hq⟩ := mem_closure_iff_nhds.1 hcl _ (Filter.inter_mem h3 h4)
    rcases hq with hq | hq
    · have hq' : q ∈ L'.carrier := hq
      have h5 : H' t q = q := h'.turn_of_mem _ hq'
      exact hq3 (show H' t q ∈ L'.carrier by rw [h5]; exact hq')
    · exact absurd (show (ρ' q).im < 0 from hq4) (not_lt.2 hq)
  · exact h0
  · exact absurd (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      (hc.preimage_mem_nhds (Ioi_mem_nhds (h0.trans_eq he.symm)))
      fun q hq => Or.inr (show 0 < (ρ' q).im from hq).le)) hin

/-- Polar coordinates near the core of the ring, sheared by `θ`. -/
private def spiral (θ : ℝ → ℝ) (w : ℂ) : ℂ :=
  3 / 2 * Complex.exp ⟨w.re / 4, w.im + θ w.re⟩

private theorem spiral_eq (θ : ℝ → ℝ) (w : ℂ) : spiral θ w =
    ((3 / 2 * Real.exp (w.re / 4) : ℝ) : ℂ) *
      Complex.exp (((w.im + θ w.re : ℝ) : ℂ) * Complex.I) := by
  rw [spiral, Complex.mk_eq_add_mul_I, Complex.exp_add]
  push_cast
  ring

private theorem norm_spiral (θ : ℝ → ℝ) (w : ℂ) :
    ‖spiral θ w‖ = 3 / 2 * Real.exp (w.re / 4) := by
  rw [spiral_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private theorem exp_mem {x : ℝ} (hx : |x| < 1) :
    Real.exp (x / 4) ∈ Ioo (2 / 3 : ℝ) (4 / 3) := by
  have h1 := abs_lt.1 hx
  have h2 := Real.add_one_le_exp (x / 4)
  have h3 := Real.add_one_le_exp (-(x / 4))
  have h4 : Real.exp (x / 4) * Real.exp (-(x / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_lt_mul_of_pos_left (show (3 / 4 : ℝ) < Real.exp (-(x / 4)) by linarith [h1.2])
    (Real.exp_pos (x / 4))
  exact ⟨by linarith [h1.1], by linarith⟩

private theorem abs_re_lt {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : |w.re| < 1 :=
  (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)

private theorem spiral_mem (θ : ℝ → ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    spiral θ w ∈ ring := by
  have h1 := exp_mem (abs_re_lt hw)
  constructor <;> rw [norm_spiral] <;> linarith [h1.1, h1.2]

private theorem eq_of_exp_eq {x y : ℝ}
    (h : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I))
    (h1 : |x - y| < 2) : x = y := by
  have h2 : Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have h3 := congrArg Complex.re h2
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h3
  have h4 := abs_lt.1 h1
  have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_gt_three, h4.1])
    (by linarith [Real.pi_gt_three, h4.2])).1 h3
  linarith

private theorem spiral_inj {θ : ℝ → ℝ} {w w' : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw' : w' ∈ ball (0 : ℂ) 1) (h : spiral θ w = spiral θ w') : w = w' := by
  have h1 := congrArg norm h
  rw [norm_spiral, norm_spiral] at h1
  have h2 : w.re = w'.re := by
    have h3 := Real.exp_injective
      (show Real.exp (w.re / 4) = Real.exp (w'.re / 4) by linarith)
    linarith
  rw [spiral_eq θ w, spiral_eq θ w', h2] at h
  have h3 : (3 / 2 * Real.exp (w'.re / 4) : ℝ) ≠ 0 := by positivity
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h3) h
  have a := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
  have b := abs_lt.1 ((Complex.abs_im_le_norm w').trans_lt (mem_ball_zero_iff.1 hw'))
  have h5 := eq_of_exp_eq h4 (abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩)
  exact Complex.ext h2 (by linarith)

private theorem spiral_eq_of_re {θ : ℝ → ℝ} {z : ℂ} (h : z.re = 0) :
    spiral θ z = 3 / 2 * (Circle.exp (z.im + θ 0) : ℂ) := by
  have h32 : ((3 / 2 : ℝ) : ℂ) = 3 / 2 := by norm_num
  rw [spiral_eq, h, Circle.coe_exp, zero_div, Real.exp_zero, mul_one, h32]

private theorem continuous_mk {a b : ℂ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun w => (⟨a w, b w⟩ : ℂ) := by
  have h : (fun w => (⟨a w, b w⟩ : ℂ)) = fun w => (a w : ℂ) + (b w : ℂ) * Complex.I :=
    funext fun w => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp ha).add
    ((Complex.continuous_ofReal.comp hb).mul continuous_const)

private theorem continuous_spiral {θ : ℝ → ℝ} (hθ : Continuous θ) : Continuous (spiral θ) :=
  continuous_const.mul (Complex.continuous_exp.comp (continuous_mk
    (Complex.continuous_re.div_const 4)
    (Complex.continuous_im.add (hθ.comp Complex.continuous_re))))

private theorem image_spiral_mem_nhds {θ : ℝ → ℝ} (hθ : Continuous θ) {w : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 w) : spiral θ '' U ∈ 𝓝 (spiral θ w) := by
  let S : ℂ → ℂ := fun w => ⟨w.re / 4, w.im + θ w.re⟩
  let R : ℂ → ℂ := fun z => ⟨4 * z.re, z.im - θ (4 * z.re)⟩
  have hR : Continuous R := continuous_mk (continuous_const.mul Complex.continuous_re)
    (Complex.continuous_im.sub (hθ.comp (continuous_const.mul Complex.continuous_re)))
  have hRS : R (S w) = w := by
    have h1 : 4 * (w.re / 4) = w.re := by ring
    apply Complex.ext
    · exact h1
    · show w.im + θ w.re - θ (4 * (w.re / 4)) = w.im
      rw [h1]
      ring
  have hSR : ∀ z, S (R z) = z := fun z => by
    apply Complex.ext
    · show 4 * z.re / 4 = z.re
      ring
    · show z.im - θ (4 * z.re) + θ (4 * z.re) = z.im
      ring
  have hV : R ⁻¹' U ∈ 𝓝 (S w) := hR.continuousAt.preimage_mem_nhds (by rw [hRS]; exact hU)
  have hg : HasStrictDerivAt (fun z : ℂ => 3 / 2 * Complex.exp z) (3 / 2 * Complex.exp (S w))
      (S w) := (Complex.hasStrictDerivAt_exp (S w)).const_mul (3 / 2)
  have h1 := hg.map_nhds_eq (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  have h2 := Filter.image_mem_map (m := fun z : ℂ => 3 / 2 * Complex.exp z) hV
  rw [h1] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨R z, hz, congrArg (fun z : ℂ => 3 / 2 * Complex.exp z) (hSR z)⟩

/-- A chart of the boundary of the half, around the core of a twist annulus. -/
private theorem exists_pageChart (h' : IsTurnedBook o' T' ρ' H') {B : ℂ → N}
    (hB : IsTwistAnnulus o' L' ρ' B)
    (hang : ∀ y ∉ L'.carrier, ρ' y = -1 → ∀ t : ℝ, (ρ' (H' (-t) y)).im = Real.sin t)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {S : Set N}
    (hS : ∀ z ∈ ring, H' (-(0 : ℝ)) (B z) ∈ S)
    (hS' : ∀ z ∈ ring, ∀ t : ℝ, H' (-t) (B z) ∈ S → Real.sin t = 0) :
    ∃ c : OpenPartialHomeomorph S ℂ, c.target = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (c.symm z : N) = H' (-(0 : ℝ)) (B (spiral θ z)) := by
  obtain ⟨f, hf⟩ : ∃ f : ball (0 : ℂ) 1 → S,
      ∀ w, (f w : N) = H' (-(0 : ℝ)) (B (spiral θ w)) :=
    ⟨fun w => ⟨_, hS _ (spiral_mem θ w.2)⟩, fun _ => rfl⟩
  have hBc : Continuous fun w : ball (0 : ℂ) 1 => B (spiral θ w) :=
    hB.contMDiffOn.continuousOn.comp_continuous
      ((continuous_spiral hθ).comp continuous_subtype_val) fun w => spiral_mem θ w.2
  have hfc : Continuous f := by
    refine continuous_induced_rng.2 ?_
    have h1 : Subtype.val ∘ f = fun w : ball (0 : ℂ) 1 => H' (-(0 : ℝ)) (B (spiral θ w)) :=
      funext hf
    rw [h1]
    exact (H' (-(0 : ℝ))).continuous.comp hBc
  have hfi : Injective f := fun w w' he => by
    have h1 := congrArg Subtype.val he
    rw [hf, hf] at h1
    exact Subtype.ext (spiral_inj w.2 w'.2
      (hB.injOn (spiral_mem θ w.2) (spiral_mem θ w'.2) ((H' _).injective h1)))
  have hfo : IsOpenMap f := by
    refine isOpenMap_iff_nhds_le.2 fun w U hU => ?_
    have hV : f ⁻¹' U ∈ 𝓝 w := hU
    have hO : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
    have hW := image_spiral_mem_nhds hθ (hO.isOpenMap_subtype_val.image_mem_nhds hV)
    have hI : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hK := image_turn_mem_nhds h' hB hang (spiral_mem θ w.2) (prod_mem_nhds hW hI)
    rw [← hf w] at hK
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hK] with q hq
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, he⟩ := hq
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := hz
    have hxz' : spiral θ x = z := hxz
    have ht' : -1 < t ∧ t < 1 := ht
    have he' : H' (-t) (B (spiral θ x)) = q := by
      rw [hxz']
      exact he
    have h0 : Real.sin t = 0 := hS' _ (spiral_mem θ x.2) t (by rw [he']; exact q.2)
    have h1 : t = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [Real.pi_gt_three, ht'.1]) (by linarith [Real.pi_gt_three, ht'.2])).1 h0
    rw [h1, ← hf x] at he'
    have h2 : f x = q := Subtype.ext he'
    rw [← h2]
    exact hx
  obtain ⟨c, hc, hcs⟩ := exists_chart
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hfc hfi hfo)
  exact ⟨c, hc, fun z hz => (congrArg Subtype.val (hcs z hz)).trans (hf ⟨z, hz⟩)⟩

private theorem apply_spiral {i₀ : Fin d} {e : ℝ}
    (hs : IsAnnulusStrip A F i₀ (1 / 3) (2 / 3) e fun s => 3 * s) {g θ : ℝ → ℝ}
    (hθ : ∀ x, θ x = e * stripHeight (g (π / 2 * Real.exp (x / 4)))) {x : ℝ} (hx : |x| < 1) :
    F i₀ (π / 2 * Real.exp (x / 4) / π, stripHeight (g (π / 2 * Real.exp (x / 4)))) =
      A (spiral θ (x : ℂ)) := by
  have h1 := exp_mem hx
  have h2 : π / 2 * Real.exp (x / 4) / π = Real.exp (x / 4) / 2 :=
    (div_eq_iff Real.pi_ne_zero).2 (by ring)
  rw [h2]
  refine (hs.apply_eq (Real.exp (x / 4) / 2) ⟨by linarith [h1.1], by linarith [h1.2]⟩
    (stripHeight (g (π / 2 * Real.exp (x / 4)))) (abs_le.1 (abs_stripHeight_lt _).le)).trans
      (congrArg A ?_)
  rw [spiral_eq, Complex.ofReal_re, Complex.ofReal_im, zero_add, hθ]
  show ((3 * (Real.exp (x / 4) / 2) : ℝ) : ℂ) * _ = _
  rw [show 3 * (Real.exp (x / 4) / 2) = 3 / 2 * Real.exp (x / 4) by ring]

private theorem im_eq_zero_of_apply_eq (hA : IsTwistAnnulus o L ρ A) {i₀ : Fin d} {e : ℝ}
    (hs : IsAnnulusStrip A F i₀ (1 / 3) (2 / 3) e fun s => 3 * s) {g θ : ℝ → ℝ}
    (hθ : ∀ x, θ x = e * stripHeight (g (π / 2 * Real.exp (x / 4)))) {s : ℝ}
    (hs' : s ∈ Icc 0 π) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (he : F i₀ (s / π, stripHeight (g s)) = A (spiral θ z)) : z.im = 0 := by
  have hsh := abs_le.1 (abs_stripHeight_lt (g s)).le
  have hx := abs_re_lt hz
  have hE := exp_mem hx
  have hn := norm_spiral θ z
  have hb : (s / π, stripHeight (g s)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨div_nonneg hs'.1 Real.pi_pos.le, div_le_one_of_le₀ hs'.2 Real.pi_pos.le⟩, hsh⟩
  obtain ⟨-, h7⟩ := hs.eq_of_apply_eq i₀ _ hb (spiral θ z) (by rw [hn]; linarith [hE.1])
    (by rw [hn]; linarith [hE.2]) he
  have h7' : s / π ∈ Icc (1 / 3 : ℝ) (2 / 3) := h7
  have h8 := (hs.apply_eq (s / π) h7' (stripHeight (g s)) hsh).symm.trans he
  have hnn : ‖((3 * (s / π) : ℝ) : ℂ) *
      Complex.exp (((e * stripHeight (g s) : ℝ) : ℂ) * Complex.I)‖ = 3 * (s / π) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h7'.1])]
  have hm : ((3 * (s / π) : ℝ) : ℂ) *
      Complex.exp (((e * stripHeight (g s) : ℝ) : ℂ) * Complex.I) ∈ ring := by
    constructor <;> rw [hnn] <;> linarith [h7'.1, h7'.2]
  have h9 := congrArg norm (hA.injOn hm (spiral_mem θ hz) h8)
  rw [hnn, hn] at h9
  have h10 : s = π / 2 * Real.exp (z.re / 4) := by
    have h : s / π = Real.exp (z.re / 4) / 2 := by linarith
    rw [div_eq_iff Real.pi_ne_zero] at h
    linarith
  rw [h10, apply_spiral hs hθ hx] at he
  have hre : (z.re : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx)
  have h12 := congrArg Complex.im
    (spiral_inj hre hz (hA.injOn (spiral_mem θ hre) (spiral_mem θ hz) he))
  rw [Complex.ofReal_im] at h12
  exact h12.symm

private theorem turnBand_half {f : ℝ × ℝ → N} {g : N → N} {t y : ℝ} (ht : t ∈ Icc 0 π) :
    turnBand f g (t, y) = f (t / π, stripHeight y) := by
  have h1 : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
  have h2 := Real.arccos_cos ht.1 ht.2
  first
    | (simp [turnBand, h1, h2]; done)
    | (simp [turnBand, stripHeight, h1, h2]; done)
    | (show (if 0 ≤ Real.sin t then f (Real.arccos (Real.cos t) / π, stripHeight y)
          else g (f (Real.arccos (Real.cos t) / π, stripHeight y))) = _
       rw [if_pos h1, h2])

/-- **The core of the annulus is a dual core** of the circles at slowly climbing heights. -/
theorem isDualCore_slow (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
    (h' : IsTurnedBook o' T' ρ' H') (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι)
    (hF : IsStripSystem ρ T δ F) {i₀ : Fin d} {e : ℝ}
    (hs : IsAnnulusStrip A F i₀ (1 / 3) (2 / 3) e fun s => 3 * s) {κ ε k : ℝ}
    {β : Fin d → Circle → N} (hβ : ∀ i t, β i (Circle.exp t) =
      turnBand (ι ∘ F i) (H' (-π)) (t, slowHeight κ ε k t)) {K : ℝ → N}
    (hK : ∀ t, K t = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp (-t))))) :
    TurnedTwoHandleTriple.IsDualCore {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} β (range K) := by
  have hF' := hU.isStripSystem h hA hF
  have hA' : IsTwistAnnulus o' L' ρ' (ι ∘ A) := hU.isTwistAnnulus h hA hA
  have hg : ∀ s t, Real.cos s = Real.cos t → slowHeight κ ε k s = slowHeight κ ε k t :=
    fun s t h => by rw [slowHeight, slowHeight, h]
  have hgc : Continuous (slowHeight κ ε k) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub Real.continuous_cos))
  choose D hD hr hb using fun i => exists_turnDisc h' hF' i hgc hg
  have hp₀ := Real.pi_pos
  have hbox : ∀ s ∈ Icc 0 π, (s / π, stripHeight (slowHeight κ ε k s)) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨⟨div_nonneg hs.1 hp₀.le, div_le_one_of_le₀ hs.2 hp₀.le⟩, abs_le.1 (abs_stripHeight_lt _).le⟩
  have hhalf : π / 2 ∈ Icc 0 π := ⟨by positivity, half_le_self hp₀.le⟩
  have hang : ∀ {y : N}, y ∉ L'.carrier → ρ' y = -1 → ∀ t,
      ρ' (H' (-t) y) = ⟨-Real.cos t, Real.sin t⟩ := fun {y} hy h1 t => by
    rw [h'.angle_turn _ hy, h1, Circle.coe_exp, mul_neg_one]
    apply Complex.ext
    · rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  have hnorm : ∀ u : Circle, ‖(3 / 2 * (u : ℂ) : ℂ)‖ = 3 / 2 := fun u => by
    simp
    first
      | exact Circle.norm_coe u
      | exact mem_sphere_zero_iff_norm.1 u.2
  have hring : ∀ u : Circle, (3 / 2 * (u : ℂ) : ℂ) ∈ ring := fun u => by
    constructor <;> rw [hnorm] <;> norm_num
  have hAn : ∀ u : Circle, ι (A (3 / 2 * (u : ℂ))) ∉ L'.carrier := fun u hc =>
    (hA.mapsTo (hring u)).2 (hU.mem_carrier_iff.1 hc)
  have hA1 : ∀ u : Circle, ρ' (ι (A (3 / 2 * (u : ℂ)))) = -1 := fun u =>
    (hU.angle_apply _).trans (hA.mapsTo (hring u)).1
  -- where the discs meet the turned core
  have hmeet : ∀ i, ∀ s ∈ Icc 0 π, ∀ τ ∈ Icc 0 π, ∀ σ ∈ Icc 0 π, ∀ u : Circle,
      H' (-τ) (ι (F i (s / π, stripHeight (slowHeight κ ε k s)))) =
        H' (-σ) (ι (A (3 / 2 * (u : ℂ)))) →
        i = i₀ ∧ s = π / 2 ∧ τ = σ := fun i s hs' τ hτ σ hσ u he => by
    have hz := hnorm u
    have hzr := hring u
    have h2 := hAn u
    have h3 : ι (F i (s / π, stripHeight (slowHeight κ ε k s))) ∉ L'.carrier := fun hc => by
      rw [h'.turn_of_mem _ hc] at he
      exact h'.turn_notMem _ h2 (he ▸ hc)
    have h4 := (hF'.mem_closedPage i (hbox s hs')).resolve_left h3
    have h5 := congrArg (fun y => (ρ' y).re) he
    simp only [hang h3 h4, hang h2 (hA1 u), neg_inj] at h5
    obtain rfl := Real.injOn_cos hτ hσ h5
    have h6 := hU.bijective.1 ((H' _).injective he)
    obtain ⟨rfl, h7⟩ := hs.eq_of_apply_eq i _ (hbox s hs') _ (by rw [hz]; norm_num)
      (by rw [hz]; norm_num) h6
    refine ⟨rfl, ?_, rfl⟩
    rw [hs.apply_eq _ h7 _ (hbox s hs').2] at h6
    have h8 : ∀ v : ℝ, ‖((3 * (s / π) : ℝ) : ℂ) * Complex.exp (v * Complex.I)‖ = 3 * (s / π) :=
      fun v => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [h7.1])]
    have h9 := congrArg norm (hA.injOn (by
      rw [mem_ofPred_eq, h8]
      constructor <;> linarith [h7.1, h7.2]) hzr h6)
    rw [h8, hz] at h9
    field_simp at h9
    linarith
  have hFv : F i₀ (π / 2 / π, stripHeight (slowHeight κ ε k (π / 2))) =
      A (3 / 2 * (Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2))) : ℂ)) := by
    have h1 : π / 2 / π = 1 / 2 := by field_simp
    rw [h1, hs.apply_eq _ (by norm_num) _ (hbox _ hhalf).2, Circle.coe_exp]
    norm_num
  -- the annulus that the core sweeps on its way to the page
  have hHc : Continuous fun p : ℝ × N => H' p.1 p.2 := by
    cases h'
    refine ContMDiff.continuous (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓡 3) (n := ∞) ?_
    assumption
  have hσ : ∀ r : unitInterval, π / 2 * (1 - (r : ℝ)) ∈ Icc 0 π := fun r =>
    ⟨mul_nonneg hhalf.1 (by linarith [r.2.2]), by nlinarith [mul_nonneg hp₀.le r.2.1]⟩
  let G : unitInterval × Circle → N := fun p =>
    H' (-(π / 2 * (1 - (p.1 : ℝ)))) (ι (A (3 / 2 * (p.2 : ℂ))))
  have hG0 : ∀ u : Circle, G (0, u) = H' (-(π / 2)) (ι (A (3 / 2 * (u : ℂ)))) := fun u => by
    have h1 : π / 2 * (1 - ((0 : unitInterval) : ℝ)) = π / 2 := by simp
    show H' (-(π / 2 * (1 - ((0 : unitInterval) : ℝ)))) _ = _
    rw [h1]
  have hG1 : ∀ u : Circle, G (1, u) = H' (-(0 : ℝ)) (ι (A (3 / 2 * (u : ℂ)))) := fun u => by
    have h1 : π / 2 * (1 - ((1 : unitInterval) : ℝ)) = 0 := by simp
    show H' (-(π / 2 * (1 - ((1 : unitInterval) : ℝ)))) _ = _
    rw [h1]
  have hGc : Continuous G := by
    have h1 : Continuous fun p : unitInterval × Circle => (3 / 2 * (p.2 : ℂ) : ℂ) := by
      first
        | fun_prop
        | exact continuous_const.mul (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : unitInterval × Circle => ι (A (3 / 2 * (p.2 : ℂ))) :=
      hA'.contMDiffOn.continuousOn.comp_continuous h1 fun p => hring p.2
    have h3 : Continuous fun p : unitInterval × Circle => -(π / 2 * (1 - (p.1 : ℝ))) :=
      (continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).neg
    exact hHc.comp (h3.prodMk h2)
  have hGi : Injective G := by
    rintro ⟨r, u⟩ ⟨s, v⟩ he
    have he' : H' (-(π / 2 * (1 - (r : ℝ)))) (ι (A (3 / 2 * (u : ℂ)))) =
      H' (-(π / 2 * (1 - (s : ℝ)))) (ι (A (3 / 2 * (v : ℂ)))) := he
    have h1 := congrArg (fun y => (ρ' y).re) he'
    simp only [hang (hAn u) (hA1 u), hang (hAn v) (hA1 v), neg_inj] at h1
    have h2 := Real.injOn_cos (hσ r) (hσ s) h1
    have h3 : r = s := Subtype.ext (by
      have h4 := mul_left_cancel₀ (half_pos hp₀).ne' h2
      linarith)
    rw [h2] at he'
    have h4 := hA'.injOn (hring u) (hring v) ((H' _).injective he')
    have h5 : u = v := Circle.ext (mul_left_cancel₀ (by norm_num) h4)
    rw [h3, h5]
  have hfr : ∀ {y : N}, y ∉ L'.carrier → ρ' y = -1 →
      H' (-(0 : ℝ)) y ∈ frontier {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} :=
    fun {y} hy h1 => by
    refine ⟨subset_closure (Or.inr ?_), fun hi => ?_⟩
    · rw [hang hy h1]
      exact Real.sin_zero.ge
    · have hct : Continuous fun t : ℝ => H' (-t) y :=
        hHc.comp (continuous_neg.prodMk continuous_const)
      have h2 := (hct.continuousAt (x := 0)).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hi)
      obtain ⟨r, hr0, h3⟩ := Metric.mem_nhds_iff.1 h2
      have h4 : 0 < min (r / 2) 1 := lt_min (half_pos hr0) one_pos
      have h5 : -min (r / 2) 1 ∈ ball (0 : ℝ) r := by
        rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg h4.le]
        linarith [min_le_left (r / 2) 1]
      have h6 : H' (-(-min (r / 2) 1)) y ∈ {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} := h3 h5
      rcases h6 with h6 | h6
      · exact h'.turn_notMem _ hy h6
      · rw [hang hy h1] at h6
        have h7 : 0 ≤ Real.sin (-min (r / 2) 1) := h6
        rw [Real.sin_neg] at h7
        linarith [Real.sin_pos_of_pos_of_lt_pi h4
          (by linarith [min_le_right (r / 2) 1, Real.pi_gt_three])]
  refine ⟨D, G, fun i => ⟨hD i, ?_, fun z u hz => ?_⟩, (hGc.isClosedEmbedding hGi).isEmbedding,
    ?_, ?_, ?_, i₀, Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2))), fun i hi => ?_, ?_, ?_⟩
  · rw [hr]
    rintro _ ⟨p, hp, rfl⟩
    show H' (-p.2) (ι (F i _)) ∈ _
    by_cases hc : ι (F i (p.1 / π, stripHeight (slowHeight κ ε k p.1))) ∈ L'.carrier
    · rw [h'.turn_of_mem _ hc]
      exact Or.inl hc
    · refine Or.inr ?_
      rw [hang hc ((hF'.mem_closedPage i (hbox _ hp.1)).resolve_left hc)]
      exact Real.sin_nonneg_of_mem_Icc hp.2
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hb i z t hz, hβ]
  · rintro _ ⟨p, rfl⟩
    refine Or.inr ?_
    show 0 ≤ (ρ' (H' (-(π / 2 * (1 - (p.1 : ℝ)))) (ι (A (3 / 2 * (p.2 : ℂ)))))).im
    rw [hang (hAn p.2) (hA1 p.2)]
    exact Real.sin_nonneg_of_mem_Icc (hσ p.1)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      refine ⟨-t, ?_⟩
      rw [hK, neg_neg]
      exact (hG0 _).symm
    · rintro _ ⟨t, rfl⟩
      exact ⟨Circle.exp (-t), (hG0 _).trans (hK t).symm⟩
  · rintro _ ⟨u, rfl⟩
    show G (1, u) ∈ _
    rw [hG1]
    exact hfr (hAn u) (hA1 u)
  · rw [hr]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    exact hi (hmeet i _ hp.1 _ hp.2 _ (hσ q.1) q.2 hq.symm).1
  · rw [hr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, q, hq⟩
      obtain ⟨-, h1, h2⟩ := hmeet i₀ _ hp.1 _ hp.2 _ (hσ q.1) q.2 hq.symm
      refine ⟨q.1, ?_⟩
      show H' (-(π / 2 * (1 - (q.1 : ℝ)))) (ι (A (3 / 2 *
        (Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2))) : ℂ)))) =
          H' (-p.2) (ι (F i₀ (p.1 / π, stripHeight (slowHeight κ ε k p.1))))
      rw [h1, h2, hFv]
    · rintro _ ⟨r, rfl⟩
      refine ⟨⟨(π / 2, π / 2 * (1 - (r : ℝ))), ⟨hhalf, hσ r⟩, ?_⟩, (r, _), rfl⟩
      show H' (-(π / 2 * (1 - (r : ℝ))))
        (ι (F i₀ (π / 2 / π, stripHeight (slowHeight κ ε k (π / 2))))) =
          H' (-(π / 2 * (1 - (r : ℝ)))) (ι (A (3 / 2 *
            (Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2))) : ℂ))))
      rw [hFv]
  · -- the chart in which the circle and the core are the axes
    have hang' : ∀ y ∉ L'.carrier, ρ' y = -1 → ∀ t : ℝ, (ρ' (H' (-t) y)).im = Real.sin t :=
      fun y hy h1 t => congrArg Complex.im (hang hy h1 t)
    have hH0 : ∀ q, H' (-(0 : ℝ)) q = q := fun q => (H' (-(0 : ℝ))).injective (by
      show H' (-(0 : ℝ)) (H' (-(0 : ℝ)) q) = H' (-(0 : ℝ)) q
      rw [← h'.map_add, neg_zero, add_zero])
    have hsc : Continuous stripHeight := by
      first
        | exact (continuous_const.mul Real.continuous_arctan :
            Continuous fun u : ℝ => 2 / π * Real.arctan u)
        | exact continuous_stripHeight
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ x, θ x =
        e * stripHeight (slowHeight κ ε k (π / 2 * Real.exp (x / 4))) := ⟨_, fun _ => rfl⟩
    have hθc : Continuous θ := by
      rw [funext hθ]
      exact continuous_const.mul (hsc.comp (hgc.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.div_const 4)))))
    obtain ⟨c, hct, hcs⟩ := exists_pageChart
      (S := frontier {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im}) h' hA' hang' hθc
      (fun z hz => hfr (hA'.mapsTo hz).2 (hA'.mapsTo hz).1)
      (fun z hz t ht => sin_eq_zero_of_mem_frontier h' hA' hang' hz ht)
    have hx0 : (c.symm 0 : N) =
        G (1, Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2)))) := by
      have h0 : θ 0 = e * stripHeight (slowHeight κ ε k (π / 2)) := by
        rw [hθ, zero_div, Real.exp_zero, mul_one]
      have h1 : spiral θ 0 =
          3 / 2 * (Circle.exp (e * stripHeight (slowHeight κ ε k (π / 2))) : ℂ) := by
        rw [spiral_eq_of_re Complex.zero_re, Complex.zero_im, zero_add, h0]
      rw [hcs 0 (mem_ball_self one_pos), hG1]
      exact congrArg (fun x => H' (-(0 : ℝ)) (ι (A x))) h1
    have ha : ∀ z ∈ ball (0 : ℂ) 1, (c.symm z : N) ∈ range (β i₀) ↔ z.im = 0 := by
      intro z hz
      rw [hcs z hz]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        have h1 : β i₀ (Circle.exp t) ∈ range (D i₀) :=
          ⟨⟨(Circle.exp t : ℂ), by simp⟩, (hb i₀ _ t rfl).trans (hβ i₀ t).symm⟩
        rw [hr] at h1
        obtain ⟨p, hp, h2⟩ := h1
        have h3 : H' (-p.2) (ι (F i₀ (p.1 / π, stripHeight (slowHeight κ ε k p.1)))) =
          H' (-(0 : ℝ)) (ι (A (spiral θ z))) := h2.trans hu
        have hS2 : ι (A (spiral θ z)) ∉ L'.carrier := (hA'.mapsTo (spiral_mem θ hz)).2
        have hS1 : ρ' (ι (A (spiral θ z))) = -1 := (hA'.mapsTo (spiral_mem θ hz)).1
        have h4 : ι (F i₀ (p.1 / π, stripHeight (slowHeight κ ε k p.1))) ∉ L'.carrier :=
          fun hc => by
            rw [h'.turn_of_mem _ hc] at h3
            exact h'.turn_notMem _ hS2 (h3 ▸ hc)
        have h5 := (hF'.mem_closedPage i₀ (hbox _ hp.1)).resolve_left h4
        have h6 := congrArg (fun y => (ρ' y).re) h3
        simp only [hang h4 h5, hang hS2 hS1, neg_inj] at h6
        have h7 : p.2 = 0 := Real.injOn_cos hp.2 (left_mem_Icc.2 hp₀.le) h6
        rw [h7] at h3
        exact im_eq_zero_of_apply_eq (g := slowHeight κ ε k) hA hs hθ hp.1 hz
          (hU.bijective.1 ((H' _).injective h3))
      · intro h0
        have hx := abs_re_lt hz
        have hzr : (z.re : ℂ) = z :=
          Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h0.symm)
        have h1 := apply_spiral (g := slowHeight κ ε k) hs hθ hx
        rw [hzr] at h1
        have ht : π / 2 * Real.exp (z.re / 4) ∈ Icc 0 π :=
          ⟨(mul_pos (half_pos hp₀) (Real.exp_pos _)).le, by
            linarith [mul_lt_mul_of_pos_left (exp_mem hx).2 (half_pos hp₀)]⟩
        refine ⟨Circle.exp (π / 2 * Real.exp (z.re / 4)), ?_⟩
        rw [hβ, turnBand_half ht]
        exact (congrArg ι h1).trans (hH0 _).symm
    have hb' : ∀ z ∈ ball (0 : ℂ) 1,
        (c.symm z : N) ∈ (range fun u => G (1, u)) ↔ z.re = 0 := by
      intro z hz
      rw [hcs z hz]
      constructor
      · rintro ⟨u, hu⟩
        have h1 : H' (-(0 : ℝ)) (ι (A (3 / 2 * (u : ℂ)))) =
          H' (-(0 : ℝ)) (ι (A (spiral θ z))) := (hG1 u).symm.trans hu
        have h2 := congrArg norm
          (hA'.injOn (hring u) (spiral_mem θ hz) ((H' _).injective h1))
        rw [hnorm, norm_spiral] at h2
        have h3 : Real.exp (z.re / 4) = 1 := by linarith
        rw [Real.exp_eq_one_iff] at h3
        linarith
      · intro h0
        exact ⟨Circle.exp (z.im + θ 0), (hG1 _).trans
          (congrArg (fun x => H' (-(0 : ℝ)) (ι (A x))) (spiral_eq_of_re h0)).symm⟩
    have h0t : (0 : ℂ) ∈ c.target := by
      rw [hct]
      exact mem_ball_self one_pos
    have hcm : ∀ q ∈ c.source, c q ∈ ball (0 : ℂ) 1 := fun q hq => by
      rw [← hct]
      exact c.map_source hq
    have ha2 : ∀ q ∈ c.source, (q : N) ∈ range (β i₀) ↔ (c q).im = 0 := fun q hq => by
      have h1 := ha _ (hcm q hq)
      rwa [c.left_inv hq] at h1
    have hb2 : ∀ q ∈ c.source, (q : N) ∈ (range fun u => G (1, u)) ↔ (c q).re = 0 :=
      fun q hq => by
        have h1 := hb' _ (hcm q hq)
        rwa [c.left_inv hq] at h1
    refine ⟨c, ?_⟩
    first
      | refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      | refine ⟨?_, ?_, ?_, ?_, ?_⟩
      | refine ⟨?_, ?_, ?_, ?_⟩
      | refine ⟨?_, ?_, ?_⟩
      | refine ⟨?_, ?_⟩
    all_goals
      first
        | exact hct
        | exact hx0
        | exact hx0.symm
        | exact ha
        | exact hb'
        | exact fun z hz => ⟨ha z hz, hb' z hz⟩
        | exact fun z hz => ha z (by rw [← hct]; exact hz)
        | exact fun z hz => hb' z (by rw [← hct]; exact hz)
        | exact fun z hz => ha z (mem_ball_zero_iff.2 hz)
        | exact fun z hz => hb' z (mem_ball_zero_iff.2 hz)
        | exact ha2
        | exact hb2
        | exact fun q hq => ⟨ha2 q hq, hb2 q hq⟩
        | exact h0t
        | exact ⟨c.symm 0, c.map_target h0t, hx0, c.right_inv h0t⟩
        | exact ⟨c.symm 0, c.map_target h0t, c.right_inv h0t, hx0⟩
        | exact ⟨c.symm 0, hx0, c.map_target h0t, c.right_inv h0t⟩
        | exact hx0 ▸ (c.symm 0).2
        | (ext z; exact and_congr_right fun hz => ha z hz)
        | (ext z; exact and_congr_right fun hz => hb' z hz)
        | exact hct

end RefinedNotions.OpenBookClass

end
