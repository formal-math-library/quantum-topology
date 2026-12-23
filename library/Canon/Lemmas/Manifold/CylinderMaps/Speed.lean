import Canon.Lemmas.Manifold.CylinderMaps
import Canon.Lemmas.Manifold.IntervalOverPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vertical speed in a cylinder

A map into the cylinder `M × [0, 1]` that moves the vertical unit vector at a fixed vertical
speed moves heights at that speed; so the heights of the images of the two ends of a vertical
segment differ by the speed, and no such map is defined on an unbounded part of a half line.
-/

open Set Topology Manifold Fact.Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

/-- A real function of class `C¹` on a segment whose derivative has constant absolute value `ρ`
changes by `ρ` times the length of the segment. -/
theorem abs_sub_eq_of_abs_derivWithin_eq {G : ℝ → ℝ} {a b ρ : ℝ} (hab : a < b)
    (hG : ContDiffOn ℝ 1 G (Icc a b)) (h : ∀ r ∈ Icc a b, |derivWithin G (Icc a b) r| = ρ) :
    |G b - G a| = ρ * (b - a) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hcont : ContinuousOn (derivWithin G (Icc a b)) (Icc a b) :=
    hG.continuousOn_derivWithin hU le_rfl
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hconst : ∀ r ∈ Icc a b, derivWithin G (Icc a b) r = derivWithin G (Icc a b) a := by
    intro r hr
    by_contra hne
    have h1 := h r hr
    have h2 := h a ha
    have hord : OrdConnected (derivWithin G (Icc a b) '' Icc a b) :=
      (isPreconnected_Icc.image _ hcont).ordConnected
    have h0 : (0 : ℝ) ∈ derivWithin G (Icc a b) '' Icc a b := by
      refine hord.uIcc_subset (mem_image_of_mem _ hr) (mem_image_of_mem _ ha) ?_
      rcases abs_eq_abs.1 (h1.trans h2.symm) with e | e
      · exact absurd e hne
      · rw [e, mem_uIcc]
        rcases le_total 0 (derivWithin G (Icc a b) a) with h3 | h3
        · exact Or.inl ⟨by linarith, h3⟩
        · exact Or.inr ⟨h3, by linarith⟩
    obtain ⟨r', hr', e0⟩ := h0
    have hρ0 : ρ = 0 := by rw [← h r' hr', e0, abs_zero]
    rw [hρ0] at h1 h2
    exact hne ((abs_eq_zero.1 h1).trans (abs_eq_zero.1 h2).symm)
  have hdiffG : DifferentiableOn ℝ G (Icc a b) := hG.differentiableOn one_ne_zero
  have hK : ∀ r ∈ Icc a b, G r - derivWithin G (Icc a b) a * r =
      G a - derivWithin G (Icc a b) a * a := by
    have hdiff : DifferentiableOn ℝ (fun r => G r - derivWithin G (Icc a b) a * r) (Icc a b) :=
      hdiffG.sub ((differentiableOn_const _).mul differentiableOn_id)
    refine constant_of_derivWithin_zero hdiff fun r hr => ?_
    have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
    have hGd : HasDerivWithinAt G (derivWithin G (Icc a b) r) (Icc a b) r :=
      (hdiffG r hr').hasDerivWithinAt
    have hd : HasDerivWithinAt (fun r => G r - derivWithin G (Icc a b) a * r)
        (derivWithin G (Icc a b) r - derivWithin G (Icc a b) a * 1) (Icc a b) r :=
      hGd.sub ((hasDerivWithinAt_id r _).const_mul _)
    rw [hd.derivWithin (hU r hr'), hconst r hr']
    ring
  have e := hK b hb
  have e2 : G b - G a = derivWithin G (Icc a b) a * (b - a) := by linarith
  rw [e2, abs_mul, h a ha, abs_of_pos (sub_pos.2 hab)]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The norm of a vector of the line is the absolute value of its coordinate. -/
theorem norm_eq_abs_coord (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

/-- The chart sign of the interval has absolute value `1`. -/
theorem abs_chartSign (t : Icc (0 : ℝ) 1) : |IntervalOverPoint.chartSign t| = 1 := by
  unfold IntervalOverPoint.chartSign
  split_ifs <;> simp

section Height

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The rate at which the height of the image under a map into the cylinder changes along a
tangent vector is, up to sign, the vertical part of the image of that vector. -/
theorem abs_mfderiv_height_comp {f : N → M × Icc (0 : ℝ) 1} {p : N}
    (hf : MDifferentiableAt J ((𝓡 n).prod (𝓡∂ 1)) f p) (v : TangentSpace J p) :
    abs (α := ℝ) (mfderiv J 𝓘(ℝ, ℝ) (fun q => ((f q).2 : ℝ)) p v) =
      ‖(mfderiv J ((𝓡 n).prod (𝓡∂ 1)) f p v).2‖ := by
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (f p).2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : M × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f p) := mdifferentiableAt_snd
  have h3 : MDifferentiableAt J (𝓡∂ 1) (Prod.snd ∘ f) p := h2.comp p hf
  have e : (fun q => ((f q).2 : ℝ)) = Subtype.val ∘ (Prod.snd ∘ f) := rfl
  rw [e, mfderiv_comp p h1 h3, mfderiv_comp p h2 hf, mfderiv_snd]
  change abs (α := ℝ) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (f p).2
    (mfderiv J ((𝓡 n).prod (𝓡∂ 1)) f p v).2) = _
  refine (congrArg (abs (α := ℝ)) (IntervalOverPoint.mfderiv_subtypeVal (f p).2
    (mfderiv J ((𝓡 n).prod (𝓡∂ 1)) f p v).2)).trans ?_
  rw [abs_mul, abs_chartSign, one_mul]
  exact (norm_eq_abs_coord _).symm

end Height

/-- A map of class `C¹` of the cylinder to itself whose derivative moves the vertical unit vector
over `y` at the vertical speed `ρ` carries the two ends of the segment over `y` to heights at
distance `ρ`. -/
theorem abs_height_top_sub_height_bot {j : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1}
    (hj : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) 1 j) (y : M) {ρ : ℝ}
    (h : ∀ s : Icc (0 : ℝ) 1, ‖(mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j (y, s)
      ((0, EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))).2‖
        = ρ) :
    |((j (y, ⊤)).2 : ℝ) - (j (y, ⊥)).2| = ρ := by
  have hc : ContMDiff (𝓡∂ 1) ((𝓡 n).prod (𝓡∂ 1)) 1 (fun s : Icc (0 : ℝ) 1 => (y, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hh : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) 1 (fun q : M × Icc (0 : ℝ) 1 => ((j q).2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hj)
  set g : Icc (0 : ℝ) 1 → ℝ := fun s => ((j (y, s)).2 : ℝ) with hgdef
  have hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 g := hh.comp hc
  have hd : ∀ s : Icc (0 : ℝ) 1, abs (α := ℝ) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) g s 1) = ρ := by
    intro s
    have hjd : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j (y, s) :=
      (hj (y, s)).mdifferentiableAt one_ne_zero
    have e : g = (fun q : M × Icc (0 : ℝ) 1 => ((j q).2 : ℝ)) ∘
        fun s : Icc (0 : ℝ) 1 => (y, s) := rfl
    rw [e, mfderiv_comp s ((hh (y, s)).mdifferentiableAt one_ne_zero)
      ((hc s).mdifferentiableAt one_ne_zero), mfderiv_prod_right]
    change abs (α := ℝ) (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q : M × Icc (0 : ℝ) 1 => ((j q).2 : ℝ))
      (y, s) ((0 : EuclideanSpace ℝ (Fin n)), (1 : TangentSpace (𝓡∂ 1) s))) = ρ
    have e2 : (((0 : EuclideanSpace ℝ (Fin n)), (1 : TangentSpace (𝓡∂ 1) s)) :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
        IntervalOverPoint.chartSign s •
          ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [IntervalOverPoint.one_tangent_eq, Prod.smul_mk, smul_zero]
    have e3 := (congrArg (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j (y, s)) e2).trans
      ((mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j (y, s)).map_smul _ _)
    have e4 := congrArg
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => ‖u.2‖) e3
    refine (abs_mfderiv_height_comp hjd _).trans (e4.trans ?_)
    change ‖IntervalOverPoint.chartSign s •
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j (y, s)
        ((0, EuclideanSpace.single 0 1) :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))).2‖ = ρ
    rw [norm_smul, Real.norm_eq_abs, abs_chartSign, one_mul, h s]
  have hG : ContDiffOn ℝ 1 (g ∘ projIcc 0 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_comp_projIcc_iff.2 hg)
  have hdw : ∀ r ∈ Icc (0 : ℝ) 1,
      |derivWithin (g ∘ projIcc 0 1 zero_le_one) (Icc 0 1) r| = ρ := by
    intro r hr
    have e1 := mfderivWithin_comp_projIcc_one (I := 𝓘(ℝ, ℝ)) (f := g) (w := ⟨r, hr⟩)
    rw [mfderivWithin_eq_fderivWithin] at e1
    rw [← fderivWithin_derivWithin]
    exact (congrArg (abs (α := ℝ)) e1).trans (hd ⟨r, hr⟩)
  have e := abs_sub_eq_of_abs_derivWithin_eq zero_lt_one hG hdw
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⊤ := (projIcc_right _).trans (Subtype.ext rfl)
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = ⊥ := (projIcc_left _).trans (Subtype.ext rfl)
  rw [Function.comp_apply, Function.comp_apply, e1, e0, sub_zero, mul_one] at e
  exact e

/-- No map from `M × [0, ∞)` to the cylinder is, at all points over `y` beyond some height `ε`,
of class `C¹` with derivative moving the vertical unit vector at a fixed vertical speed `ρ > 0`:
the cylinder has height `1`. -/
theorem not_forall_norm_mfderiv_eq {f : M × EuclideanHalfSpace 1 → M × Icc (0 : ℝ) 1}
    {ε ρ : ℝ} (hρ : 0 < ρ) (y : M)
    (h : ∀ p : M × EuclideanHalfSpace 1, p.1 = y → ε < p.2.1 0 →
      ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) 1 f p ∧
        ‖(mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f p
          ((0, EuclideanSpace.single 0 1) :
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))).2‖ = ρ) :
    False := by
  set a : ℝ := max ε 0 + 1 with ha
  set b : ℝ := a + 2 / ρ with hb
  have hab : a < b := by
    rw [hb]
    linarith [div_pos two_pos hρ]
  let k : ℝ → EuclideanHalfSpace 1 := fun r => ⟨EuclideanSpace.single 0 (max r 0), by simp⟩
  let c : ℝ → M × EuclideanHalfSpace 1 := fun r => (y, k r)
  let G : ℝ → ℝ := fun r => ((f (c r)).2 : ℝ)
  have key : ∀ r ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 G r ∧
      abs (α := ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G r 1) = ρ := by
    intro r hr
    have hr0 : 0 < r := by
      have := le_max_right ε 0
      linarith [hr.1]
    have hrε : ε < r := by
      have := le_max_left ε 0
      linarith [hr.1]
    have hev : (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (max t 0) :
        EuclideanSpace ℝ (Fin 1))) =ᶠ[𝓝 r] fun t => t • EuclideanSpace.single (0 : Fin 1) 1 := by
      filter_upwards [lt_mem_nhds hr0] with t ht
      rw [max_eq_left ht.le]
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hkc : ContinuousAt k r := by
      refine Continuous.continuousAt (Continuous.subtype_mk ?_ _)
      have h' : (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (max t 0) :
          EuclideanSpace ℝ (Fin 1))) = fun t : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => max t 0) := by
        funext t
        ext i
        rw [Subsingleton.elim i 0]
        simp
      rw [h']
      fun_prop
    have hkd : HasFDerivAt (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (max t 0) :
        EuclideanSpace ℝ (Fin 1)))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) r :=
      ((hasFDerivAt_id r).smul_const _).congr_of_eventuallyEq hev
    have hkm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 k r := by
      rw [contMDiffAt_iff_target]
      refine ⟨hkc, ?_⟩
      have h1 : ContDiffAt ℝ 1 (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (max t 0) :
          EuclideanSpace ℝ (Fin 1))) r :=
        ((contDiff_id.smul contDiff_const).contDiffAt).congr_of_eventuallyEq hev
      refine h1.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [mfld_simps, chartAt_self_eq]
      rfl
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡∂ 1)) 1 c r := contMDiffAt_const.prodMk hkm
    obtain ⟨hf, hn⟩ := h (c r) rfl (by
      change ε < (EuclideanSpace.single (0 : Fin 1) (max r 0) : EuclideanSpace ℝ (Fin 1)) 0
      simpa [max_eq_left hr0.le] using hrε)
    have hfd : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) f (c r) :=
      hf.mdifferentiableAt one_ne_zero
    have hh : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) 1
        (fun q : M × EuclideanHalfSpace 1 => ((f q).2 : ℝ)) (c r) :=
      (contMDiff_subtypeVal_Icc (n := 1) _).comp (c r) (contMDiffAt_snd.comp (c r) hf)
    refine ⟨hh.comp r hcm, ?_⟩
    have hkmf : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) k r =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [(hkm.mdifferentiableAt one_ne_zero).mfderiv]
      simp only [mfld_simps, chartAt_self_eq]
      rw [fderivWithin_univ]
      exact hkd.fderiv
    have hcmf : mfderiv 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡∂ 1)) c r (1 : ℝ) =
        ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [mfderiv_prodMk mdifferentiableAt_const (hkm.mdifferentiableAt one_ne_zero), hkmf,
        mfderiv_const]
      refine Prod.ext rfl ?_
      change (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = _
      rw [one_smul]
    have e : G = (fun q : M × EuclideanHalfSpace 1 => ((f q).2 : ℝ)) ∘ c := rfl
    rw [e, mfderiv_comp r (hh.mdifferentiableAt one_ne_zero)
      (hcm.mdifferentiableAt one_ne_zero)]
    change abs (α := ℝ) (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun q : M × EuclideanHalfSpace 1 => ((f q).2 : ℝ)) (c r)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡∂ 1)) c r (1 : ℝ))) = ρ
    rw [hcmf]
    exact (abs_mfderiv_height_comp hfd _).trans hn
  have hG : ContDiffOn ℝ 1 G (Icc a b) := fun r hr =>
    (contMDiffAt_iff_contDiffAt.1 (key r hr).1).contDiffWithinAt
  have hd : ∀ r ∈ Icc a b, |derivWithin G (Icc a b) r| = ρ := by
    intro r hr
    have hdiff : DifferentiableAt ℝ G r :=
      (contMDiffAt_iff_contDiffAt.1 (key r hr).1).differentiableAt one_ne_zero
    have e5 : deriv G r = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G r 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hdiff.derivWithin (uniqueDiffOn_Icc hab r hr), e5]
    exact (key r hr).2
  have e := abs_sub_eq_of_abs_derivWithin_eq hab hG hd
  have e2 : ρ * (b - a) = 2 := by
    rw [hb]
    field_simp
    ring
  have h1 : G b ∈ Icc (0 : ℝ) 1 := (f (c b)).2.2
  have h2 : G a ∈ Icc (0 : ℝ) 1 := (f (c a)).2.2
  have h3 : |G b - G a| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  rw [e, e2] at h3
  norm_num at h3

end Manifold.Cylinder
