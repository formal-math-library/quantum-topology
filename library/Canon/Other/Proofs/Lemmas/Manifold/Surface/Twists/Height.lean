import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Skein.Curves
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The height of a curve in a band and the parallels of the core

The second variable of a band is a smooth function on its image, the height. The curves of
constant height are the parallels of the core. A curve is transverse to a parallel where its
height crosses that value with nonzero derivative; this happens at almost every height, and near
height zero the crossings with a parallel continue those with the core.

## Main results

* `Canon.IsAnnularBand.isTransverse_parallel_iff`
* `Canon.IsAnnularBand.volume_setOf_not_isTransverse`
* `Canon.IsAnnularBand.exists_continuation`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The second variable of a band, as a function on the surface; `0` off the band. -/
def bandHeight {α : Type*} (e : ℝ × ℝ → α) : α → ℝ := extend e Prod.snd 0

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

namespace IsAnnularBand

variable (he : IsAnnularBand (𝓡 2) e)
include he

/-- The height of a point of the band is its second variable. -/
lemma bandHeight_apply (q : ℝ × ℝ) : bandHeight e (e q) = q.2 :=
  (he.factorsThrough (g := Prod.snd) fun _ _ _ => rfl).extend_apply _ q

/-- The image of a band is open. -/
lemma isOpen_range : IsOpen (range e) := he.isLocalDiffeomorph.isOpen_range

/-- The height is smooth on the band. -/
lemma contMDiffAt_bandHeight (q : ℝ × ℝ) : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (bandHeight e) (e q) := by
  have hl := he.isLocalDiffeomorph q
  refine ((contDiff_snd.contMDiff.contMDiffAt).comp _
    hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with x hx
  conv_lhs => rw [← hl.localInverse_right_inv hx]
  exact he.bandHeight_apply _

/-- The differential of the height takes the image of a vector to its second variable. -/
lemma mfderiv_bandHeight (q z : ℝ × ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight e) (e q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q z) = z.2 := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (bandHeight e ∘ e) q = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [show bandHeight e ∘ e = Prod.snd from funext he.bandHeight_apply, mfderiv_eq_fderiv]
    exact fderiv_snd
  rw [mfderiv_comp q ((he.contMDiffAt_bandHeight q).mdifferentiableAt (by simp))
    (he.contMDiff.mdifferentiableAt (by simp))] at h
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L z) h

/-- The parallel of the core at height `s`. -/
def parallel (s : ℝ) : SimpleClosedCurve (𝓡 2) F where
  toFun t := e (t, s)
  contMDiff_toFun := he.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic t := he.periodic t s
  injective_mod a b h := (he.injective_mod _ _ h).2
  immersion t h := by
    have hd : HasFDerivAt (fun u : ℝ => (u, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
    have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := e) (f := fun u : ℝ => (u, s))
      (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    rw [show (fun u => e (u, s)) = e ∘ fun u : ℝ => (u, s) from rfl, hc] at h
    have h0 := (he.bijective_mfderiv (t, s)).1
      (a₁ := ContinuousLinearMap.inl ℝ ℝ ℝ 1) (a₂ := 0) (by rw [map_zero]; exact h)
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h0)

/-- The points of a parallel are the points of the band of that height. -/
lemma mem_range_parallel_iff {s : ℝ} {x : F} :
    x ∈ (he.parallel s).range ↔ x ∈ range e ∧ bandHeight e x = s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨(t, s), rfl⟩, he.bandHeight_apply (t, s)⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    rw [he.bandHeight_apply] at h
    exact ⟨q.1, by change e (q.1, s) = e q; rw [← h]⟩

/-- Parallels of different heights are disjoint. -/
lemma disjoint_parallel {s s' : ℝ} (h : s ≠ s') :
    Disjoint (he.parallel s).range (he.parallel s').range :=
  disjoint_left.2 fun _ hx hx' =>
    h ((he.mem_range_parallel_iff.1 hx).2.symm.trans (he.mem_range_parallel_iff.1 hx').2)

/-- The height along a curve is smooth where the curve is in the band. -/
lemma contDiffAt_height_comp (g : SimpleClosedCurve (𝓡 2) F) {t : ℝ} (ht : g t ∈ range e) :
    ContDiffAt ℝ ∞ (fun u => bandHeight e (g u)) t := by
  obtain ⟨q, hq⟩ := ht
  exact contMDiffAt_iff_contDiffAt.1
    ((hq ▸ he.contMDiffAt_bandHeight q).comp t (g.contMDiff_toFun t))

/-- A curve is transverse to a parallel exactly when its height crosses that value with nonzero
derivative. -/
lemma isTransverse_parallel_iff (g : SimpleClosedCurve (𝓡 2) F) (s : ℝ) :
    (he.parallel s).IsTransverse g ↔
      ∀ t, g t ∈ range e → bandHeight e (g t) = s → deriv (fun u => bandHeight e (g u)) t ≠ 0 := by
  -- the statement at one common point
  have key : ∀ u t, e (u, s) = g t →
      (Submodule.span ℝ {(he.parallel s).velocity u, g.velocity t} = ⊤ ↔
        deriv (fun u => bandHeight e (g u)) t ≠ 0) := fun u t hut => by
    set D : ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2)) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (u, s)
    have hD : Bijective D := he.bijective_mfderiv (u, s)
    obtain ⟨z, hz⟩ := hD.2 (g.velocity t)
    have hv : (he.parallel s).velocity u = D (1, 0) := by
      have hd : HasFDerivAt (fun x : ℝ => (x, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const s u)
      have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) u (g := e) (f := fun x : ℝ => (x, s))
        (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hd.fderiv] at hc
      exact congrArg (fun L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2)) => L 1) hc
    have hderiv : deriv (fun u => bandHeight e (g u)) t = z.2 := by
      have hc := mfderiv_comp (I' := 𝓡 2) t (g := bandHeight e) (f := g.toFun)
        (hut ▸ (he.contMDiffAt_bandHeight (u, s)).mdifferentiableAt (by simp))
        (g.contMDiff_toFun.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hc
      have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hc
      refine this.trans ?_
      change mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight e) (g t) (g.velocity t) = z.2
      rw [← hz, ← hut]
      exact he.mfderiv_bandHeight (u, s) z
    rw [hv, ← hz, hderiv, ← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image]
    constructor
    · intro htop hz0
      have hle : Submodule.span ℝ {((1 : ℝ), (0 : ℝ)), z} ≤
          LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) :=
        Submodule.span_le.2 fun v hv => by rcases hv with rfl | rfl <;> simp [hz0]
      obtain ⟨v, hv, hvz⟩ : D (0, 1) ∈
          Submodule.map (D : ℝ × ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))
            (Submodule.span ℝ {((1 : ℝ), (0 : ℝ)), z}) := by
        rw [htop]
        trivial
      have := hle hv
      simp [hD.1 hvz] at this
    · intro hz0
      rw [Submodule.eq_top_iff'.2 fun v : ℝ × ℝ => Submodule.mem_span_pair.2
        ⟨v.1 - v.2 / z.2 * z.1, v.2 / z.2, ?_⟩, Submodule.map_top]
      · exact LinearMap.range_eq_top.2 hD.2
      · ext <;> simp [div_mul_cancel₀ _ hz0]
  constructor
  · intro h t ht hts
    obtain ⟨u, hu⟩ := he.mem_range_parallel_iff.2 ⟨ht, hts⟩
    exact (key u t hu).1 (h u t hu)
  · intro h u t hut
    obtain ⟨h₁, h₂⟩ := he.mem_range_parallel_iff.1 (show g t ∈ (he.parallel s).range from ⟨u, hut⟩)
    exact (key u t hut).2 (h t h₁ h₂)

/-- A curve is transverse to almost every parallel. -/
lemma volume_setOf_not_isTransverse (g : SimpleClosedCurve (𝓡 2) F) :
    MeasureTheory.volume {s | ¬(he.parallel s).IsTransverse g} = 0 := by
  set y := fun u => bandHeight e (g u) with hy
  set C := {t | g t ∈ range e ∧ deriv y t = 0} with hC
  refine MeasureTheory.measure_mono_null (t := y '' C) (fun s hs => ?_) ?_
  · rw [mem_ofPred_eq, he.isTransverse_parallel_iff] at hs
    push Not at hs
    obtain ⟨t, h₁, h₂, h₃⟩ := hs
    exact ⟨t, ⟨h₁, h₃⟩, h₂⟩
  · refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv y t)) (fun t ht => ?_)
      fun t ht => ?_
    · exact ((he.contDiffAt_height_comp g ht.1).differentiableAt (by simp)).hasDerivAt
        |>.hasFDerivAt.hasFDerivWithinAt
    · simp [ContinuousLinearMap.det, ht.2]

/-- Every interval contains heights, avoiding any given finite set, whose parallels are transverse
to each of finitely many given curves. -/
lemma exists_isTransverse_parallel {ι : Type*} [Finite ι] (g : ι → SimpleClosedCurve (𝓡 2) F)
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Finite) :
    ∃ s ∈ Ioo a b, s ∉ S ∧ ∀ i, (he.parallel s).IsTransverse (g i) := by
  have hnull : MeasureTheory.volume ((⋃ i, {s | ¬(he.parallel s).IsTransverse (g i)}) ∪ S) = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_iUnion_null fun i => he.volume_setOf_not_isTransverse (g i))
      (hS.measure_zero _)
  obtain ⟨s, hs, hs'⟩ := not_subset.1 fun h : Ioo a b ⊆ _ => by
    have := MeasureTheory.measure_mono_null h hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [mem_union, not_or, mem_iUnion] at hs'
  exact ⟨s, hs, hs'.2, fun i => not_not.1 fun h => hs'.1 ⟨i, h⟩⟩

variable [T2Space F]

/-- Near height zero the crossings with a parallel continue those with the core, one for one,
towards the side given by the height and the direction of the crossing. -/
theorem exists_continuation {g : SimpleClosedCurve (𝓡 2) F}
    (hg : (he.parallel 0).IsTransverse g) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ δ > 0, ∀ s, |s| < δ → (he.parallel s).IsTransverse g ∧ ∃ τ : ℝ → ℝ,
      (∀ t₀, g t₀ ∈ (he.parallel 0).range → g (t₀ + τ t₀) ∈ (he.parallel s).range ∧ |τ t₀| < η₀ ∧
        (s ≠ 0 → 0 < s * deriv (fun u => bandHeight e (g u)) t₀ * τ t₀) ∧
        ∀ t₁, g t₁ ∈ (he.parallel 0).range → t₀ + τ t₀ = t₁ + τ t₁ → t₀ = t₁) ∧
      ∀ t, g t ∈ (he.parallel s).range → ∃ t₀, g t₀ ∈ (he.parallel 0).range ∧ t = t₀ + τ t₀ := by
  set y := fun u => bandHeight e (g u) with hy
  set Z := g.toFun ⁻¹' (he.parallel 0).range with hZdef
  have hZ : ∀ {t}, t ∈ Z ↔ g t ∈ range e ∧ y t = 0 := he.mem_range_parallel_iff
  have hcomp : IsCompact (he.parallel 0).range := by
    rw [SimpleClosedCurve.range, ← (he.parallel 0).periodic.image_Icc one_pos 0, zero_add]
    exact isCompact_Icc.image (he.parallel 0).contMDiff_toFun.continuous
  have hZc : IsClosed Z := hcomp.isClosed.preimage g.contMDiff_toFun.continuous
  have hne : ∀ t ∈ Z, deriv y t ≠ 0 := fun t ht =>
    (he.isTransverse_parallel_iff g 0).1 hg t (hZ.1 ht).1 (hZ.1 ht).2
  have hgper : ∀ (t : ℝ) (m : ℤ), g (t + m) = g t := fun t m => by
    simpa using g.periodic.int_mul m t
  -- intervals on which the height is strictly monotone
  have hloc : ∀ t ∈ Z, ∃ r > 0, ∀ u ∈ Icc (t - r) (t + r),
      g u ∈ range e ∧ 0 < deriv y t * deriv y u := fun t ht => by
    have h₁ : ∀ᶠ u in 𝓝 t, g u ∈ range e :=
      g.contMDiff_toFun.continuous.continuousAt.eventually (he.isOpen_range.mem_nhds (hZ.1 ht).1)
    have hc : ContinuousAt (deriv y) t :=
      (((he.contDiffAt_height_comp g (hZ.1 ht).1).fderiv_right (m := ∞)
        (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun u => fderiv_apply_one_eq_deriv)
    have h₂ : ∀ᶠ u in 𝓝 t, 0 < deriv y t * deriv y u :=
      (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.2 (hne t ht)))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h₁.and h₂)
    exact ⟨ε / 2, by positivity, fun u hu => hb (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])⟩
  choose! r hr hJ using hloc
  have hmono : ∀ t ∈ Z, ∀ ρ, ρ ≤ r t → StrictMonoOn (fun u => deriv y t * y u)
    (Icc (t - ρ) (t + ρ)) :=
    fun t ht ρ hρ => by
    have hsub : ∀ u ∈ Icc (t - ρ) (t + ρ), u ∈ Icc (t - r t) (t + r t) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd : ∀ u ∈ Icc (t - ρ) (t + ρ), DifferentiableAt ℝ y u := fun u hu =>
      (he.contDiffAt_height_comp g (hJ t ht u (hsub u hu)).1).differentiableAt (by simp)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => ((hd u hu).continuousAt.const_mul _).continuousWithinAt) fun u hu => ?_
    rw [deriv_const_mul _ (hd u (interior_subset hu))]
    exact (hJ t ht u (hsub u (interior_subset hu))).2
  -- finitely many crossings in a period, and a common radius
  have hfin : (Z ∩ Icc (-1) 2).Finite := by
    refine IsCompact.finite (isCompact_Icc.inter_left hZc)
      ⟨discreteTopology_subtype_iff.2 fun t ht => ?_⟩
    rw [← disjoint_iff, disjoint_principal_right]
    refine mem_nhdsWithin.2 ⟨Ioo (t - r t) (t + r t), isOpen_Ioo,
      ⟨by linarith [hr t ht.1], by linarith [hr t ht.1]⟩, fun u ⟨hu, hne'⟩ hu' => hne' ?_⟩
    refine (hmono t ht.1 (r t) le_rfl).injOn (Ioo_subset_Icc_self hu)
      ⟨by linarith [hr t ht.1], by linarith [hr t ht.1]⟩ ?_
    simp [(hZ.1 hu'.1).2, (hZ.1 ht.1).2]
  obtain ⟨η, hη, hηle, hηr⟩ : ∃ η, 0 < η ∧ η ≤ min η₀ 1 ∧ ∀ t ∈ Z ∩ Icc (-1) 2, 2 * η ≤ r t := by
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), η < min η₀ 1 ∧ ∀ t ∈ Z ∩ Icc (-1) 2, 2 * η < r t :=
      (gt_mem_nhds (lt_min hη₀ one_pos)).and ((eventually_all_finite hfin).2 fun t ht =>
        ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (gt_mem_nhds (hr t ht.1)))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    have hb' := @hb (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    exact ⟨ε / 2, by positivity, hb'.1.le, fun t ht => (hb'.2 t ht).le⟩
  -- in every period
  have hZall : ∀ t ∈ Z, 2 * η ≤ r (Int.fract t) ∧ Int.fract t ∈ Z ∧
      ∀ u ∈ Icc (-η) η, g (Int.fract t + u) = g (t + u) := fun t ht => by
    have hge : ∀ u, g (Int.fract t + u) = g (t + u) := fun u => by
      rw [← hgper (Int.fract t + u) ⌊t⌋, Int.fract]
      ring_nf
    have hf : Int.fract t ∈ Z := by
      change g (Int.fract t) ∈ (he.parallel 0).range
      rw [← add_zero (Int.fract t), hge, add_zero]
      exact ht
    exact ⟨hηr _ ⟨hf, by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩, hf,
      fun u _ => hge u⟩
  -- away from the crossings the curve avoids a thin band
  set K := Icc (0 : ℝ) 1 \ ⋃ t ∈ Z ∩ Icc (-1) 2, Ioo (t - η) (t + η) with hK
  have hKc : IsCompact (g.toFun '' K) :=
    (isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)).image g.contMDiff_toFun.continuous
  obtain ⟨w, hw, -, hwK⟩ := (he.isBandOn (w := 1) one_pos).exists_image_subset
    hKc.isClosed.isOpen_compl fun x ⟨u, hu, hux⟩ => by
      have hu' : u ∈ Z := show g u ∈ (he.parallel 0).range from ⟨x, hux.symm⟩
      exact hu.2 (mem_biUnion (x := u) ⟨hu', by linarith [hu.1.1], by linarith [hu.1.2]⟩
        ⟨by linarith, by linarith⟩)
  obtain ⟨d, hd, hdle⟩ : ∃ d, 0 < d ∧ ∀ t ∈ Z ∩ Icc (-1) 2, d ≤ |y (t - η)| ∧ d ≤ |y (t + η)| := by
    have hnz : ∀ t ∈ Z ∩ Icc (-1) 2, ∀ u, |u| = η → 0 < |y (t + u)| := fun t ht u hu =>
      abs_pos.2 fun h0 => by
        have hle : η ≤ r t := by linarith [hηr t ht]
        have hmem : t + u ∈ Icc (t - η) (t + η) := by
          obtain ⟨h₁, h₂⟩ := abs_le.1 hu.le; constructor <;> linarith
        have := (hmono t ht.1 η hle).injOn hmem
          (show t ∈ Icc (t - η) (t + η) from ⟨by linarith, by linarith⟩)
          (by simp [h0, (hZ.1 ht.1).2])
        rw [add_eq_left] at this
        simp [this] at hu
        linarith
    have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t ∈ Z ∩ Icc (-1) 2, d < |y (t - η)| ∧ d < |y (t + η)| :=
      (eventually_all_finite hfin).2 fun t ht =>
        ((gt_mem_nhds (by simpa [sub_eq_add_neg] using hnz t ht (-η) (by simp [hη.le]))).and
          (gt_mem_nhds (hnz t ht η (abs_of_pos hη))))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ :=
      @hb (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith) t ht
    exact ⟨h₁.le, h₂.le⟩
  refine ⟨min w d, lt_min hw hd, fun s hs => ?_⟩
  have hsd : |s| < d := hs.trans_le (min_le_right _ _)
  -- one crossing near each crossing of the core
  have hone : ∀ t ∈ Z, ∃ u ∈ Ioo (-η) η, g (t + u) ∈ range e ∧ y (t + u) = s ∧
      (s ≠ 0 → 0 < s * deriv y t * u) ∧ deriv y (t + u) ≠ 0 ∧
      ∀ v ∈ Icc (-η) η, g (t + v) ∈ range e → y (t + v) = s → v = u := fun t ht => by
    obtain ⟨hr', hf, hge⟩ := hZall t ht
    set f := Int.fract t with hfdef
    have hfI : f ∈ Icc (-1 : ℝ) 2 :=
      ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
    have hmn := hmono f hf η (by linarith)
    have hder : deriv y t = deriv y f := by
      have hev : (fun u => y (u + ⌊t⌋)) = y := funext fun u => by simp [hy, hgper]
      conv_rhs => rw [← hev, deriv_comp_add_const]
      rw [hfdef, Int.fract_add_floor]
    have hy0 : y f = 0 := (hZ.1 hf).2
    have hc0 : deriv y f ≠ 0 := hne f hf
    have hlo : deriv y f * y (f - η) < deriv y f * s ∧ deriv y f * s < deriv y f * y (f + η) := by
      obtain ⟨d₁, d₂⟩ := hdle f ⟨hf, hfI⟩
      have m₁ : deriv y f * y (f - η) < 0 := by
        have := hmn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (show f - η < f by linarith)
        simpa [hy0] using this
      have m₂ : 0 < deriv y f * y (f + η) := by
        have := hmn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (show f < f + η by linarith)
        simpa [hy0] using this
      have hb : |deriv y f * s| < |deriv y f * y (f - η)| ∧
          |deriv y f * s| < |deriv y f * y (f + η)| := by
        constructor <;>
        · rw [abs_mul, abs_mul]
          exact mul_lt_mul_of_pos_left (hsd.trans_le (by assumption)) (abs_pos.2 hc0)
      obtain ⟨b₁, b₂⟩ := hb
      rw [abs_of_neg m₁] at b₁
      rw [abs_of_pos m₂] at b₂
      constructor <;> linarith [abs_lt.1 b₁, abs_lt.1 b₂]
    have hcont : ContinuousOn (fun u => deriv y f * y u) (Icc (f - η) (f + η)) := fun u hu =>
      ((he.contDiffAt_height_comp g (hJ f hf u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1
        ).continuousAt.const_mul _).continuousWithinAt
    obtain ⟨v, hv, hvs⟩ := intermediate_value_Ioo (by linarith) hcont (mem_Ioo.2 hlo)
    have hys : y v = s := mul_left_cancel₀ hc0 hvs
    have hvJ := hJ f hf v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hgv : g (t + (v - f)) = g v := by
      rw [← hge (v - f) ⟨by linarith [hv.1], by linarith [hv.2]⟩, add_sub_cancel]
    refine ⟨v - f, ⟨by linarith [hv.1], by linarith [hv.2]⟩, hgv ▸ hvJ.1,
      by simp [hy, hgv]; exact hys, fun hs0 => ?_, ?_, fun u hu hu₁ hu₂ => ?_⟩
    · rw [hder]
      rcases lt_trichotomy v f with h | h | h
      · have := hmn ⟨hv.1.le, hv.2.le⟩ ⟨by linarith, by linarith⟩ h
        simp only [hys, hy0, mul_zero] at this
        nlinarith
      · exact absurd (by rw [← hys, h, hy0]) hs0
      · have := hmn ⟨by linarith, by linarith⟩ ⟨hv.1.le, hv.2.le⟩ h
        simp only [hys, hy0, mul_zero] at this
        nlinarith
    · have hev : (fun u => y (u + (t - f))) = y := funext fun u => by
        rw [hfdef, Int.self_sub_fract]; simp [hy, hgper]
      rw [show t + (v - f) = v + (t - f) by ring, ← deriv_comp_add_const (f := y) (a := t - f), hev]
      intro h0
      simp [h0] at hvJ
    · have hgu : g (f + u) = g (t + u) := hge u hu
      have hmem : f + u ∈ Icc (f - η) (f + η) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have := hmn.injOn hmem ⟨hv.1.le, hv.2.le⟩ (by
        simp only [hys]; rw [show y (f + u) = y (t + u) by simp [hy, hgu], hu₂])
      linarith
  choose! τ hτI hτe hτs hτsign hτd hτuniq using hone
  have hback : ∀ t, g t ∈ (he.parallel s).range → ∃ t₀ ∈ Z, t = t₀ + τ t₀ := fun t ht => by
    obtain ⟨h₁, h₂⟩ := he.mem_range_parallel_iff.1 ht
    have hft : g (Int.fract t) = g t := by rw [← hgper (Int.fract t) ⌊t⌋, Int.fract_add_floor]
    have hnK : Int.fract t ∉ K := fun hmem => by
      obtain ⟨q, hq⟩ := h₁
      refine hwK ⟨q, ?_, rfl⟩ ⟨_, hmem, hft.trans hq.symm⟩
      have hqs : q.2 = s := by rw [← he.bandHeight_apply q, hq]; exact h₂
      exact show |q.2| < w from hqs ▸ hs.trans_le (min_le_left _ _)
    obtain ⟨t₁, ht₁, hmem⟩ := mem_iUnion₂.1 (not_not.1 fun h =>
      hnK ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h⟩)
    refine ⟨t₁ + ⌊t⌋, show g (t₁ + ⌊t⌋) ∈ (he.parallel 0).range by rw [hgper]; exact ht₁.1, ?_⟩
    have hu := hτuniq (t₁ + ⌊t⌋)
      (show g (t₁ + ⌊t⌋) ∈ (he.parallel 0).range by rw [hgper]; exact ht₁.1)
      (Int.fract t - t₁) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [show t₁ + ⌊t⌋ + (Int.fract t - t₁) = t by rw [Int.fract]; ring] at hu
    rw [← hu h₁ h₂, Int.fract]
    ring
  refine ⟨(he.isTransverse_parallel_iff g s).2 fun t h₁ h₂ => ?_, τ, fun t₀ ht₀ =>
    ⟨he.mem_range_parallel_iff.2 ⟨hτe t₀ ht₀, hτs t₀ ht₀⟩,
      (abs_lt.2 (hτI t₀ ht₀)).trans_le (hηle.trans (min_le_left _ _)), hτsign t₀ ht₀,
      fun t₁ ht₁ h => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := hback t (he.mem_range_parallel_iff.2 ⟨h₁, h₂⟩)
    exact hτd t₀ ht₀
  · obtain ⟨hr₀, hf₀, -⟩ := hZall t₀ ht₀
    have h₁ := hτI t₀ ht₀
    have h₂ := hτI t₁ ht₁
    set f := Int.fract t₀ with hfdef
    have hmem : f + (t₁ - t₀) ∈ Icc (f - r f) (f + r f) := by
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have hz : y (f + (t₁ - t₀)) = 0 := by
      have : g (f + (t₁ - t₀)) = g t₁ := by
        rw [← hgper (f + (t₁ - t₀)) ⌊t₀⌋]; congr 1; rw [hfdef, Int.fract]; ring
      simp [hy, this]
      exact (hZ.1 ht₁).2
    have := (hmono f hf₀ (r f) le_rfl).injOn hmem
      (show f ∈ Icc (f - r f) (f + r f) from ⟨by linarith [hr f hf₀], by linarith [hr f hf₀]⟩)
        (by simp [hz, (hZ.1 hf₀).2])
    linarith
  · obtain ⟨t₀, ht₀, h⟩ := hback t ht
    exact ⟨t₀, ht₀, h⟩

end IsAnnularBand

end Canon
