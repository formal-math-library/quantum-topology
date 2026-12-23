/-
Arc systems that cut a surface with boundary to one simple piece.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Manifold3.Fibration.Proofs.BandSubfamily
import Canon.Manifold3.Fibration.Proofs.IntervalBand
import Canon.Manifold3.Fibration.Proofs.LowNetwork
import Canon.Manifold3.Fibration.Proofs.RegularIntervals
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# Arc systems of surfaces with boundary

A compact connected surface with boundary, orientable or not, has finitely many disjoint banded
arcs from boundary to boundary with path connected complement, in which every loop is
null-homotopic in the surface.

The segments of a network about a core of the surface, their corners moved into the collar, meet
the part above a regular depth in arcs with bands; off the arcs every loop there lies in a plane.
That part is the whole surface, the collar retracted; arcs between different pieces are dropped.

Route: no triangulation and no classification of surfaces is used.

## Main result

* `Manifold3.exists_arcSystem`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Manifold3

open Canon (ChartSegment)

variable {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanHalfSpace 2) P]

/-- The affine coordinates of a segment: along it and across it. -/
private noncomputable def segmentPlane {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (p : ChartSegment X) : ℝ × ℝ → X :=
  fun q => p.chart (p.start + (q.1 • p.dir + q.2 • (-p.dir.2, p.dir.1)))

/-- The coordinates of a segment are a parametrised plane through it. -/
private theorem segmentPlane_spec {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (p : ChartSegment X) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (segmentPlane p) ∧ IsOpenEmbedding (segmentPlane p) ∧
      ∀ t, segmentPlane p (t, 0) = p.point t := by
  set n : ℝ × ℝ := (-p.dir.2, p.dir.1) with hn
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight p.dir + (LinearMap.snd ℝ ℝ ℝ).smulRight n
  have hpos : 0 < p.dir.1 * p.dir.1 + p.dir.2 * p.dir.2 := by
    by_contra h
    have h1 := mul_self_nonneg p.dir.1
    have h2 := mul_self_nonneg p.dir.2
    exact p.dir_ne_zero (Prod.ext (mul_self_eq_zero.1 (by linarith))
      (mul_self_eq_zero.1 (by linarith)))
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    simp only [L, hn, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hq
    refine Prod.ext (mul_right_cancel₀ hpos.ne' ?_) (mul_right_cancel₀ hpos.ne' ?_)
    · simp only [Prod.fst_zero, zero_mul]
      linear_combination p.dir.1 * hq.1 + p.dir.2 * hq.2
    · simp only [Prod.snd_zero, zero_mul]
      linear_combination p.dir.1 * hq.2 - p.dir.2 * hq.1
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv
  have he : segmentPlane p = p.chart ∘ fun q => p.start + e q := funext fun q => rfl
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [he]
    exact p.isLocalDiffeomorph.contMDiff.comp (contDiff_const.add e.contDiff).contMDiff
  · rw [he]
    exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
      p.isLocalDiffeomorph.contMDiff.continuous p.injective_chart
        p.isLocalDiffeomorph.isOpenMap).comp
          ((e.toHomeomorph.trans (Homeomorph.addLeft p.start)).isOpenEmbedding)
  · show p.chart _ = p.chart _
    simp

section Bands

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] {c : EuclideanHalfSpace 1 × B → P}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → P}

/-- Some depth between `5/16` and `1/2` is crossed transversally by given segments. -/
private theorem exists_regularDepth [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
    (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hc : IsOpenEmbedding c)
    (hι : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ι) {G : Set (ChartSegment X)} (hGfin : G.Finite) :
    ∃ s ∈ Ioo (5 / 16 : ℝ) (1 / 2), ∀ p ∈ G, ∀ t,
      Manifold.collarDepth c (ι (p.point t)) = s →
        deriv (fun r => Manifold.collarDepth c (ι (p.point r))) t ≠ 0 := by
  set d := Manifold.collarDepth c
  have hdc : Continuous d := Manifold.continuous_collarDepth hc
  have hdsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d {x | d x < 1} :=
    Manifold.contMDiffOn_collarDepth hcl hc.injective
  let F : ChartSegment X → ℝ × ℝ → ℝ := fun p q => d (ι (segmentPlane p q))
  have hFc : ∀ p, Continuous (F p) := fun p =>
    hdc.comp (hι.contMDiff.continuous.comp (segmentPlane_spec p).1.continuous)
  have hFd : ∀ p, ContDiffOn ℝ ∞ (F p) {q | F p q < 1} := fun p =>
    contMDiffOn_iff_contDiffOn.1
      (hdsm.comp (hι.contMDiff.comp (segmentPlane_spec p).1).contMDiffOn fun q hq => hq)
  let g : ChartSegment X → ℝ → ℝ := fun p t => d (ι (p.point t))
  have hgF : ∀ p, g p = fun t => F p (t, 0) := fun p => funext fun t => by
    simp only [g, F, (segmentPlane_spec p).2.2]
  have hgc : ∀ p, Continuous (g p) := fun p => by
    rw [hgF p]
    exact (hFc p).comp (by fun_prop)
  have hgd : ∀ p, ContDiffOn ℝ ∞ (g p) {t | g p t < 1} := fun p => by
    have h : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
    rw [hgF p]
    exact (hFd p).comp h.contDiffOn fun t ht => ht
  obtain ⟨s, hsI, hs⟩ : ∃ s ∈ Ioo (5 / 16 : ℝ) (1 / 2),
      ∀ p ∈ G, ∀ t, g p t = s → deriv (g p) t ≠ 0 := by
    have hnull : MeasureTheory.volume (⋃ p ∈ G,
        g p '' {t | t ∈ {t | g p t < 1} ∧ fderiv ℝ (g p) t = 0}) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff hGfin.countable).2 fun p _ =>
        Sard.volume_image_setOf_fderiv_eq_zero (isOpen_lt (hgc p) continuous_const) (hgd p)
    have hnot : ¬ Ioo (5 / 16 : ℝ) (1 / 2) ⊆ ⋃ p ∈ G,
        g p '' {t | t ∈ {t | g p t < 1} ∧ fderiv ℝ (g p) t = 0} := fun h => by
      have h1 := MeasureTheory.measure_mono_null h hnull
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
      linarith
    obtain ⟨s, hsI, hs⟩ := not_subset.1 hnot
    refine ⟨s, hsI, fun p hp t ht h0 => hs (mem_biUnion hp ⟨t, ⟨?_, ?_⟩, ht⟩)⟩
    · show g p t < 1
      linarith [hsI.2]
    · rw [← toSpanSingleton_deriv, h0]
      simp
  exact ⟨s, hsI, hs⟩

/-- Bands along the parts of given segments above a depth they cross transversally. -/
private theorem exists_segmentBands [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
    (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hc : IsOpenEmbedding c)
    (hι : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ι) (hιe : IsOpenEmbedding ι)
    {G : Set (ChartSegment X)} (hGfin : G.Finite) {s : ℝ} (hs1 : s < 1)
    (hends : ∀ p ∈ G, Manifold.collarDepth c (ι (p.point 0)) < s ∧
      Manifold.collarDepth c (ι (p.point 1)) < s)
    (hmeet : ∀ p ∈ G, ∀ q ∈ G, p ≠ q → ∀ x ∈ p.carrier ∩ q.carrier,
      Manifold.collarDepth c (ι x) < s)
    (hs : ∀ p ∈ G, ∀ t, Manifold.collarDepth c (ι (p.point t)) = s →
      deriv (fun r => Manifold.collarDepth c (ι (p.point r))) t ≠ 0) :
    ∃ (k : ℕ) (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P),
      IsEmbedding β ∧ (∀ q, s ≤ Manifold.collarDepth c (β q)) ∧
      (∀ q, Manifold.collarDepth c (β q) = s ↔ |(q.1.2 : ℝ)| = 1) ∧
      (∃ O, IsOpen O ∧ β '' {q | |(q.2 : ℝ)| < 1} = {x | s ≤ Manifold.collarDepth c x} ∩ O) ∧
      ∀ p ∈ G, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ Manifold.collarDepth c (ι (p.point t)) →
        ι (p.point t) ∈ range fun a => β (a, ⟨0, by norm_num⟩) := by
  set d := Manifold.collarDepth c
  have hdc : Continuous d := Manifold.continuous_collarDepth hc
  have hdsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d {x | d x < 1} :=
    Manifold.contMDiffOn_collarDepth hcl hc.injective
  let F : ChartSegment X → ℝ × ℝ → ℝ := fun p q => d (ι (segmentPlane p q))
  have hFc : ∀ p, Continuous (F p) := fun p =>
    hdc.comp (hιe.continuous.comp (segmentPlane_spec p).1.continuous)
  have hFd : ∀ p, ContDiffOn ℝ ∞ (F p) {q | F p q < 1} := fun p =>
    contMDiffOn_iff_contDiffOn.1
      (hdsm.comp (hι.contMDiff.comp (segmentPlane_spec p).1).contMDiffOn fun q hq => hq)
  let g : ChartSegment X → ℝ → ℝ := fun p t => d (ι (p.point t))
  have hgF : ∀ p, g p = fun t => F p (t, 0) := fun p => funext fun t => by
    simp only [g, F, (segmentPlane_spec p).2.2]
  have hgc : ∀ p, Continuous (g p) := fun p => by
    rw [hgF p]
    exact (hFc p).comp (by fun_prop)
  -- the intervals of the segments above that depth, and their bands
  choose J hJ hJd hJc using fun p : G => Real.exists_regularIntervals (hgc p)
    (hends p p.2).1 (hends p p.2).2 fun t _ => hs p p.2 t
  have := hGfin.to_subtype
  let Idx := Σ p : G, {x : ℝ × ℝ // x ∈ J p}
  obtain ⟨k, ⟨num⟩⟩ := Finite.exists_equiv_fin Idx
  let seg : Fin k → ChartSegment X := fun i => ((num.symm i).1 : ChartSegment X)
  let uu : Fin k → ℝ := fun i => (num.symm i).2.1.1
  let vv : Fin k → ℝ := fun i => (num.symm i).2.1.2
  have hI : ∀ i, seg i ∈ G ∧ uu i < vv i ∧ Icc (uu i) (vv i) ⊆ Ioo 0 1 ∧
      g (seg i) (uu i) = s ∧ g (seg i) (vv i) = s ∧ (∀ t ∈ Ioo (uu i) (vv i), s < g (seg i) t) ∧
      0 < deriv (g (seg i)) (uu i) ∧ deriv (g (seg i)) (vv i) < 0 := fun i =>
    ⟨(num.symm i).1.2, hJ _ _ (num.symm i).2.2⟩
  have hband : ∀ i, ∃ (δ η : ℝ) (a b : ℝ → ℝ), 0 < δ ∧ 0 < η ∧ ContinuousOn a (Icc (-η) η) ∧
      ContinuousOn b (Icc (-η) η) ∧ a 0 = uu i ∧ b 0 = vv i ∧ ∀ y ∈ Icc (-η) η,
        a y < b y ∧ uu i - δ < a y ∧ b y < vv i + δ ∧ F (seg i) (a y, y) = s ∧
        F (seg i) (b y, y) = s ∧ (∀ t ∈ Ioo (a y) (b y), s < F (seg i) (t, y)) ∧
        ∀ t ∈ Ioo (uu i - δ) (vv i + δ), s ≤ F (seg i) (t, y) → t ∈ Icc (a y) (b y) := fun i => by
    obtain ⟨-, huv, -, hu, hv, hmid, hdu, hdv⟩ := hI i
    simp only [hgF] at hu hv hdu hdv hmid
    refine Real.exists_intervalBand (hFc _) (isOpen_lt (hFc _) continuous_const)
      ((hFd _).of_le (by decide)) ?_ ?_ huv hu hv hdu hdv hmid
    · show F (seg i) (uu i, 0) < 1
      rw [hu]
      linarith
    · show F (seg i) (vv i, 0) < 1
      rw [hv]
      linarith
  choose δ η a b hδ hη hac hbc ha0 hb0 hab using hband
  let cl : Fin k → ℝ → ℝ := fun i y => projIcc (-η i) (η i) (by linarith [hη i]) y
  have hcl' : ∀ i, ∀ y ∈ Icc (-η i) (η i), cl i y = y := fun i y hy => by
    simp [cl, projIcc_of_mem _ hy]
  have hclc : ∀ i, Continuous (cl i) := fun i => continuous_subtype_val.comp continuous_projIcc
  let pa : Fin k → ℝ → ℝ := fun i y => a i (cl i y)
  let pb : Fin k → ℝ → ℝ := fun i y => b i (cl i y)
  have hpac : ∀ i, Continuous (pa i) := fun i =>
    (hac i).comp_continuous (hclc i) fun y => Subtype.coe_prop _
  have hpbc : ∀ i, Continuous (pb i) := fun i =>
    (hbc i).comp_continuous (hclc i) fun y => Subtype.coe_prop _
  let γ : Fin k → ℝ × ℝ → P := fun i q =>
    ι (segmentPlane (seg i) (pa i q.2 + (q.1 + 1) / 2 * (pb i q.2 - pa i q.2), q.2))
  have hγc : ∀ i, Continuous (γ i) := fun i => hιe.continuous.comp
    ((segmentPlane_spec _).1.continuous.comp (by fun_prop))
  have hγ0 : ∀ i τ, γ i (τ, 0) = ι ((seg i).point (uu i + (τ + 1) / 2 * (vv i - uu i))) := by
    intro i τ
    have h0 : (0 : ℝ) ∈ Icc (-η i) (η i) := ⟨by linarith [hη i], by linarith [hη i]⟩
    simp only [γ, pa, pb, hcl' i 0 h0, ha0, hb0, (segmentPlane_spec _).2.2]
  have haff : ∀ {u v τ : ℝ}, u ≤ v → τ ∈ Icc (-1 : ℝ) 1 →
      u + (τ + 1) / 2 * (v - u) ∈ Icc u v := fun {u v τ} h hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  -- the width
  have hsep : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ i j, i ≠ j →
      ∀ τ ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, γ i (τ.1, q.1) ≠ γ j (τ.2, q.2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    refine ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun τ hτ => ?_).mono fun _ h _ => h
    have hne : γ i (τ.1, 0) ≠ γ j (τ.2, 0) := by
      rw [hγ0, hγ0]
      intro h
      have hx := hιe.injective h
      set ti := uu i + (τ.1 + 1) / 2 * (vv i - uu i)
      set tj := uu j + (τ.2 + 1) / 2 * (vv j - uu j)
      have hti : ti ∈ Icc (uu i) (vv i) := haff (hI i).2.1.le hτ.1
      have htj : tj ∈ Icc (uu j) (vv j) := haff (hI j).2.1.le hτ.2
      by_cases hseg : seg i = seg j
      · rw [← hseg] at hx
        have h1 : (num.symm i).1 = (num.symm j).1 := Subtype.ext hseg
        have htt : ti = tj := (seg i).injective_point hx
        refine disjoint_left.1 (hJd _ _ (num.symm i).2.2 (num.symm j).2.1 ?_ ?_) hti (htt ▸ htj)
        · rw [h1]
          exact (num.symm j).2.2
        · intro h2
          exact hij (num.symm.injective (Sigma.subtype_ext h1 h2))
      · have hlow := hmeet _ (hI i).1 _ (hI j).1 hseg ((seg i).point ti)
          ⟨mem_image_of_mem _ (Ioo_subset_Icc_self ((hI i).2.2.1 hti)),
            tj, Ioo_subset_Icc_self ((hI j).2.2.1 htj), hx.symm⟩
        have hge : s ≤ g (seg i) ti := by
          rcases hti.1.lt_or_eq with h1 | h1
          · rcases hti.2.lt_or_eq with h2 | h2
            · exact ((hI i).2.2.2.2.2.1 ti ⟨h1, h2⟩).le
            · rw [h2]; exact (hI i).2.2.2.2.1.ge
          · rw [← h1]; exact (hI i).2.2.2.1.ge
        change g (seg i) ti < s at hlow
        linarith
    have hc' : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (γ i (z.2.1, z.1.1), γ j (z.2.2, z.1.2)) :=
      ((hγc i).comp (by fun_prop)).prodMk ((hγc j).comp (by fun_prop))
    exact (hc'.tendsto (0, τ)).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem (x := (γ i (τ.1, 0), γ j (τ.2, 0))) hne)
  obtain ⟨ε₀, hε₀, hε₀sep⟩ := Metric.eventually_nhds_iff.1 hsep
  obtain ⟨ε₁, hε₁, hε₁η⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ i, ε₁ ≤ η i := by
    rcases isEmpty_or_nonempty (Fin k) with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
      exact ⟨η i₀, hη i₀, hi₀⟩
  set ε := min (ε₀ / 2) ε₁
  have hε : 0 < ε := lt_min (by linarith) hε₁
  have hw : ∀ (i : Fin k) (w : Icc (-1 : ℝ) 1), ε * w ∈ Icc (-η i) (η i) := fun i w => by
    have h1 : ε ≤ η i := (min_le_right _ _).trans (hε₁η i)
    constructor <;> nlinarith [w.2.1, w.2.2]
  let β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P := fun q =>
    γ q.1.1 (q.1.2, ε * q.2)
  have hγF : ∀ (i : Fin k), ∀ y ∈ Icc (-η i) (η i), ∀ τ : ℝ,
      d (γ i (τ, y)) = F (seg i) (a i y + (τ + 1) / 2 * (b i y - a i y), y) := fun i y hy τ => by
    simp only [γ, F, pa, pb, hcl' i y hy]
  have hβd : ∀ q, s ≤ d (β q) ∧ (d (β q) = s ↔ |(q.1.2 : ℝ)| = 1) := by
    rintro ⟨⟨i, τ⟩, w⟩
    obtain ⟨hlt, -, -, hFa, hFb, hin, -⟩ := hab i _ (hw i w)
    show s ≤ d (γ i (τ, ε * w)) ∧ (d (γ i (τ, ε * w)) = s ↔ |(τ : ℝ)| = 1)
    rw [hγF i _ (hw i w) τ]
    rcases τ.2.1.lt_or_eq with h1 | h1
    · rcases τ.2.2.lt_or_eq with h2 | h2
      · have := hin (a i (ε * w) + ((τ : ℝ) + 1) / 2 * (b i (ε * w) - a i (ε * w)))
          ⟨by nlinarith, by nlinarith⟩
        refine ⟨this.le, iff_of_false this.ne' ?_⟩
        exact ((abs_lt.2 ⟨h1, h2⟩).ne)
      · simp only [h2, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_mul, add_sub_cancel, hFb,
          le_refl, abs_one, and_self]
    · simp only [← h1, neg_add_cancel, zero_div, zero_mul, add_zero, hFa, le_refl, abs_neg,
        abs_one, and_self]
  have hβc : Continuous β := (continuous_prod_of_discrete_left (f := fun q : Fin k ×
      (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) => γ q.1 (q.2.1, ε * q.2.2))).2
      (fun i => (hγc i).comp (by fun_prop)) |>.comp
    (f := fun q : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 => (q.1.1, q.1.2, q.2)) (by fun_prop)
  have hβi : Injective β := by
    rintro ⟨⟨i, τ⟩, w⟩ ⟨⟨j, τ'⟩, w'⟩ h
    by_cases hij : i = j
    · subst hij
      have h' := (segmentPlane_spec (seg i)).2.1.injective (hιe.injective h)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      obtain rfl : w = w' := Subtype.ext (mul_left_cancel₀ hε.ne' h2)
      have hlt := (hab i _ (hw i w)).1
      simp only [pa, pb, hcl' i _ (hw i w)] at h1
      obtain rfl : τ = τ' := Subtype.ext (by
        have h3 : ((τ : ℝ) + 1) / 2 = ((τ' : ℝ) + 1) / 2 :=
          mul_right_cancel₀ (sub_pos.2 hlt).ne' (add_left_cancel h1)
        linarith)
      rfl
    · have hq : dist ((ε * w, ε * w') : ℝ × ℝ) 0 < ε₀ := by
        rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : ε ≤ ε₀ / 2 := min_le_left _ _
        constructor <;> rw [abs_lt] <;> constructor <;>
          nlinarith [w.2.1, w.2.2, w'.2.1, w'.2.2]
      exact absurd h (hε₀sep hq i j hij ((τ : ℝ), (τ' : ℝ)) ⟨τ.2, τ'.2⟩)
  let O : Set P := ⋃ i, ι '' (segmentPlane (seg i) ''
    (Ioo (uu i - δ i) (vv i + δ i) ×ˢ Ioo (-ε) ε))
  have hO : IsOpen O := isOpen_iUnion fun i => hιe.isOpenMap _
    ((segmentPlane_spec _).2.1.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  refine ⟨k, β, (hβc.isClosedEmbedding hβi).isEmbedding, fun q => (hβd q).1, fun q => (hβd q).2,
    ⟨O, hO, ?_⟩, fun p hp t' ht' hge => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨i, τ⟩, w⟩, hw1, rfl⟩
      refine ⟨(hβd _).1, mem_iUnion.2 ⟨i, mem_image_of_mem ι (mem_image_of_mem _ ⟨?_, ?_⟩)⟩⟩
      · obtain ⟨hlt, h1, h2, -⟩ := hab i _ (hw i w)
        simp only [pa, pb, hcl' i _ (hw i w)]
        have := haff hlt.le τ.2
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · obtain ⟨h1, h2⟩ := abs_lt.1 (show |(w : ℝ)| < 1 from hw1)
        constructor <;> show _ < _ <;> nlinarith
    · rintro x ⟨hx, hxO⟩
      obtain ⟨i, _, ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hxO
      have h1 : ε ≤ η i := (min_le_right _ _).trans (hε₁η i)
      have hyI : y ∈ Icc (-η i) (η i) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨hlt, -, -, -, -, -, honly⟩ := hab i y hyI
      have htI := honly t ht hx
      have hy1 : |y / ε| < 1 := by
        rw [abs_lt, lt_div_iff₀ hε, div_lt_iff₀ hε]
        constructor <;> linarith [hy.1, hy.2]
      have hτI : 2 * (t - a i y) / (b i y - a i y) - 1 ∈ Icc (-1 : ℝ) 1 := by
        have h2 : 0 ≤ 2 * (t - a i y) / (b i y - a i y) :=
          div_nonneg (by linarith [htI.1]) (by linarith)
        have h3 : 2 * (t - a i y) / (b i y - a i y) ≤ 2 :=
          (div_le_iff₀ (sub_pos.2 hlt)).2 (by nlinarith [htI.2])
        constructor <;> linarith
      refine ⟨((i, ⟨_, hτI⟩), ⟨y / ε, Ioo_subset_Icc_self (abs_lt.1 hy1)⟩), hy1, ?_⟩
      have hy2 : ε * (y / ε) = y := mul_div_cancel₀ y hε.ne'
      show γ i (2 * (t - a i y) / (b i y - a i y) - 1, ε * (y / ε)) = _
      rw [hy2]
      simp only [γ, pa, pb, hcl' i y hyI]
      have h4 : b i y - a i y ≠ 0 := (sub_pos.2 hlt).ne'
      refine congrArg ι (congrArg _ (Prod.ext ?_ rfl))
      field_simp
      ring
  · obtain ⟨iv, hiv, htiv⟩ := hJc ⟨p, hp⟩ t' ht' hge
    set i := num ⟨⟨p, hp⟩, ⟨iv, hiv⟩⟩
    have hi : num.symm i = ⟨⟨p, hp⟩, ⟨iv, hiv⟩⟩ := num.symm_apply_apply _
    have hsi : seg i = p ∧ uu i = iv.1 ∧ vv i = iv.2 :=
      ⟨congrArg (fun z : Idx => (z.1 : ChartSegment X)) hi,
        congrArg (fun z : Idx => z.2.1.1) hi, congrArg (fun z : Idx => z.2.1.2) hi⟩
    have hlt := (hI i).2.1
    rw [hsi.2.1, hsi.2.2] at hlt
    have hτ : 2 * (t' - iv.1) / (iv.2 - iv.1) - 1 ∈ Icc (-1 : ℝ) 1 := by
      have h2 : 0 ≤ 2 * (t' - iv.1) / (iv.2 - iv.1) :=
        div_nonneg (by linarith [htiv.1]) (by linarith)
      have h3 : 2 * (t' - iv.1) / (iv.2 - iv.1) ≤ 2 :=
        (div_le_iff₀ (sub_pos.2 hlt)).2 (by nlinarith [htiv.2])
      constructor <;> linarith
    refine ⟨(i, ⟨_, hτ⟩), ?_⟩
    show γ i (_, ε * 0) = _
    rw [mul_zero, hγ0, hsi.1, hsi.2.1, hsi.2.2]
    have h4 : iv.2 - iv.1 ≠ 0 := (sub_pos.2 hlt).ne'
    congr 2
    field_simp
    ring

end Bands

variable [CompactSpace P] [ConnectedSpace P] [IsManifold (𝓡∂ 2) ∞ P]

/-- **Bands in the core.**  Above some depth in a collar of a compact connected surface with
boundary lie finitely many bands across, reaching that depth with their sides only, such that the
loops of the core off their centre arcs are null-homotopic in the surface. -/
theorem exists_coreBands {B : Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] {c : EuclideanHalfSpace 1 × B → P}
    (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hc : IsOpenEmbedding c)
    (hbot : range (fun b => c (Manifold.halfLineMk 0, b)) = (𝓡∂ 2).boundary P) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (k : ℕ) (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P),
      IsEmbedding β ∧ (∀ q, s ≤ Manifold.collarDepth c (β q)) ∧
      (∀ q, Manifold.collarDepth c (β q) = s ↔ |(q.1.2 : ℝ)| = 1) ∧
      (∃ O, IsOpen O ∧ β '' {q | |(q.2 : ℝ)| < 1} = {x | s ≤ Manifold.collarDepth c x} ∩ O) ∧
      ∀ (x : P) (l : Path x x), (∀ t, s ≤ Manifold.collarDepth c (l t) ∧
        l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) → l.Homotopic (Path.refl x) := by
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 2) P
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨G, hGfin, hend, hmeet, hcell⟩ := exists_lowNetwork hc hbot hιe hιr
  set d := Manifold.collarDepth c
  obtain ⟨s, hsI, hs⟩ := exists_regularDepth hcl hc hι hGfin
  obtain ⟨k, β, hβ, hβA, hβs, hO, hcov⟩ := exists_segmentBands hcl hc hι hιe hGfin
    (by linarith [hsI.2] : s < 1) (fun p hp => ⟨(hend p hp).1.trans hsI.1,
      (hend p hp).2.trans hsI.1⟩) (fun p hp q hq hne x hx => (hmeet p hp q hq hne x hx).trans hsI.1)
    hs
  refine ⟨s, ⟨by linarith [hsI.1], by linarith [hsI.2]⟩, k, β, hβ, hβA, hβs, hO, fun x l hl => ?_⟩
  -- loops off the centre arcs lie in planes
  have hin : ∀ t, l t ∈ range ι := fun t =>
    mem_range_of_depth_pos hc hbot hιr (lt_of_lt_of_le (by linarith [hsI.1]) (hl t).1)
  have hoff : ∀ t z, ι z = l t → z ∉ ChartSegment.carriers G := fun t z hz hzG => by
    obtain ⟨p, hp, t', ht', rfl⟩ := ChartSegment.mem_carriers.1 hzG
    exact (hl t).2 (hz ▸ hcov p hp t' ht' (hz ▸ (hl t).1))
  let l₁ : unitInterval → X := fun t => hιe.isEmbedding.toHomeomorph.symm ⟨l t, hin t⟩
  have hl₁ : ∀ t, ι (l₁ t) = l t := fun t =>
    congrArg Subtype.val (hιe.isEmbedding.toHomeomorph.apply_symm_apply ⟨l t, hin t⟩)
  have hl₁c : Continuous l₁ := by fun_prop
  obtain ⟨ψ, hψ, hxψ, hψG, hψcl⟩ := hcell (l₁ 0)
    (show 5 / 16 ≤ d (ι (l₁ 0)) by rw [hl₁]; linarith [(hl 0).1, hsI.1])
    (hoff 0 _ (hl₁ 0))
  have hsub : range l₁ ⊆ range ψ := by
    refine (isPreconnected_range hl₁c).subset_left_of_subset_union hψ.isOpen_range
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      ?_ ⟨l₁ 0, mem_range_self 0, hxψ⟩
    rintro _ ⟨t, rfl⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    exact hoff t _ (hl₁ t) (hψcl ⟨h.2, h.1⟩)
  let e := hψ.isEmbedding.toHomeomorph
  have h01 : l₁ 0 = l₁ 1 := hιe.injective (by rw [hl₁, hl₁, l.source, l.target])
  let l₂ : Path (e.symm ⟨l₁ 0, hxψ⟩) (e.symm ⟨l₁ 0, hxψ⟩) :=
    { toFun := fun t => e.symm ⟨l₁ t, hsub (mem_range_self t)⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := congrArg e.symm (Subtype.ext h01.symm) }
  have hval : ∀ t, ι (ψ (l₂ t)) = l t := fun t => by
    rw [← hl₁ t]
    exact congrArg ι (congrArg Subtype.val (e.apply_symm_apply ⟨l₁ t, hsub (mem_range_self t)⟩))
  let f : C(ℝ × ℝ, P) := ⟨ι ∘ ψ, hιe.continuous.comp hψ.continuous⟩
  have hx : x = f (e.symm ⟨l₁ 0, hxψ⟩) := l.source.symm.trans (hval 0).symm
  have h := ((SimplyConnectedSpace.paths_homotopic l₂ (Path.refl _)).map f).pathCast hx hx
  have h1 : (l₂.map f.continuous).cast hx hx = l := by ext t; exact hval t
  have h2 : ((Path.refl (e.symm ⟨l₁ 0, hxψ⟩)).map f.continuous).cast hx hx = Path.refl x := by
    ext t; exact hx.symm
  rwa [h1, h2] at h

/-- **An arc system.**  A compact connected smooth surface with boundary, orientable or not, has
finitely many disjoint bands across, from boundary to boundary, whose centre arcs have path
connected complement in which every loop is null-homotopic in the surface. -/
theorem exists_arcSystem (hbd : ((𝓡∂ 2).boundary P).Nonempty) :
    ∃ (k : ℕ) (β : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P),
      IsEmbedding β ∧ IsOpen (β '' {q | |(q.2 : ℝ)| < 1}) ∧
      (∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) ∧
      IsPathConnected (range fun a => β (a, ⟨0, by norm_num⟩))ᶜ ∧
      ∀ (x : P) (l : Path x x), (∀ t, l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) →
        l.Homotopic (Path.refl x) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary P) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 P
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary P) :=
    Manifold.BoundaryChart.isManifold_boundary 2 P
  have : CompactSpace ((𝓡∂ 2).boundary P) := Manifold.compactSpace_boundary
  have : Nonempty ((𝓡∂ 2).boundary P) := hbd.to_subtype
  have : LocallyPathConnectedSpace P :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) P
  obtain ⟨c, hcl, hcinj, hc0, -, -⟩ := Manifold.exists_collar_boundary (F := P)
  have hc : IsOpenEmbedding c :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hcl.contMDiff.continuous hcinj hcl.isOpenMap
  have hbot : range (fun b => c (Manifold.halfLineMk 0, b)) = (𝓡∂ 2).boundary P := by
    simp only [hc0, Subtype.range_coe]
  obtain ⟨s, hs, k, β, hβ, hβA, hβs, ⟨O, hO, hOβ⟩, hloop⟩ := exists_coreBands hcl hc hbot
  obtain ⟨e, Q, heQ, heb⟩ := Manifold.exists_homeomorph_collarCore hc hs.1 hs.2
  let β₁ : (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → P := fun q => e ⟨β q, hβA q⟩
  have hβ₁ : IsEmbedding β₁ := e.isEmbedding.comp (hβ.codRestrict _ hβA)
  have hβ₁o : IsOpen (β₁ '' {q | |(q.2 : ℝ)| < 1}) := by
    convert e.isOpenMap _ (hO.preimage continuous_subtype_val) using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ((hOβ.subset (mem_image_of_mem β hq)).2), rfl⟩
    · rintro ⟨⟨x, hx⟩, hxO, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hOβ.symm.subset ⟨hx, hxO⟩
      exact ⟨q, hq, rfl⟩
  have hloop₁ : ∀ (x : P) (l : Path x x),
      (∀ t, l t ∉ range fun a => β₁ (a, ⟨0, by norm_num⟩)) → l.Homotopic (Path.refl x) := by
    intro x l hl
    let l' : Path (e.symm x : P) (e.symm x : P) :=
      l.map (continuous_subtype_val.comp e.symm.continuous)
    have h := (hloop _ l' fun t => ⟨(e.symm (l t)).2, fun ⟨a, ha⟩ => hl t ⟨a, by
      show e _ = l t
      rw [show (⟨β (a, _), hβA _⟩ : {x | s ≤ Manifold.collarDepth c x}) = e.symm (l t) from
        Subtype.ext ha, e.apply_symm_apply]⟩⟩).map Q
    have hx : x = Q (e.symm x : P) := (e.apply_symm_apply x).symm.trans (heQ _)
    have h' := h.pathCast hx hx
    have h1 : (l'.map Q.continuous).cast hx hx = l := by
      ext t
      exact (heQ _).symm.trans (e.apply_symm_apply (l t))
    have h2 : ((Path.refl (e.symm x : P)).map Q.continuous).cast hx hx = Path.refl x := by
      ext t
      exact hx.symm
    rwa [h1, h2] at h'
  obtain ⟨m, f, hf, hpc, hnull⟩ := exists_bandSubfamily_isPathConnected_compl hβ₁ hβ₁o hloop₁
  let r : (Fin m × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 → (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 :=
    fun q => ((f q.1.1, q.1.2), q.2)
  have hr : IsEmbedding r :=
    (((continuous_of_discreteTopology.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd).isClosedEmbedding
      (fun p q h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h1
        exact Prod.ext (Prod.ext (hf h3) h4) h2) |>.isEmbedding
  refine ⟨m, β₁ ∘ r, hβ₁.comp hr, ?_, fun q => ?_, hpc, hnull⟩
  · obtain ⟨W, hW, hWe⟩ := hβ₁.isInducing.isOpen_iff.1
      ((isOpen_discrete (range f)).preimage (continuous_fst.comp continuous_fst))
    convert hβ₁o.inter hW using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨r q, hq, rfl⟩, hWe.symm.subset ⟨q.1.1, rfl⟩⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqW⟩
      obtain ⟨j, hj⟩ := hWe.subset hqW
      exact ⟨((j, q.1.2), q.2), hq, congrArg β₁ (Prod.ext (Prod.ext hj rfl) rfl)⟩
  · rw [← hbot]
    exact (heb ⟨β (r q), hβA _⟩).symm.trans (hβs (r q))

end Manifold3
