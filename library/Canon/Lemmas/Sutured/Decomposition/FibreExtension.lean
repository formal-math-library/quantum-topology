/-
The fibres of the product neighbourhood of a decomposing surface continued inside the edges.
-/
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.EdgeCrossing

/-!
# Fibres continued past width one

The fibres of a decomposing surface over its boundary are known to keep the parts of the boundary
up to width one only.  Beyond, the few fibres in the edges of the annuli may leave them.  The edge
is a graph over the fibre coordinate there, so a motion of the surface, at rest up to width one,
carries those fibres along it.  This gives a neighbourhood with the same fibres up to width one
whose fibres keep the parts a little longer.

## Main results

* `Sutured.DecomposingSurface.isDecomposingTube_comp_diffeomorph`: reparametrised neighbourhoods.
* `Sutured.DecomposingSurface.exists_longer_tube`: the continued neighbourhood.
* `Sutured.SuturedManifold.exists_heightCoordinate`: a height telling the parts of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg halfLineMk_coord
  halfLineCoord_mk_of_nonneg contMDiff_halfLineCoord continuous_halfLineMk)

noncomputable section

namespace Sutured.DecomposingSurface

open GoodSurface (curveCharts isManifold_curveCharts tube_mem_boundary)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

attribute [local instance] boundaryCharts isManifold_boundaryCharts curveCharts
  isManifold_curveCharts

/-- A neighbourhood reparametrised by a diffeomorphism which fixes the middle, scales short fibres
and whose fibres keep the parts up to width one is one of a decomposing surface. -/
theorem isDecomposingTube_comp_diffeomorph (hT : γ.tori = ∅)
    (D : (S.Surface × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ S.Surface × ℝ)
    (hD : ∀ p : S.Surface × ℝ, (D p).1 ∈ (𝓡∂ 2).boundary S.Surface ↔
      p.1 ∈ (𝓡∂ 2).boundary S.Surface)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hshort : ∀ x t, |t| < d → D (x, t) = (x, a * t))
    (hfib : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ t ∈ Icc (-1 : ℝ) 1,
      (S.tube (D (x, t)) ∈ γ.rPlus ↔ S.tube (x, 0) ∈ γ.rPlus) ∧
        (S.tube (D (x, t)) ∈ γ.rMinus ↔ S.tube (x, 0) ∈ γ.rMinus) ∧
        (S.tube (D (x, t)) ∈ γ.annuli ↔ S.tube (x, 0) ∈ γ.annuli)) :
    IsDecomposingTube γ (S.tube ∘ D) := by
  obtain ⟨hs, he, hbij, hb, -, -, hann⟩ := S.isDecomposingTube
  have h0 : ∀ x, D (x, 0) = (x, 0) := fun x => by
    rw [hshort x 0 (by simpa using hd), mul_zero]
  have hmid : (S.tube ∘ D) '' {p | p.2 = 0} = S.tube '' {p | p.2 = 0} := by
    ext q
    constructor <;> rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
    · exact ⟨(x, 0), rfl, by rw [comp_apply, h0]⟩
    · exact ⟨(x, 0), rfl, by rw [comp_apply, h0]⟩
  refine ⟨hs.comp D.contMDiff, he.comp D.toHomeomorph.isOpenEmbedding, fun p => ?_,
    fun p => (hb _).trans (hD p), fun y hy => absurd hy.2 (by simp [hT]), fun x hx t ht => ?_,
    fun i y hy => ?_⟩
  · rw [mfderiv_comp p ((hs _).mdifferentiableAt (by simp)) (D.mdifferentiable (by simp) p)]
    exact (hbij _).comp
      ((D.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective
  · simp only [comp_apply, h0]
    exact hfib x hx t ht
  rw [hmid] at hy ⊢
  rcases hann i y hy with h | ⟨hC, hsep, hside⟩
  · exact Or.inl h
  · refine Or.inr ⟨hC, hsep, fun x z hx => ?_⟩
    rw [comp_apply, h0] at hx
    obtain ⟨ε, hε, hεm⟩ := hside x z hx
    refine ⟨min d (ε / a), lt_min hd (div_pos hε ha), fun t ht => ?_⟩
    rw [comp_apply, hshort x t (by
      rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))]
    exact hεm _ ⟨mul_pos ha ht.1, by
      rw [mul_comm]; exact (lt_div_iff₀ ha).1 (ht.2.trans_le (min_le_right _ _))⟩

variable (γ) in
/-- A smooth height on the boundary that tells the parts and meets `±1` in the edges only. -/
theorem _root_.Sutured.SuturedManifold.exists_heightCoordinate (hT : γ.tori = ∅) :
    ∃ T : (𝓡∂ 3).boundary M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T ∧
      (∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2) ∧
      (∀ y : (𝓡∂ 3).boundary M, ((y : M) ∈ γ.rPlus ↔ 1 ≤ T y) ∧
        ((y : M) ∈ γ.rMinus ↔ T y ≤ -1) ∧ ((y : M) ∈ γ.annuli ↔ |T y| ≤ 1)) ∧
      ∀ y, |T y| = 1 → ∃ i z, γ.collarToBoundary i (z, T y) = y := by
  obtain ⟨T, -, hT₁, -, hcol, hp, hm, hp', hm', hedge, -, -⟩ := γ.exists_boundaryCoordinate hT
  have hA : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.annuli →
      ∃ i q, q.2 ∈ Icc (-1 : ℝ) 1 ∧ y = γ.collarToBoundary i q ∧ T y = q.2 := fun y hy => by
    obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 hy
    obtain rfl : y = γ.collarToBoundary i q := Subtype.ext hqy.symm
    refine ⟨i, q, hq, rfl, ?_⟩
    rw [hcol, Profile.saturate_of_abs_le]
    exact (abs_le.2 ⟨hq.1, hq.2⟩).trans (by norm_num)
  refine ⟨T, hT₁, hcol, fun y => ?_, fun y hy => ?_⟩
  · rcases γ.mem_rPlus_or_rMinus_or_annuli hT y.2 with (h | h) | h
    · by_cases ha : (y : M) ∈ γ.annuli
      · obtain ⟨i, q, hq, rfl, hTy⟩ := hA y ha
        have hq1 : 1 ≤ q.2 := (γ.mem_rPlus_iff i q).1 h
        exact ⟨iff_of_true h (hTy ▸ hq1), iff_of_false (disjoint_left.1 γ.disjoint_rPlus_rMinus h)
          (by linarith), iff_of_true ha (by rw [hTy]; exact abs_le.2 hq)⟩
      · have h1 := hp y ⟨h, ha⟩
        exact ⟨iff_of_true h h1.le, iff_of_false (disjoint_left.1 γ.disjoint_rPlus_rMinus h)
          (by linarith), iff_of_false ha (by rw [abs_le]; exact fun h' => by linarith [h'.2])⟩
    · by_cases ha : (y : M) ∈ γ.annuli
      · obtain ⟨i, q, hq, rfl, hTy⟩ := hA y ha
        have hq1 : q.2 ≤ -1 := (γ.mem_rMinus_iff i q).1 h
        exact ⟨iff_of_false (disjoint_right.1 γ.disjoint_rPlus_rMinus h) (by linarith),
          iff_of_true h (hTy ▸ hq1), iff_of_true ha (by rw [hTy]; exact abs_le.2 hq)⟩
      · have h1 := hm y ⟨h, ha⟩
        exact ⟨iff_of_false (disjoint_right.1 γ.disjoint_rPlus_rMinus h) (by linarith),
          iff_of_true h h1.le, iff_of_false ha (by rw [abs_le]; exact fun h' => by linarith [h'.1])⟩
    · obtain ⟨i, q, hq, rfl, hTy⟩ := hA y h
      rw [hTy]
      exact ⟨(γ.mem_rPlus_iff i q), (γ.mem_rMinus_iff i q), iff_of_true h (abs_le.2 hq)⟩
  · obtain ⟨i, z, h | h⟩ := hedge y hy <;> refine ⟨i, z, ?_⟩
    · obtain rfl : y = γ.collarToBoundary i (z, -1) := Subtype.ext h
      rw [hcol, Profile.saturate_of_abs_le (by norm_num)]
    · obtain rfl : y = γ.collarToBoundary i (z, 1) := Subtype.ext h
      rw [hcol, Profile.saturate_of_abs_le (by norm_num)]

/-- A root which persists on `[-1, 1]` is continued past both ends by a small smooth function. -/
private theorem exists_continued_root {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ t, |t| ≤ 1 → Φ (t, 0) = 0)
    (hd : ∀ σ : ℝ, |σ| = 1 → deriv (fun u => Φ (σ, u)) 0 ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∃ (e : ℝ → ℝ) (η r : ℝ), 0 < η ∧ 0 < r ∧ ContDiff ℝ ∞ e ∧ (∀ t, |t| ≤ 1 → e t = 0) ∧
      (∀ t, |e t| ≤ B) ∧ ∀ t, abs (|t| - 1) < η → Φ (t, e t) = 0 ∧
        ∀ u, |u| < r → Φ (t, u) = 0 → u = e t := by
  obtain ⟨f, ε₁, δ₁, hε₁, hδ₁, -, hf, hf1, hfs⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := 1) (y₀ := 0) (hzero 1 (by simp)) (hd 1 (by simp)) one_pos
  obtain ⟨g, ε₂, δ₂, hε₂, hδ₂, -, hg, hg1, hgs⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := -1) (y₀ := 0) (hzero (-1) (by simp)) (hd (-1) (by simp)) one_pos
  obtain ⟨a₁, ha₁, hfB⟩ :=
    Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := (1 : ℝ))) B hB
  obtain ⟨a₂, ha₂, hgB⟩ :=
    Metric.continuousAt_iff.1 (hg.continuous.continuousAt (x := (-1 : ℝ))) B hB
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5⟩ : ∃ η > (0 : ℝ), 2 * η ≤ ε₁ ∧ 2 * η ≤ ε₂ ∧ 2 * η ≤ a₁ ∧
      2 * η ≤ a₂ ∧ 2 * η ≤ 1 / 2 := by
    refine ⟨min (min ε₁ ε₂) (min (min a₁ a₂) (1 / 2)) / 2, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] <;> simp
  let K : ContDiffBump (1 : ℝ) := ⟨η, 2 * η, hη, by linarith⟩
  let K' : ContDiffBump (-1 : ℝ) := ⟨η, 2 * η, hη, by linarith⟩
  have hz : ∀ {c : ℝ}, ∀ t, 2 * η ≤ |t - c| → (∀ (L : ContDiffBump c), L.rOut = 2 * η → L t = 0) :=
    fun t ht L hL => L.zero_of_le_dist (by rw [hL, Real.dist_eq]; exact ht)
  have hB' : ∀ {c : ℝ} (L : ContDiffBump c), L.rOut = 2 * η → ∀ {h : ℝ → ℝ},
      (∀ t, |t - c| < 2 * η → |h t| < B) → ∀ t, |L t * h t| ≤ B := fun {c} L hL {h} hh t => by
    by_cases ht : |t - c| < 2 * η
    · rw [abs_mul, abs_of_nonneg L.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) L.le_one).trans (hh t ht).le
    · rw [hz t (not_lt.1 ht) L hL, zero_mul, abs_zero]
      exact hB.le
  refine ⟨fun t => K t * f t + K' t * g t, η, min δ₁ δ₂, hη, lt_min hδ₁ hδ₂,
    (K.contDiff.mul hf).add (K'.contDiff.mul hg), fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩
  · have h1 : K t * f t = 0 := by
      by_cases h : |t - 1| < 2 * η
      · rw [← (hfs t (by rw [Real.dist_eq]; linarith)).2.2 0 (by simpa using hδ₁) (hzero t ht),
          mul_zero]
      · rw [hz t (not_lt.1 h) K rfl, zero_mul]
    have h2 : K' t * g t = 0 := by
      by_cases h : |t - -1| < 2 * η
      · rw [← (hgs t (by rw [Real.dist_eq]; linarith)).2.2 0 (by simpa using hδ₂) (hzero t ht),
          mul_zero]
      · rw [hz t (not_lt.1 h) K' rfl, zero_mul]
    simp [h1, h2]
  · by_cases h : |t - 1| < 2 * η
    · have : 2 * η ≤ |t - -1| := by
        obtain ⟨h1, -⟩ := abs_lt.1 h
        rw [abs_of_pos (by linarith)]
        linarith
      show |K t * f t + K' t * g t| ≤ B
      rw [hz t this K' rfl, zero_mul, add_zero]
      exact hB' K rfl (fun t ht => by
        simpa [Real.dist_eq, hf1] using hfB (by rw [Real.dist_eq]; linarith : dist t 1 < a₁)) t
    · show |K t * f t + K' t * g t| ≤ B
      rw [hz t (not_lt.1 h) K rfl, zero_mul, zero_add]
      exact hB' K' rfl (fun t ht => by
        simpa [Real.dist_eq, hg1] using hgB (by rw [Real.dist_eq]; linarith : dist t (-1) < a₂)) t
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp] at h1 h2
      have hd1 : |t - 1| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      have he : K t * f t + K' t * g t = f t := by
        rw [K.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hd1.le),
          hz t (by rw [abs_of_pos (by linarith)]; linarith) K' rfl]
        ring
      obtain ⟨-, hroot, huniq⟩ := hfs t (by rw [Real.dist_eq]; linarith)
      refine ⟨by simp only [he, hroot], fun u hu h => ?_⟩
      simp only [he]
      exact huniq u (by simpa using hu.trans_le (min_le_left _ _)) h
    · rw [abs_of_nonpos hn] at h1 h2
      have hd1 : |t - -1| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      have he : K t * f t + K' t * g t = g t := by
        rw [K'.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hd1.le),
          hz t (by rw [abs_of_neg (by linarith)]; linarith) K rfl]
        ring
      obtain ⟨-, hroot, huniq⟩ := hgs t (by rw [Real.dist_eq]; linarith)
      refine ⟨by simp only [he, hroot], fun u hu h => ?_⟩
      simp only [he]
      exact huniq u (by simpa using hu.trans_le (min_le_right _ _)) h

section Height

variable {T : (𝓡∂ 3).boundary M → ℝ}

/-- The height along a fibre over the boundary of the surface. -/
private def fibreHeight (T : (𝓡∂ 3).boundary M → ℝ) (x : (𝓡∂ 2).boundary S.Surface) (t : ℝ) : ℝ :=
  T ⟨S.tube (x.1, t), tube_mem_boundary S x t⟩

variable (hTs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T)
  (hparts : ∀ y : (𝓡∂ 3).boundary M, ((y : M) ∈ γ.rPlus ↔ 1 ≤ T y) ∧
    ((y : M) ∈ γ.rMinus ↔ T y ≤ -1) ∧ ((y : M) ∈ γ.annuli ↔ |T y| ≤ 1))

include hparts in
/-- Up to width one a height `±1` stays along a fibre. -/
private theorem fibreHeight_of_abs_eq_one (x : (𝓡∂ 2).boundary S.Surface) {t s : ℝ}
    (ht : |t| ≤ 1) (hs : |s| ≤ 1) (h : |fibreHeight S T x t| = 1) :
    fibreHeight S T x s = fibreHeight S T x t := by
  obtain ⟨p1, m1, a1⟩ := S.isDecomposingTube.2.2.2.2.2.1 x.1 x.2 t (abs_le.1 ht)
  obtain ⟨p2, m2, a2⟩ := S.isDecomposingTube.2.2.2.2.2.1 x.1 x.2 s (abs_le.1 hs)
  have hy := hparts ⟨S.tube (x.1, t), tube_mem_boundary S x t⟩
  have hz := hparts ⟨S.tube (x.1, s), tube_mem_boundary S x s⟩
  have hp := hy.1.symm.trans ((p1.trans p2.symm).trans hz.1)
  have hm := hy.2.1.symm.trans ((m1.trans m2.symm).trans hz.2.1)
  have ha := hy.2.2.symm.trans ((a1.trans a2.symm).trans hz.2.2)
  change 1 ≤ fibreHeight S T x t ↔ 1 ≤ fibreHeight S T x s at hp
  change fibreHeight S T x t ≤ -1 ↔ fibreHeight S T x s ≤ -1 at hm
  change |fibreHeight S T x t| ≤ 1 ↔ |fibreHeight S T x s| ≤ 1 at ha
  obtain ⟨a3, a4⟩ := abs_le.1 (ha.1 h.le)
  rcases (abs_eq zero_le_one).1 h with e | e
  · linarith [hp.1 e.ge]
  · linarith [hm.1 e.le]

/-- The neighbourhood over the boundary as a map into the boundary is smooth. -/
private theorem contMDiff_tubeBoundary :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ fun q : (𝓡∂ 2).boundary S.Surface × ℝ =>
      (⟨S.tube (q.1.1, q.2), tube_mem_boundary S q.1 q.2⟩ : (𝓡∂ 3).boundary M) := fun q =>
  (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
    ((S.isDecomposingTube.1.comp
      ((GoodSurface.curveCharts_subtypeVal S.Surface).1.prodMap contMDiff_id)) q)

include hTs in
/-- The height along the fibres is smooth. -/
private theorem contMDiff_fibreHeight :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : (𝓡∂ 2).boundary S.Surface × ℝ => fibreHeight S T q.1 q.2 :=
  hTs.comp S.contMDiff_tubeBoundary

include hTs hparts in
/-- **A crossing of an edge.**  A motion of the surface supported near a point over an edge, at
rest up to width one, keeps the point in the edge a little beyond, and nearby no other fibre point
is in an edge. -/
private theorem exists_crossing_motion
    (hedge : ∀ y, |T y| = 1 → ∃ i z, γ.collarToBoundary i (z, T y) = y)
    (hcol : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    {x₀ : (𝓡∂ 2).boundary S.Surface} (hx₀ : |fibreHeight S T x₀ 0| = 1)
    {U : Set ((𝓡∂ 2).boundary S.Surface)} (hU : U ∈ 𝓝 x₀) :
    ∃ Φ : ℝ → S.Surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.Surface,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun a : ℝ × S.Surface => Φ a.1 a.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun a : ℝ × S.Surface => (Φ a.1).symm a.2) ∧
      (∀ t, |t| ≤ 1 → ∀ y, Φ t y = y) ∧ (∀ t, ∀ y ∉ U, Φ t (y : S.Surface) = y) ∧
      ∃ p : ℝ → (𝓡∂ 2).boundary S.Surface, (∀ t, p t ∈ U) ∧ (∀ t, Φ t x₀.1 = p t) ∧
        ∀ σ : ℝ, |σ| = 1 →
          (∀ᶠ t in 𝓝 σ, fibreHeight S T (p t) t = fibreHeight S T x₀ 0) ∧
          ∀ᶠ z in 𝓝 (σ, x₀), |fibreHeight S T z.2 z.1| = 1 → z.2 = p z.1 := by
  obtain ⟨hst, hse, hsd, -, -, -, -⟩ := S.isDecomposingTube
  have : T2Space S.Surface := T2Space.of_injective_continuous
    (f := fun x : S.Surface => S.tube (x, 0))
    (fun a b e => congrArg Prod.fst (hse.injective e))
    (hst.continuous.comp (continuous_id.prodMk continuous_const))
  let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) S.Surface := S.chartedSpace
  have : IsManifold (𝓡∂ (1 + 1)) ∞ S.Surface := S.isManifold
  set c := fibreHeight S T x₀ 0 with hc
  -- a parametrisation of the boundary curve inside `U`
  let ι : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  obtain ⟨e, hxe, he0, heU, het, hes, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡 1) ι
      (BoundarylessManifold.isInteriorPoint (x := x₀)) hU
  have hmem : ∀ u, u ∈ e.target := fun u => het ▸ mem_univ u
  have hq0 : e.symm 0 = x₀ := by rw [← he0]; exact e.left_inv hxe
  set Φ₀ : ℝ × ℝ → ℝ := fun a => fibreHeight S T (e.symm a.2) a.1 - c with hΦ₀
  have hΦs : ContDiff ℝ ∞ Φ₀ := by
    refine ContDiff.sub ?_ contDiff_const
    have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        fun a : ℝ × ℝ => (e.symm a.2, a.1) :=
      (hei.comp contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff
    exact ((S.contMDiff_fibreHeight hTs).comp hpair).contDiff
  have hzero : ∀ t, |t| ≤ 1 → Φ₀ (t, 0) = 0 := fun t ht => by
    simp only [hΦ₀, hq0]
    rw [S.fibreHeight_of_abs_eq_one hparts x₀ (by simp) ht hx₀, sub_self]
  have hderiv : ∀ σ : ℝ, |σ| = 1 → deriv (fun u => Φ₀ (σ, u)) 0 ≠ 0 := by
    intro σ hσ
    have hσc : fibreHeight S T x₀ σ = c := S.fibreHeight_of_abs_eq_one hparts x₀ (by simp) hσ.le hx₀
    obtain ⟨i, z, hiz⟩ := hedge ⟨S.tube (x₀.1, σ), tube_mem_boundary S x₀ σ⟩ (by
      show |fibreHeight S T x₀ σ| = 1
      rw [hσc]; exact hx₀)
    change γ.collarToBoundary i (z, fibreHeight S T x₀ σ) = _ at hiz
    rw [hσc] at hiz
    have hD : HasFDerivAt Φ₀ (fderiv ℝ Φ₀ (σ, 0)) (σ, 0) :=
      (hΦs.differentiable (by simp) _).hasFDerivAt
    -- the fibre runs along the edge
    have hfib : fderiv ℝ Φ₀ (σ, 0) (1, 0) = 0 := by
      have h1 : HasDerivWithinAt (fun t : ℝ => Φ₀ (t, 0)) (fderiv ℝ Φ₀ (σ, 0) (1, 0))
          (Icc (-1) 1) σ :=
        (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) σ hD
          ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (0 : ℝ)))).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun t : ℝ => Φ₀ (t, 0)) 0 (Icc (-1) 1) σ :=
        (hasDerivWithinAt_const σ _ (0 : ℝ)).congr (fun t ht => hzero t (abs_le.2 ht))
          (hzero σ hσ.le)
      exact (uniqueDiffOn_Icc (by norm_num) σ (abs_le.1 hσ.le)).eq_deriv _ h1 h2
    -- the height grows across the edge
    have hloc : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ S.tube :=
      Manifold.isLocalDiffeomorph_of_isOpenEmbedding hst hse hsd
    have hl := hloc (x₀.1, σ)
    let v : ℝ → M := fun s => γ.collar i (z, s)
    have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ v :=
      (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hv0 : v c = S.tube (x₀.1, σ) := congrArg Subtype.val hiz
    let ξ : ℝ → S.Surface × ℝ := fun s => hl.localInverse (v s)
    have hξ0 : ξ c = (x₀.1, σ) := by
      show hl.localInverse (v c) = _
      rw [hv0]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hsrc : ∀ᶠ s in 𝓝 c, v s ∈ hl.localInverse.source :=
      hv.continuous.continuousAt.eventually_mem
        (hl.localInverse.open_source.mem_nhds (hv0 ▸ hl.localInverse_mem_source))
    have hξt : ∀ᶠ s in 𝓝 c, S.tube (ξ s) = v s := by
      filter_upwards [hsrc] with s hs using hl.localInverse_right_inv hs
    have hξs : ∀ᶠ s in 𝓝 c, ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ξ s := by
      filter_upwards [hsrc] with s hs
      exact ((hl.localInverse.contMDiffOn _ hs).contMDiffAt
        (hl.localInverse.open_source.mem_nhds hs)).comp s (hv s)
    classical
    let w : ℝ → (𝓡∂ 2).boundary S.Surface := fun s =>
      if h : (ξ s).1 ∈ (𝓡∂ 2).boundary S.Surface then ⟨(ξ s).1, h⟩ else x₀
    have hw : ∀ᶠ s in 𝓝 c, ((w s : S.Surface)) = (ξ s).1 := by
      filter_upwards [hξt] with s hs
      have hb : (ξ s).1 ∈ (𝓡∂ 2).boundary S.Surface :=
        (S.isDecomposingTube.2.2.2.1 _).1 (hs ▸ γ.collar_subset i (mem_range_self _))
      simp [w, dif_pos hb]
    have hwc : w c = x₀ := Subtype.ext (by rw [hw.self_of_nhds, hξ0])
    have hws : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ w c :=
      (Manifold.contMDiffWithinAt_boundary_iff (m := 1) (cs := curveCharts S.Surface)
        (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S.Surface)).2
        ((contMDiffAt_fst.comp c hξs.self_of_nhds).congr_of_eventuallyEq hw)
    let a : ℝ → ℝ × ℝ := fun s => ((ξ s).2, e (w s))
    have ha0 : a c = (σ, 0) := by simp [a, hξ0, hwc, he0]
    have had : DifferentiableAt ℝ a c := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => (ξ s).2) c :=
        contMDiffAt_snd.comp c hξs.self_of_nhds
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => e (w s)) c :=
        (hes.contMDiffAt (e.open_source.mem_nhds (hwc.symm ▸ hxe))).comp c hws
      exact (h1.contDiffAt.prodMk h2.contDiffAt).differentiableAt (by simp)
    have hline : Φ₀ ∘ a =ᶠ[𝓝 c] fun s => s - c := by
      filter_upwards [hw, hξt, hws.continuousAt.eventually_mem
        (e.open_source.mem_nhds (hwc.symm ▸ hxe)),
        (isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |c| < 3 / 2 by rw [hx₀]; norm_num)] with s hs1 hs2 hs3 hs4
      show fibreHeight S T (e.symm (e (w s))) (ξ s).2 - c = s - c
      rw [e.left_inv hs3]
      have : (⟨S.tube ((w s).1, (ξ s).2), tube_mem_boundary S (w s) (ξ s).2⟩ :
          (𝓡∂ 3).boundary M) = γ.collarToBoundary i (z, s) := Subtype.ext (by
        show S.tube ((w s).1, (ξ s).2) = v s
        rw [hs1, ← hs2])
      show T _ - c = s - c
      rw [this, hcol, Profile.saturate_of_abs_le hs4.le]
    have h2 : HasDerivAt (Φ₀ ∘ a) (fderiv ℝ Φ₀ (σ, 0) (deriv a c)) c :=
      HasFDerivAt.comp_hasDerivAt c (ha0 ▸ hD) had.hasDerivAt
    have h3 : fderiv ℝ Φ₀ (σ, 0) (deriv a c) = 1 :=
      h2.unique (((hasDerivAt_id c).sub_const c).congr_of_eventuallyEq hline)
    have h4 : fderiv ℝ Φ₀ (σ, 0) (0, 1) ≠ 0 := fun h => by
      have hsplit : deriv a c = (deriv a c).1 • ((1 : ℝ), (0 : ℝ)) +
          (deriv a c).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul, hfib, h] at h3
      simp at h3
    rwa [ParametricMorse.deriv_eq_fderiv_apply hΦs]
  -- translations along the curve switched off into the surface
  obtain ⟨B, τ, hB, hτs, hτi, hτfix, hτtr, hτ0⟩ :=
    BumpTranslation.exists_family (0 : ℝ) one_pos
  obtain ⟨g, η, r, hη, hr, hgs, hg0, hgB, hgroot⟩ :=
    exists_continued_root hΦs hzero hderiv hB
  obtain ⟨k, hk, hko, hk0, hkint⟩ :=
    Manifold.exists_collar_boundary_halfSpace (m := 1) (M := S.Surface)
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) (EuclideanHalfSpace 1 × ℝ) :=
    prodChartedSpace _ _ _ _
  let q : EuclideanHalfSpace 1 × ℝ → S.Surface := fun a => k (a.1, e.symm a.2)
  have hq : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ q := fun a =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞
      ).isLocalDiffeomorph.prodMap fun u : ℝ =>
        (⟨{ toPartialEquiv := e.symm.toPartialEquiv
            open_source := e.symm.open_source
            open_target := e.symm.open_target
            contMDiffOn_toFun := hei.contMDiffOn
            contMDiffOn_invFun := hes }, hmem u, fun _ _ => rfl⟩ :
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ e.symm u)) a) (hk _)
  have hqi : Injective q := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hko.injective h)
    exact Prod.ext h1 (e.symm.injOn (hmem _) (hmem _) h2)
  set ρ : EuclideanHalfSpace 1 → ℝ := fun s => Real.smoothTransition (2 - halfLineCoord s) with hρ
  have hρs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_halfLineCoord)
  have hρ1 : ρ (halfLineMk 0) = 1 := by
    simp only [hρ, halfLineCoord_mk_of_nonneg le_rfl, sub_zero]
    exact Real.smoothTransition.one_of_one_le one_le_two
  set C : Set (EuclideanHalfSpace 1 × ℝ) :=
    (halfLineMk '' Icc 0 2) ×ˢ Metric.closedBall 0 (2 * 1) with hC
  have hCc : IsCompact C :=
    (isCompact_Icc.image continuous_halfLineMk).prod (isCompact_closedBall _ _)
  have hsm : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        fun a : ℝ × (EuclideanHalfSpace 1 × ℝ) => (a.2.1, F (ρ a.2.1 * g a.1, a.2.2)) := fun F hF =>
    (contMDiff_fst.comp contMDiff_snd).prodMk (hF.comp_contMDiff
      (((hρs.comp (contMDiff_fst.comp contMDiff_snd)).mul
        (hgs.contMDiff.comp contMDiff_fst)).prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  have hfix : ∀ F : ℝ → ℝ → ℝ, (∀ u, F 0 u = u) →
      (∀ v, ∀ u ∉ Metric.ball (0 : ℝ) (2 * 1), F v u = u) →
      ∀ t, ∀ a ∉ C, (a.1, F (ρ a.1 * g t) a.2) = a := fun F h0 hF t a ha => by
    refine Prod.ext rfl ?_
    by_cases hu : a.2 ∈ Metric.closedBall (0 : ℝ) (2 * 1)
    · have h2 : 2 ≤ halfLineCoord a.1 := le_of_not_gt fun hlt => ha
        ⟨⟨halfLineCoord a.1, ⟨halfLineCoord_nonneg _, hlt.le⟩, halfLineMk_coord _⟩, hu⟩
      show F (ρ a.1 * g t) a.2 = a.2
      rw [show ρ a.1 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, h0]
    · exact hF _ _ fun h => hu (Metric.ball_subset_closedBall h)
  have hτ0' : ∀ u, (τ 0).symm u = u := fun u => by
    conv_lhs => rw [← hτ0 u]
    exact (τ 0).symm_apply_apply u
  have hτfix' : ∀ v, ∀ u ∉ Metric.ball (0 : ℝ) (2 * 1), (τ v).symm u = u := fun v u hu => by
    rw [Homeomorph.symm_apply_eq]
    exact (hτfix v u hu).symm
  have hg00 : g 0 = 0 := hg0 0 (by simp)
  obtain ⟨Φ, hΦ1, -, hΦq, hΦfix⟩ := Manifold.exists_diffeomorph_family_implant hqi hq hCc
    (k := fun t a => (a.1, τ (ρ a.1 * g t) a.2)) (l := fun t a => (a.1, (τ (ρ a.1 * g t)).symm a.2))
    (hsm _ hτs) (hsm _ hτi) (fun t a => Prod.ext rfl ((τ _).apply_symm_apply _))
    (fun t a => Prod.ext rfl ((τ _).symm_apply_apply _))
    (fun a => Prod.ext rfl (by rw [hg00, mul_zero, hτ0]))
    (hfix (fun v u => τ v u) hτ0 hτfix)
  obtain ⟨Φ', hΦ'1, -, hΦ'q, hΦ'fix⟩ := Manifold.exists_diffeomorph_family_implant hqi hq hCc
    (k := fun t a => (a.1, (τ (ρ a.1 * g t)).symm a.2)) (l := fun t a => (a.1, τ (ρ a.1 * g t) a.2))
    (hsm _ hτi) (hsm _ hτs) (fun t a => Prod.ext rfl ((τ _).symm_apply_apply _))
    (fun t a => Prod.ext rfl ((τ _).apply_symm_apply _))
    (fun a => Prod.ext rfl (by rw [hg00, mul_zero, hτ0']))
    (hfix (fun v u => (τ v).symm u) hτ0' hτfix')
  refine ⟨Φ, hΦ1, hΦ'1.congr fun a => ?_, fun t ht y => ?_, fun t y hy => ?_,
    fun t => e.symm (g t), fun t => heU (e.map_target (hmem _)), fun t => ?_, fun σ hσ => ?_⟩
  · refine (Φ a.1).injective ?_
    show Φ a.1 ((Φ a.1).symm a.2) = Φ a.1 (Φ' a.1 a.2)
    rw [(Φ a.1).apply_symm_apply]
    by_cases h : a.2 ∈ q '' C
    · obtain ⟨b, -, hb⟩ := h
      rw [← hb, hΦ'q, hΦq]
      exact congrArg q (Prod.ext rfl ((τ _).apply_symm_apply _).symm)
    · rw [hΦ'fix _ _ h, hΦfix _ _ h]
  · by_cases h : y ∈ q '' C
    · obtain ⟨b, -, rfl⟩ := h
      rw [hΦq, hg0 t ht, mul_zero, hτ0]
    · exact hΦfix t y h
  · refine hΦfix t y ?_
    rintro ⟨⟨s, u⟩, -, hsu⟩
    have hs : s = halfLineMk 0 := by
      by_contra hs
      have hpos : 0 < halfLineCoord s := (halfLineCoord_nonneg s).lt_of_ne fun h0 =>
        hs (by rw [← halfLineMk_coord s, ← h0])
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hkint s (e.symm u) hpos)
        (show (𝓡∂ 2).IsBoundaryPoint (q (s, u)) from hsu ▸ y.2)
    subst hs
    refine hy ?_
    obtain rfl : e.symm u = y := Subtype.ext ((hk0 _).symm.trans hsu)
    exact heU (e.map_target (hmem u))
  · have hx : x₀.1 = q (halfLineMk 0, 0) := by
      show _ = k (halfLineMk 0, e.symm 0)
      rw [hq0, hk0]
    rw [hx, hΦq]
    show k (halfLineMk 0, e.symm (τ (ρ (halfLineMk 0) * g t) 0)) = _
    rw [hρ1, one_mul, hτtr _ (by rw [Real.norm_eq_abs]; exact hgB t) 0 (by simp), zero_add, hk0]
  · have hnear : ∀ᶠ t in 𝓝 σ, abs (|t| - 1) < η :=
      ((continuous_abs.sub continuous_const).abs.continuousAt).eventually
        (gt_mem_nhds (by simp [hσ, hη]))
    refine ⟨hnear.mono fun t ht => sub_eq_zero.1 (hgroot t ht).1, ?_⟩
    have hfσ : fibreHeight S T x₀ σ = c := S.fibreHeight_of_abs_eq_one hparts x₀ (by simp) hσ.le hx₀
    have hcont : ContinuousAt (fun z : ℝ × (𝓡∂ 2).boundary S.Surface => fibreHeight S T z.2 z.1)
        (σ, x₀) :=
      ((S.contMDiff_fibreHeight hTs).continuous.comp
        (continuous_snd.prodMk continuous_fst)).continuousAt
    have h1 : ∀ᶠ z in 𝓝 (σ, x₀), |fibreHeight S T z.2 z.1 - c| < 1 :=
      (hcont.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simp [hfσ, hc]))
    have h2 : ∀ᶠ z : ℝ × (𝓡∂ 2).boundary S.Surface in 𝓝 (σ, x₀),
        z.2 ∈ e.source ∧ |e z.2| < r ∧ abs (|z.1| - 1) < η := by
      refine (continuousAt_snd.eventually_mem (e.open_source.mem_nhds hxe)).and
        (Filter.Eventually.and ?_
          ((continuousAt_fst (p := (σ, x₀))).eventually hnear))
      exact (((e.continuousAt hxe).comp (x := (σ, x₀)) continuousAt_snd).abs).eventually
        (gt_mem_nhds (by simpa [he0] using hr))
    filter_upwards [h1, h2] with z hz1 ⟨hz2, hz3, hz4⟩ hz
    have hfc : fibreHeight S T z.2 z.1 = c := by
      obtain ⟨a1, a2⟩ := abs_lt.1 hz1
      rcases (abs_eq zero_le_one).1 hz with h | h <;>
        rcases (abs_eq zero_le_one).1 hx₀ with h' | h' <;> linarith
    rw [← (hgroot z.1 hz4).2 (e z.2) hz3 (by simp [hΦ₀, e.left_inv hz2, hfc]), e.left_inv hz2]

include hTs hparts in
/-- The points over the edges are isolated. -/
private theorem finite_crossings
    (hedge : ∀ y, |T y| = 1 → ∃ i z, γ.collarToBoundary i (z, T y) = y)
    (hcol : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2) :
    {x | |fibreHeight S T x 0| = 1}.Finite := by
  have := isCompact_iff_compactSpace.1
    ((𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)).isCompact
  have hcl : IsClosed {x | |fibreHeight S T x 0| = 1} :=
    isClosed_eq ((S.contMDiff_fibreHeight hTs).continuous.comp
      (continuous_id.prodMk continuous_const)).abs continuous_const
  refine hcl.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  obtain ⟨Φ, -, -, hid, -, p, -, hp, hσ⟩ :=
    S.exists_crossing_motion hTs hparts hedge hcol hx (univ_mem (f := 𝓝 x))
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    ((continuous_const.prodMk continuous_id).continuousAt.eventually (hσ 1 abs_one).2 :
      ∀ᶠ y in 𝓝 x, |fibreHeight S T y 1| = 1 → y = p 1)
  refine ⟨V, hVo, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hxV, hx⟩)⟩
  rintro y ⟨hyV, hy⟩
  have h1 : |fibreHeight S T y 1| = 1 := by
    rw [S.fibreHeight_of_abs_eq_one hparts y (by simp) (by simp) hy]
    exact hy
  have hx1 : p 1 = x := Subtype.ext ((hp 1).symm.trans (hid 1 (by simp) _))
  exact (hV y hyV h1).trans hx1

end Height

/-- **Fibres continued.**  For some `l > 1` there is a product neighbourhood of a decomposing
surface whose fibres up to width `1 / l` are those of the given one up to width one. -/
theorem exists_longer_tube (hT : γ.tori = ∅) :
    ∃ l > (1 : ℝ), ∃ T' : S.Surface × ℝ → M, IsDecomposingTube γ T' ∧
      ∀ p : S.Surface × ℝ, |l * p.2| ≤ 1 → T' p = S.tube (p.1, l * p.2) := by
  classical
  obtain ⟨T, hTs, hcol, hparts, hedge⟩ := γ.exists_heightCoordinate hT
  have hfin := S.finite_crossings hTs hparts hedge hcol
  have := isCompact_iff_compactSpace.1
    ((𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)).isCompact
  have : T2Space ((𝓡∂ 2).boundary S.Surface) := by
    have : T2Space S.Surface := T2Space.of_injective_continuous
      (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e))
      (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))
    infer_instance
  obtain ⟨U, hU, hUdisj⟩ := hfin.t2_separation
  set E := {x | |fibreHeight S T x 0| = 1} with hE
  choose Φ hΦs hΦi hΦid hΦfix p hpU hpx hpσ using fun x : E =>
    S.exists_crossing_motion hTs hparts hedge hcol x.2 ((hU x.1).2.mem_nhds (hU x.1).1)
  have : Fintype E := hfin.fintype
  obtain ⟨Ψ, hΨs, hΨi, hΨid, hΨp, -⟩ : ∃ Ψ : ℝ → S.Surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.Surface,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun a : ℝ × S.Surface => Ψ a.1 a.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun a : ℝ × S.Surface => (Ψ a.1).symm a.2) ∧
      (∀ t, |t| ≤ 1 → ∀ y, Ψ t y = y) ∧
      (∀ x ∈ (Finset.univ : Finset E), ∀ t, Ψ t x.1.1 = (p x t).1) ∧
      ∀ t (y : (𝓡∂ 2).boundary S.Surface),
        (∀ x ∈ (Finset.univ : Finset E), y ∉ U x.1) → Ψ t y.1 = y.1 := by
    induction (Finset.univ : Finset E) using Finset.induction_on with
    | empty => exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd,
        fun _ _ _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), fun _ _ _ => rfl⟩
    | @insert j s hj ih =>
      obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := ih
      refine ⟨fun t => (Ψ t).trans (Φ j t), (hΦs j).comp (contMDiff_fst.prodMk h1),
        h2.comp (contMDiff_fst.prodMk (hΦi j)), fun t ht y => ?_, fun x hx t => ?_,
        fun t y hy => ?_⟩
      · show Φ j t (Ψ t y) = y
        rw [h3 t ht, hΦid j t ht]
      · show Φ j t (Ψ t x.1.1) = _
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rw [h5 t x.1 fun z hz hxz => disjoint_left.1
            (hUdisj x.2 z.2 fun h => hj (Subtype.ext h ▸ hz)) (hU x.1).1 hxz, hpx x t]
        · rw [h4 x hx' t, hΦfix j t (p x t) fun h => disjoint_left.1
            (hUdisj x.2 j.2 fun e => hj (Subtype.ext e ▸ hx')) (hpU x t) h]
      · show Φ j t (Ψ t y.1) = y.1
        rw [h5 t y fun z hz => hy z (Finset.mem_insert_of_mem hz),
          hΦfix j t y (hy j (Finset.mem_insert_self _ _))]
  -- no other fibre point is in an edge slightly beyond width one
  have hclose : ∀ σ : ℝ, |σ| = 1 → ∀ᶠ t in 𝓝 σ,
      (∀ x : E, fibreHeight S T (p x t) t = fibreHeight S T x.1 0) ∧
      ∀ y ∈ (univ : Set ((𝓡∂ 2).boundary S.Surface)),
        |fibreHeight S T y t| = 1 → ∃ x : E, y = p x t := by
    intro σ hσ
    refine (eventually_all.2 fun x => (hpσ x σ hσ).1).and
      (isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_)
    by_cases hy : |fibreHeight S T y σ| = 1
    · have hy0 : y ∈ E := by
        show |fibreHeight S T y 0| = 1
        rw [S.fibreHeight_of_abs_eq_one hparts y hσ.le (by simp) hy]
        exact hy
      filter_upwards [(hpσ ⟨y, hy0⟩ σ hσ).2] with z hz h using ⟨⟨y, hy0⟩, hz h⟩
    · have hcont : Continuous fun z : ℝ × (𝓡∂ 2).boundary S.Surface =>
          |fibreHeight S T z.2 z.1| :=
        ((S.contMDiff_fibreHeight hTs).continuous.comp
          (continuous_snd.prodMk continuous_fst)).abs
      filter_upwards [(hcont.continuousAt (x := (σ, y))).eventually (isOpen_ne.mem_nhds hy)] with z
        hz h using absurd h hz
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hclose 1 abs_one)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hclose (-1) (by simp))
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hbeyond : ∀ t, 1 < |t| → |t| ≤ 1 + δ →
      (∀ x : E, fibreHeight S T (p x t) t = fibreHeight S T x.1 0) ∧
        ∀ y, |fibreHeight S T y t| = 1 → ∃ x : E, y = p x t := by
    intro t ht ht'
    have hδ' : δ < δ₁ ∧ δ < δ₂ := by
      constructor <;> simp only [δ] <;>
        linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp] at ht ht'
      obtain ⟨a, b⟩ := h1 (show dist t 1 < δ₁ by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      exact ⟨a, fun y => b y (mem_univ y)⟩
    · rw [abs_of_nonpos hn] at ht ht'
      obtain ⟨a, b⟩ := h2 (show dist t (-1) < δ₂ by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      exact ⟨a, fun y => b y (mem_univ y)⟩
  have hΨb : ∀ t y, Ψ t y ∈ (𝓡∂ 2).boundary S.Surface ↔ y ∈ (𝓡∂ 2).boundary S.Surface :=
    fun t y => Set.ext_iff.1 ((Ψ t).preimage_boundary (n := ∞) (by simp)) y
  -- the parts are constant along the continued fibres
  have hkeep : ∀ x : (𝓡∂ 2).boundary S.Surface, ∀ t, |t| ≤ 1 + δ →
      (S.tube (Ψ t x.1, t) ∈ γ.rPlus ↔ S.tube (x.1, 0) ∈ γ.rPlus) ∧
        (S.tube (Ψ t x.1, t) ∈ γ.rMinus ↔ S.tube (x.1, 0) ∈ γ.rMinus) ∧
        (S.tube (Ψ t x.1, t) ∈ γ.annuli ↔ S.tube (x.1, 0) ∈ γ.annuli) := by
    intro x t ht
    let y : ℝ → (𝓡∂ 2).boundary S.Surface := fun s => ⟨Ψ s x.1, (hΨb s _).2 x.2⟩
    set h : ℝ → ℝ := fun s => fibreHeight S T (y s) s with hh
    have hy0 : y 0 = x := Subtype.ext (hΨid 0 (by simp) _)
    suffices key : (1 ≤ h t ↔ 1 ≤ h 0) ∧ (h t ≤ -1 ↔ h 0 ≤ -1) ∧ (|h t| ≤ 1 ↔ |h 0| ≤ 1) by
      have ht' := hparts ⟨S.tube ((y t).1, t), tube_mem_boundary S (y t) t⟩
      have h0' := hparts ⟨S.tube (x.1, 0), tube_mem_boundary S x 0⟩
      rw [show h 0 = fibreHeight S T x 0 by simp only [hh, hy0]] at key
      exact ⟨ht'.1.trans (key.1.trans h0'.1.symm), ht'.2.1.trans (key.2.1.trans h0'.2.1.symm),
        ht'.2.2.trans (key.2.2.trans h0'.2.2.symm)⟩
    by_cases hx : x ∈ E
    · have hc : ∀ s, |s| ≤ 1 + δ → h s = fibreHeight S T x 0 := fun s hs => by
        rcases le_or_gt |s| 1 with h' | h'
        · have : y s = x := Subtype.ext (hΨid s h' _)
          show fibreHeight S T (y s) s = _
          rw [this, S.fibreHeight_of_abs_eq_one hparts x (by simp) h' hx]
        · have : y s = p ⟨x, hx⟩ s := Subtype.ext (hΨp ⟨x, hx⟩ (Finset.mem_univ _) s)
          show fibreHeight S T (y s) s = _
          rw [this, (hbeyond s h' hs).1 ⟨x, hx⟩]
      rw [hc t ht, hc 0 (by rw [abs_zero]; linarith)]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    have hne : ∀ s, |s| ≤ 1 + δ → |h s| ≠ 1 := fun s hs h' => by
      rcases le_or_gt |s| 1 with hs' | hs'
      · have : y s = x := Subtype.ext (hΨid s hs' _)
        simp only [hh, this] at h'
        exact hx (show |fibreHeight S T x 0| = 1 by
          rw [S.fibreHeight_of_abs_eq_one hparts x hs' (by simp) h']; exact h')
      · obtain ⟨z, hz⟩ := (hbeyond s hs' hs).2 _ h'
        have h2 : (y s).1 = Ψ s z.1.1 := by rw [hΨp z (Finset.mem_univ _) s, hz]
        have h3 : x.1 = z.1.1 := (Ψ s).injective h2
        exact hx (Subtype.ext h3 ▸ z.2)
    have hcont : Continuous h :=
      (S.contMDiff_fibreHeight hTs).continuous.comp
        (f := fun s => (y s, s)) (((hΨs.continuous.comp (continuous_id.prodMk
          continuous_const)).subtype_mk _).prodMk continuous_id)
    have hseg : ∀ {s s'}, |s| ≤ 1 + δ → |s'| ≤ 1 + δ → ∀ c ∈ ({-1, 1} : Set ℝ),
        h s ≤ c → h s' ≤ c := fun {s s'} hs hs' c hc hle => by
      by_contra hgt
      obtain ⟨w, hw, hwc⟩ := intermediate_value_uIcc hcont.continuousOn
        (Icc_subset_uIcc ⟨hle, (not_le.1 hgt).le⟩ : c ∈ uIcc (h s) (h s'))
      refine hne w ?_ ?_
      · rw [abs_le] at hs hs' ⊢
        rcases mem_uIcc.1 hw with hw' | hw' <;> constructor <;> linarith
      · rcases hc with rfl | rfl <;> simp [hwc]
    have h0 : |(0 : ℝ)| ≤ 1 + δ := by rw [abs_zero]; linarith
    have hm := hseg ht h0 (-1) (by simp)
    have hm' := hseg h0 ht (-1) (by simp)
    have hp := hseg ht h0 1 (by simp)
    have hp' := hseg h0 ht 1 (by simp)
    have ne₁ : ∀ s, |s| ≤ 1 + δ → h s ≠ 1 ∧ h s ≠ -1 := fun s hs =>
      ⟨fun e => hne s hs (by simp [e]), fun e => hne s hs (by simp [e])⟩
    obtain ⟨nt, nt'⟩ := ne₁ t ht
    obtain ⟨n0, n0'⟩ := ne₁ 0 h0
    have lp : ∀ {a : ℝ}, a ≠ 1 → (1 ≤ a ↔ ¬a ≤ 1) := fun ha =>
      ⟨fun h => not_le.2 (h.lt_of_ne ha.symm), fun h => (not_le.1 h).le⟩
    refine ⟨by rw [lp nt, lp n0]; exact not_congr ⟨hp, hp'⟩, ⟨hm, hm'⟩, ?_⟩
    rw [abs_le, abs_le]
    have lm : ∀ {a : ℝ}, a ≠ -1 → (-1 ≤ a ↔ ¬a ≤ -1) := fun ha =>
      ⟨fun h => not_le.2 (h.lt_of_ne ha.symm), fun h => (not_le.1 h).le⟩
    rw [lm nt', lm n0']
    exact and_congr (not_congr ⟨hm, hm'⟩) ⟨hp, hp'⟩
  set l := 1 + δ
  have hl : 0 < l := by linarith
  let D : (S.Surface × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ S.Surface × ℝ :=
    { toFun := fun a => (Ψ (l * a.2) a.1, l * a.2)
      invFun := fun a => ((Ψ a.2).symm a.1, l⁻¹ * a.2)
      left_inv := fun a => Prod.ext ((Ψ _).symm_apply_apply _) (inv_mul_cancel_left₀ hl.ne' _)
      right_inv := fun a => by
        simp only [mul_inv_cancel_left₀ hl.ne', Diffeomorph.apply_symm_apply]
      contMDiff_toFun :=
        (hΨs.comp ((contMDiff_const.mul contMDiff_snd).prodMk contMDiff_fst)).prodMk
          (contMDiff_const.mul contMDiff_snd)
      contMDiff_invFun :=
        (hΨi.comp (contMDiff_snd.prodMk contMDiff_fst)).prodMk
          (contMDiff_const.mul contMDiff_snd) }
  refine ⟨l, by linarith, S.tube ∘ D, S.isDecomposingTube_comp_diffeomorph hT D
    (fun a => hΨb _ _) hl (inv_pos.2 hl) (fun x t ht => ?_) (fun x hx t ht => ?_), fun a ha => ?_⟩
  · refine Prod.ext (hΨid _ ?_ _) rfl
    rw [abs_mul, abs_of_pos hl]
    have := (mul_lt_mul_iff_right₀ hl).2 ht
    rw [mul_inv_cancel₀ hl.ne'] at this
    exact this.le
  · refine hkeep ⟨x, hx⟩ _ ?_
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_of_le_one_right hl.le (abs_le.2 ht)
  · exact congrArg S.tube (Prod.ext (hΨid _ ha _) rfl)

end Sutured.DecomposingSurface
