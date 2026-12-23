/-
Bands and annuli with the same edge are carried to each other.
-/
import Canon.Lemmas.RibbonTangleFunctor.SurfaceExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Uniqueness of bands and annuli along an edge

Finitely many disjoint embedded bands and annuli in space are made thin by a motion of space.  Thin
bands and annuli that have the edge `s = 0` in common and do not lie on opposite sides of it are
carried to each other.  So the surfaces are determined by their edges and the sides on which they
lie, up to motions of space.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsSheets`: disjoint embedded bands and annuli.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsSheets.exists_supportedFamily_thin`: they are made thin.
* `ComparisonTheorems.RibbonTangleFunctor.IsSheets.exists_supportedFamily_of_edges`: they are determined
  by their edges.
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

/-- The square `[0, 1]²` of the parameters of a band. -/
def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Smooth maps `M i` of the plane to space that restrict to disjoint embedded bands, for `P i = 0`,
and annuli, where `P i` is the period of the first parameter.  Both are run through when the
parameters lie in the square `[0, 1]²`. -/
structure IsSheets {ι : Type*} (P : ι → ℝ) (M : ι → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (M i)
  periodic : ∀ i t s, M i (t + P i, s) = M i (t, s)
  immersed : ∀ i, ∀ x ∈ square, Injective (fderiv ℝ (M i) x)
  injective : ∀ i j, ∀ x ∈ square, ∀ y ∈ square, M i x = M j y →
    i = j ∧ ∃ k : ℤ, y = (x.1 + k * P i, x.2)

namespace IsSheets

variable {ι : Type*} [Finite ι] {P : ι → ℝ} {M M' : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
  {O : Set (ℝ × ℝ × ℝ)}

/-- The differential of the map that multiplies the second coordinate by a positive function of the
first one is injective. -/
theorem injective_fderiv_scale {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {x : ℝ × ℝ} (h : 0 < w x.1) :
    Injective (fderiv ℝ (fun y : ℝ × ℝ => (y.1, y.2 * w y.1)) x) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => w y.1)
      ((fderiv ℝ w x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
    (hw.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (y.1, y.2 * w y.1)) _ x :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).mul h1)
  rw [h2.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hab
  obtain ⟨rfl, hb⟩ := hab
  simpa [h.ne'] using hb

/-- **Bands and annuli are made thin.**  The width of the surfaces of `M` is multiplied by a
function `d i` with values in `(0, 1]` that is `1` near the ends of the bands.  If all other points
lie in the open set `O`, a family of diffeomorphisms supported in `O` carries the surfaces to the
thin ones. -/
theorem exists_supportedFamily_thin (hM : IsSheets P M) {d : ι → ℝ → ℝ}
    (hd : ∀ i, ContDiff ℝ ∞ (d i)) (hdP : ∀ i t, d i (t + P i) = d i t)
    (hd01 : ∀ i t, d i t ∈ Ioc (0 : ℝ) 1) (hO : IsOpen O)
    (hMO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, M i (t, s) ∈ O) ∨
      ∀ᶠ t' in 𝓝 t, d i t' = 1) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      ∀ i, ∀ x ∈ square, Θ 1 (M i x) = M i (x.1, x.2 * d i x.1) := by
  set w : ℝ → ι → ℝ → ℝ := fun u i t => 1 - u * (1 - d i t) with hw
  have hw01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, w u i t ∈ Ioc (0 : ℝ) 1 := fun u hu i t => by
    obtain ⟨h1, h2⟩ := hd01 i t
    constructor
    · nlinarith [hu.1, hu.2, mul_le_of_le_one_left (sub_nonneg.2 h2) hu.2]
    · nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.2 h2)]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ square, (x.1, x.2 * w u i x.1) ∈ square :=
    fun u hu i x hx => ⟨hx.1, mul_nonneg hx.2.1 (hw01 u hu i x.1).1.le,
      mul_le_one₀ hx.2.2 (hw01 u hu i x.1).1.le (hw01 u hu i x.1).2⟩
  have hwc : ∀ u i, ContDiff ℝ ∞ (w u i) := fun u i =>
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (hd i)))
  obtain ⟨Θ, hΘ, h⟩ := exists_supportedFamily_of_surfaces
    (F := fun u i x => M i (x.1, x.2 * w u i x.1)) (P := P) (K := fun _ => square)
    (fun i => by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => d i p.2.1 := (hd i).comp (by fun_prop)
      exact (hM.contDiff i).comp (by fun_prop))
    (fun u i t s => by simp only [hw, hdP, hM.periodic])
    (fun _ => isCompact_Icc.prod isCompact_Icc)
    (fun u hu i j x hx y hy hxy => by
      obtain ⟨rfl, k, hk⟩ := hM.injective i j _ (hmem u hu i x hx) _ (hmem u hu j y hy) hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      refine ⟨rfl, k, Prod.ext h1 ?_⟩
      have h3 : w u i y.1 = w u i x.1 := by
        have h4 : d i y.1 = d i x.1 := by
          rw [h1]
          exact (show Periodic (d i) (P i) from hdP i).int_mul k x.1
        simp only [hw, h4]
      rw [h3] at h2
      exact mul_right_cancel₀ (hw01 u hu i x.1).1.ne' h2)
    (fun u hu i x hx => by
      have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1, y.2 * w u i y.1) := by
        have := (hwc u i).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        exact contDiff_fst.prodMk (contDiff_snd.mul this)
      have h2 := fderiv_comp x ((hM.contDiff i).differentiable (by simp) (x.1, x.2 * w u i x.1))
        (h1.differentiable (by simp) x)
      rw [show (fun x => M i (x.1, x.2 * w u i x.1)) =
        M i ∘ fun y : ℝ × ℝ => (y.1, y.2 * w u i y.1) from rfl, h2]
      exact (hM.immersed i _ (hmem u hu i x hx)).comp
        (injective_fderiv_scale (hwc u i) (hw01 u hu i x.1).1))
    hO
    (fun i x hx => (hMO i x.1 hx.1).imp (fun h u hu => h _ (hmem u hu i x hx).2) fun h => by
      filter_upwards [continuous_fst.continuousAt.eventually h] with y hy u
      simp only [hw, hy, sub_self, mul_zero, sub_zero])
  refine ⟨Θ, hΘ, fun i x hx => ?_⟩
  have h1 := subset_of_mem_nhdsSet (h i) hx
  simpa [hw] using h1

/-- **Thin bands and annuli with a common edge are carried to each other.**  Let the surfaces of `M`
and `M'` have the same edges `s = 0`, let them agree near the ends of the bands, and suppose that
along the edges their sides can be joined by segments that do not meet the tangent line.  If all
edges lie in the open set `O`, apart from the ends of the bands, then a family of diffeomorphisms
supported in `O` carries each surface of `M`, near its edge and near the ends of the bands, to that
of `M'`. -/
theorem exists_supportedFamily_near (hM : IsSheets P M) (hM' : IsSheets P M')
    (hedge : ∀ i t, M i (t, 0) = M' i (t, 0))
    (hside : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![fderiv ℝ (M i) (t, 0) (1, 0),
        fderiv ℝ (M i) (t, 0) (0, 1) +
          u • (fderiv ℝ (M' i) (t, 0) (0, 1) - fderiv ℝ (M i) (t, 0) (0, 1))])
    {T : ι → Set ℝ} (hT : ∀ i, IsCompact (T i)) (hT01 : ∀ i, T i ⊆ Icc 0 1)
    (hend : ∀ i, ∀ t ∈ T i, ∀ᶠ t' in 𝓝 t, ∀ s, M i (t', s) = M' i (t', s)) (hO : IsOpen O)
    (hMO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, M i (t, 0) ∈ O ∨ t ∈ T i) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (Icc 0 1 ×ˢ {0} ∪ T i ×ˢ Icc 0 1), Θ 1 (M i x) = M' i x := by
  set F : ℝ → ι → ℝ × ℝ → ℝ × ℝ × ℝ := fun u i x => M i x + u • (M' i x - M i x) with hF
  set K : ι → Set (ℝ × ℝ) := fun i => Icc 0 1 ×ˢ {0} ∪ T i ×ˢ Icc 0 1 with hK
  have hsub : ∀ i, K i ⊆ square := fun i => by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by rw [h2]; exact ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨hT01 i h1, h2⟩
  have hrest : ∀ i, ∀ t ∈ T i, ∀ s, ∀ᶠ y in 𝓝 (t, s), M i y = M' i y := fun i t ht s => by
    filter_upwards [continuous_fst.continuousAt.eventually (hend i t ht)] with y hy using hy y.2
  have hFK : ∀ u i, ∀ x ∈ K i, F u i x = M i x := by
    rintro u i ⟨t, s⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain rfl : s = 0 := h2
      simp only [hF, hedge, sub_self, smul_zero, add_zero]
    · simp only [hF, (hrest i t h1 s).self_of_nhds, sub_self, smul_zero, add_zero]
  have hdM : ∀ i x, HasFDerivAt (M i) (fderiv ℝ (M i) x) x := fun i x =>
    ((hM.contDiff i).differentiable (by simp) x).hasFDerivAt
  have hdM' : ∀ i x, HasFDerivAt (M' i) (fderiv ℝ (M' i) x) x := fun i x =>
    ((hM'.contDiff i).differentiable (by simp) x).hasFDerivAt
  obtain ⟨Θ, hΘ, h⟩ := exists_supportedFamily_of_surfaces (F := F) (P := P) (K := K)
    (fun i => by
      have h1 := (hM.contDiff i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
      have h2 := (hM'.contDiff i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
      exact h1.add (contDiff_fst.smul (h2.sub h1)))
    (fun u i t s => by simp only [hF, hM.periodic, hM'.periodic])
    (fun i => (isCompact_Icc.prod isCompact_singleton).union ((hT i).prod isCompact_Icc))
    (fun u _ i j x hx y hy hxy => by
      rw [hFK u i x hx, hFK u j y hy] at hxy
      exact hM.injective i j x (hsub i hx) y (hsub j hy) hxy)
    (fun u hu i x hx => by
      obtain ⟨t, s⟩ := x
      have hd : fderiv ℝ (F u i) (t, s) = fderiv ℝ (M i) (t, s) +
          u • (fderiv ℝ (M' i) (t, s) - fderiv ℝ (M i) (t, s)) :=
        ((hdM i _).add (((hdM' i _).sub (hdM i _)).const_smul u)).fderiv
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : s = 0 := h2
        have h3 : fderiv ℝ (M' i) (t, 0) (1, 0) = fderiv ℝ (M i) (t, 0) (1, 0) := by
          have e1 := (hdM i (t, 0)).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
          have e2 := (hdM' i (t, 0)).comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
          refine e2.unique (e1.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_))
          exact (hedge i t').symm
        rw [hd, injective_iff_map_eq_zero]
        intro v hv
        have h4 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [h4, map_add, map_smul, map_smul] at hv
        simp only [add_apply, smul_apply, sub_apply, h3, sub_self, smul_zero, add_zero] at hv
        obtain ⟨h5, h6⟩ := LinearIndependent.pair_iff.1 (hside i t h1 u hu) _ _ hv
        exact Prod.ext h5 h6
      · have h3 : M' i =ᶠ[𝓝 (t, s)] M i := (hrest i t h1 s).mono fun y hy => hy.symm
        rw [hd, h3.fderiv_eq, sub_self, smul_zero, add_zero]
        exact hM.immersed i _ (hsub i (Or.inr ⟨h1, h2⟩)))
    hO
    (fun i x hx => by
      have h1 : ∀ t ∈ T i, ∀ s, ∀ᶠ y in 𝓝 (t, s), ∀ u, F u i y = F 0 i y := fun t ht s => by
        filter_upwards [hrest i t ht s] with y hy u
        simp only [hF, hy, sub_self, smul_zero]
      obtain ⟨t, s⟩ := x
      rcases id hx with ⟨h2, h3⟩ | ⟨h2, -⟩
      · obtain rfl : s = 0 := h3
        exact (hMO i t h2).imp (fun h u _ => by rwa [hFK u i _ hx]) fun h => h1 t h 0
      · exact Or.inr (h1 t h2 s))
  refine ⟨Θ, hΘ, fun i => ?_⟩
  filter_upwards [h i] with x hx
  simpa [hF] using hx

/-- A smooth function on the line with values in `(0, 1]` that is `1` near and beyond the ends of
`[0, 1]` and small in between. -/
theorem exists_width {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ (∀ t, d t ∈ Ioc (0 : ℝ) 1) ∧
      (∀ t, t ≤ a / 2 ∨ 1 - a / 2 ≤ t → d t = 1) ∧ ∀ t ∈ Icc a (1 - a), d t = η := by
  set β : ℝ → ℝ := fun t => Real.smoothTransition ((t - a / 2) / (a / 2)) *
    Real.smoothTransition ((1 - a / 2 - t) / (a / 2)) with hβ
  have ha' : 0 < a / 2 := half_pos ha
  have h01 : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  refine ⟨fun t => 1 - (1 - η) * β t, contDiff_const.sub (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))), fun t => ⟨?_, ?_⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · nlinarith [(h01 t).1, (h01 t).2, mul_le_of_le_one_right (sub_nonneg.2 hη1) (h01 t).2]
  · nlinarith [mul_nonneg (sub_nonneg.2 hη1) (h01 t).1]
  · have : β t = 0 := by
      simp only [hβ]
      rcases ht with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos (x := (t - a / 2) / (a / 2))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le), zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - a / 2 - t) / (a / 2))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le), mul_zero]
    simp only [this, mul_zero, sub_zero]
  · have : β t = 1 := by
      simp only [hβ]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div ha').2 (by linarith [ht.1])),
        Real.smoothTransition.one_of_one_le ((one_le_div ha').2 (by linarith [ht.2])), mul_one]
    simp only [this, mul_one, sub_sub_cancel]

/-- **Bands and annuli are determined by their edges.**  Let the surfaces of `M` and `M'` have the
same edges `s = 0`, let them agree near the ends of the bands, and suppose that along the edges
their sides can be joined by segments that do not meet the tangent line.  If the surfaces lie in the
open set `O`, apart from the ends of the bands, then a family of diffeomorphisms supported in `O`
carries the surfaces of `M` to those of `M'`. -/
theorem exists_supportedFamily_of_edges (hM : IsSheets P M) (hM' : IsSheets P M')
    (hedge : ∀ i t, M i (t, 0) = M' i (t, 0))
    (hside : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![fderiv ℝ (M i) (t, 0) (1, 0),
        fderiv ℝ (M i) (t, 0) (0, 1) +
          u • (fderiv ℝ (M' i) (t, 0) (0, 1) - fderiv ℝ (M i) (t, 0) (0, 1))])
    (hend : ∀ i, P i = 0 → ∃ ε > 0, ∀ t, t < ε ∨ 1 - ε < t → ∀ s, M i (t, s) = M' i (t, s))
    (hO : IsOpen O)
    (hMO : ∀ i, ∀ x ∈ square, (M i x ∈ O ∧ M' i x ∈ O) ∨ P i = 0 ∧ (x.1 = 0 ∨ x.1 = 1)) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      ∀ i, ∀ x ∈ square, Θ 1 (M i x) = M' i x := by
  have hex : ∀ i, ∃ a > 0, P i = 0 → ∀ t, t < 2 * a ∨ 1 - 2 * a < t →
      ∀ s, M i (t, s) = M' i (t, s) := fun i => by
    by_cases h : P i = 0
    · obtain ⟨ε, hε, h1⟩ := hend i h
      exact ⟨ε / 2, half_pos hε, fun _ => by simpa [mul_div_cancel₀] using h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose a ha hag using hex
  -- the surfaces near the edges and near the ends of the bands
  set T : ι → Set ℝ := fun i => {t | P i = 0 ∧ t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ a i ∨ 1 - a i ≤ t)} with hT
  have hTc : ∀ i, IsCompact (T i) := fun i => by
    by_cases h : P i = 0
    · have : T i = Icc 0 1 ∩ (Iic (a i) ∪ Ici (1 - a i)) := by
        ext t
        simp [hT, h]
      rw [this]
      exact isCompact_Icc.inter_right (isClosed_Iic.union isClosed_Ici)
    · have : T i = ∅ := by
        ext t
        simp [hT, h]
      rw [this]
      exact isCompact_empty
  obtain ⟨Θ₂, hΘ₂, h₂⟩ := exists_supportedFamily_near hM hM' hedge hside hTc
    (fun i t ht => ht.2.1)
    (fun i t ht => by
      have h1 : ∀ᶠ t' in 𝓝 t, t' < 2 * a i ∨ 1 - 2 * a i < t' := by
        rcases ht.2.2 with h | h
        · exact (gt_mem_nhds (show t < 2 * a i by linarith [ha i])).mono fun _ => Or.inl
        · exact (lt_mem_nhds (show 1 - 2 * a i < t by linarith [ha i])).mono fun _ => Or.inr
      exact h1.mono (hag i ht.1))
    hO
    (fun i t ht => by
      refine (hMO i (t, 0) ⟨ht, le_rfl, zero_le_one⟩).imp (fun h => h.1) fun h => ⟨h.1, ht, ?_⟩
      rcases h.2 with h | h
      · exact Or.inl (by rw [show t = 0 from h]; exact (ha i).le)
      · exact Or.inr (by rw [show t = 1 from h]; linarith [ha i]))
  -- the thin surfaces
  have hd : ∀ i, ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ (∀ t, d (t + P i) = d t) ∧
      (∀ t, d t ∈ Ioc (0 : ℝ) 1) ∧ (P i = 0 → ∀ t, t = 0 ∨ t = 1 → ∀ᶠ t' in 𝓝 t, d t' = 1) ∧
      ∀ x ∈ square, Θ₂ 1 (M i (x.1, x.2 * d x.1)) = M' i (x.1, x.2 * d x.1) := fun i => by
    have h1 : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1) ×ˢ 𝓝 (0 : ℝ), Θ₂ 1 (M i p) = M' i p := by
      have := (h₂ i).filter_mono (nhdsSet_mono subset_union_left)
      rwa [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at this
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 hpb
    have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 (min (η / 2) 1), Θ₂ 1 (M i (t, s)) = M' i (t, s) :=
      fun t ht s hs => hp (subset_of_mem_nhdsSet hpa ht) (h2 (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_left (η / 2) 1]))
    have h4 : 0 < min (η / 2) 1 := lt_min (half_pos hη) one_pos
    by_cases h : P i = 0
    · obtain ⟨d, hd, hd01, hd1, hdη⟩ := exists_width (ha i) h4 (min_le_right _ _)
      refine ⟨d, hd, fun t => by rw [h, add_zero], hd01, fun _ t ht => ?_, fun x hx => ?_⟩
      · rcases ht with rfl | rfl
        · exact (gt_mem_nhds (half_pos (ha i))).mono fun t ht => hd1 t (Or.inl ht.le)
        · exact (lt_mem_nhds (show 1 - a i / 2 < 1 by linarith [ha i])).mono
            fun t ht => hd1 t (Or.inr ht.le)
      · by_cases h5 : x.1 ≤ a i ∨ 1 - a i ≤ x.1
        · exact subset_of_mem_nhdsSet (h₂ i) (Or.inr ⟨⟨h, hx.1, h5⟩,
            mul_nonneg hx.2.1 (hd01 _).1.le, mul_le_one₀ hx.2.2 (hd01 _).1.le (hd01 _).2⟩)
        · rw [not_or, not_le, not_le] at h5
          refine h3 _ hx.1 _ ⟨mul_nonneg hx.2.1 (hd01 _).1.le, ?_⟩
          rw [hdη _ ⟨h5.1.le, h5.2.le⟩]
          exact mul_le_of_le_one_left h4.le hx.2.2
    · exact ⟨fun _ => min (η / 2) 1, contDiff_const, fun _ => rfl,
        fun _ => ⟨h4, min_le_right _ _⟩, fun h' => absurd h' h, fun x hx =>
        h3 _ hx.1 _ ⟨mul_nonneg hx.2.1 h4.le, mul_le_of_le_one_left h4.le hx.2.2⟩⟩
  choose d hdc hdP hd01 hd1 hdΘ using hd
  have hin : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, M i (t, s) ∈ O ∧ M' i (t, s) ∈ O) ∨
      ∀ᶠ t' in 𝓝 t, d i t' = 1 := fun i t ht => by
    by_cases h : P i = 0 ∧ (t = 0 ∨ t = 1)
    · exact Or.inr (hd1 i h.1 t h.2)
    · exact Or.inl fun s hs => (hMO i (t, s) ⟨ht, hs⟩).resolve_right h
  obtain ⟨Θ₁, hΘ₁, h₁⟩ := hM.exists_supportedFamily_thin hdc hdP hd01 hO
    fun i t ht => (hin i t ht).imp (fun h s hs => (h s hs).1) id
  obtain ⟨Θ₃, hΘ₃, h₃⟩ := hM'.exists_supportedFamily_thin hdc hdP hd01 hO
    fun i t ht => (hin i t ht).imp (fun h s hs => (h s hs).2) id
  obtain ⟨Θ₄, hΘ₄, h₄⟩ := hΘ₃.exists_inverse
  refine ⟨_, hΘ₄.comp (hΘ₂.comp hΘ₁), fun i x hx => ?_⟩
  rw [h₁ i x hx, hdΘ i x hx, ← h₃ i x hx, (h₄ 1 _).1]

end IsSheets

end ComparisonTheorems.RibbonTangleFunctor

end
