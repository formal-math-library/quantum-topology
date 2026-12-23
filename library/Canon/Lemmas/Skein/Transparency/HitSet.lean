/-
The finitely many points at which a moving curve crosses a fixed curve transversally.
-/
import Canon.Lemmas.Analysis.NormalBand
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The hit set of a moving curve and a fixed curve

Let `H : ℝ × ℝ → M` be a moving closed curve of a three-dimensional manifold, the first variable
running along the curve with period `1` and the second one being time, and let `c : ℝ → M` be a
closed curve of period `1`.  They are transverse at a meeting `H q = c s` when the images of the
two differentials span the tangent space, equivalently when the joint differential
`(a, b) ↦ dH a - dc b` is injective.  Then meetings are isolated, so the moving curve meets the
fixed one finitely often in any compact range of times, once the periods are divided out.

## Main results

* `Skein.Transparency.injective_coprod_neg_of_sup_range_eq_top`: transversality in dimension
  three makes the joint differential injective.
* `Skein.Transparency.eventually_eq_of_isolated_meeting`: a transverse meeting is isolated.
* `Skein.Transparency.finite_meetings`: transverse meetings in a compact set are finite.
* `Skein.Transparency.finite_hits`: the hit set in one period and a compact range of times is
  finite.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If two linear maps from a plane and from a line into a three-dimensional space have images
which together span it, then their joint map `(a, b) ↦ A a - B b` is injective. -/
theorem injective_coprod_neg_of_sup_range_eq_top (hE : Module.finrank ℝ E = 3)
    (A : ℝ × ℝ →L[ℝ] E) (B : ℝ →L[ℝ] E)
    (h : LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] E) ⊔ LinearMap.range (B : ℝ →ₗ[ℝ] E) = ⊤) :
    Function.Injective (A.coprod (-B)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hE]; norm_num)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [hE]
  have hsurj : Function.Surjective (A.coprod (-B)) := by
    intro v
    obtain ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, hxy⟩ :=
      Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : v ∈ _)
    exact ⟨(a, -b), by simpa using hxy⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (A.coprod (-B) : (ℝ × ℝ) × ℝ →ₗ[ℝ] E))).2 hsurj

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I ∞ M] in
/-- A smooth map of a normed space, read in the chart at the image of a point, has the
differential of the map as its strict derivative at that point. -/
theorem hasStrictFDerivAt_extChartAt_comp {f : F → M} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (x : F) :
    HasStrictFDerivAt (extChartAt I (f x) ∘ f)
      (mfderiv 𝓘(ℝ, F) I f x : F →L[ℝ] E) x := by
  have hsm : ContDiffAt ℝ ∞ (extChartAt I (f x) ∘ f) x := by
    have h := (contMDiffAt_iff.1 (hf x)).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, id] at h
    exact h
  have hd := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id] at hd
  exact hsm.hasStrictFDerivAt' (hasFDerivWithinAt_univ.1 hd) (by simp)

omit [IsManifold I ∞ M] in
/-- A meeting at which the joint differential is injective is the only meeting near it. -/
theorem eventually_eq_of_isolated_meeting {G : ℝ × ℝ → M} {c : ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    {q₀ : ℝ × ℝ} {s₀ : ℝ} (h₀ : G q₀ = c s₀)
    (hinj : Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I G q₀ : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c s₀ : ℝ →L[ℝ] E)))) :
    ∀ᶠ p in 𝓝 (q₀, s₀), G p.1 = c p.2 → p = (q₀, s₀) := by
  set φ := extChartAt I (G q₀) with hφ
  let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I G q₀
  let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c s₀
  have hA : HasStrictFDerivAt (φ ∘ G) A q₀ := hasStrictFDerivAt_extChartAt_comp hG q₀
  have hB : HasStrictFDerivAt (φ ∘ c) B s₀ := by
    have h := hasStrictFDerivAt_extChartAt_comp hc s₀
    rwa [← h₀] at h
  have hg : HasStrictFDerivAt (fun p : (ℝ × ℝ) × ℝ => (φ ∘ G) p.1 - (φ ∘ c) p.2)
      (A.coprod (-B)) (q₀, s₀) := by
    have h1 : HasStrictFDerivAt (fun p : (ℝ × ℝ) × ℝ => (φ ∘ G) p.1 - (φ ∘ c) p.2)
        (A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
          B.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) (q₀, s₀) :=
      (hA.comp (q₀, s₀) hasStrictFDerivAt_fst).sub (hB.comp (q₀, s₀) hasStrictFDerivAt_snd)
    refine h1.congr_fderiv ?_
    ext <;> simp
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hg hinj
  filter_upwards [hU] with p hp hpm
  refine hUinj hp (mem_of_mem_nhds hU) ?_
  simp [Function.comp_apply, hpm, h₀]

omit [IsManifold I ∞ M] in
/-- The meetings in a compact set of parameters at which the joint differential is injective are
finitely many. -/
theorem finite_meetings [T2Space M] {G : ℝ × ℝ → M} {c : ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hinj : ∀ p ∈ K, G p.1 = c p.2 → Function.Injective
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I G p.1 : ℝ × ℝ →L[ℝ] E).coprod
        (-(mfderiv 𝓘(ℝ, ℝ) I c p.2 : ℝ →L[ℝ] E)))) :
    {p ∈ K | G p.1 = c p.2}.Finite := by
  have hclosed : IsClosed {p : (ℝ × ℝ) × ℝ | G p.1 = c p.2} :=
    isClosed_eq (hG.continuous.comp continuous_fst) (hc.continuous.comp continuous_snd)
  refine (hK.inter_right hclosed).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  rintro ⟨q, s⟩ ⟨hp, hm⟩
  rw [← disjoint_iff, disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨_, eventually_eq_of_isolated_meeting hG hc hm (hinj (q, s) hp hm), ?_⟩
  rintro p ⟨hp1, hp2⟩ ⟨-, hpm⟩
  exact hp2 (hp1 hpm)

omit [IsManifold I ∞ M] in
/-- **The hit set is finite.**  Let `G` be a moving curve and `c` a curve of period `1`, transverse
at every meeting with time in `[a, b]`.  Then there are finitely many parameters
`q ∈ [0, 1) × [a, b]` with `G q` on the curve `c`. -/
theorem finite_hits [T2Space M] (hE : Module.finrank ℝ E = 3) {G : ℝ × ℝ → M} {c : ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hper : Function.Periodic c 1) {a b : ℝ}
    (htr : ∀ θ : ℝ, ∀ u ∈ Icc a b, ∀ s : ℝ, G (θ, u) = c s →
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (θ, u) : ℝ × ℝ →L[ℝ] E).toLinearMap ⊔
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ) I c s : ℝ →L[ℝ] E).toLinearMap = ⊤) :
    (Ico (0 : ℝ) 1 ×ˢ Icc a b ∩ G ⁻¹' range c).Finite := by
  have hfin := finite_meetings hG hc
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := a) (b := b))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))) fun p hp hm =>
      injective_coprod_neg_of_sup_range_eq_top hE _ _ (htr p.1.1 p.1.2 hp.1.2 p.2 hm)
  refine (hfin.image Prod.fst).subset ?_
  rintro q ⟨⟨hθ, hu⟩, s, hs⟩
  obtain ⟨t, ht, hst⟩ := hper.exists_mem_Ico₀ one_pos s
  exact ⟨(q, t), ⟨⟨⟨Ico_subset_Icc_self hθ, hu⟩, Ico_subset_Icc_self ht⟩,
    hs.symm.trans hst⟩, rfl⟩

end Skein.Transparency
