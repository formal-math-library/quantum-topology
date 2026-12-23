/-
The inverse of a smooth parametrisation of a manifold with boundary by a subset of a vector space.
-/
import Canon.Lemmas.Analysis.InverseWithin
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smooth parametrisations of manifolds by subsets of a vector space

Let `g` be a map from a vector space to a manifold `M`, possibly with boundary, which is smooth
on a subset `P` with unique derivatives, and let `h : M → P` be a continuous right inverse of
`g`.  If the differential of `g` within `P` is bijective at every point of `P`, then `h` is
smooth.  So a smooth parametrisation of `M` by `P` whose differential is invertible up to the
boundary of `P` is a diffeomorphism: a closed triangle minus its vertices onto a surface with
boundary, for instance.

## Main results

* `ContDiffOn.contDiffWithinAt_of_leftInverse`: the inverse of a smooth map between sets of a
  vector space is smooth within its set at a point where the derivative is invertible.
* `contMDiffAt_of_rightInverseOn_of_contMDiffOn`: a local inverse of the parametrisation is
  smooth at a point where the differential is bijective.
* `contMDiff_of_rightInverse_of_contMDiffOn`: the inverse of the parametrisation is smooth.
-/

open Set Filter Topology
open scoped Manifold ContDiff

section Within

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E] {f : E → F}
  {g : F → E} {s : Set E} {t : Set F}

/-- **The inverse of a smooth map is smooth within a set at a point where the derivative is
invertible.**  If `f` is `C^n` on a set `s` with unique derivatives, `1 ≤ n`, and `g` is
continuous on `t`, maps `t` into `s` and satisfies `f (g z) = z` on `t`, then `g` is `C^n` within
`t` at every point `y` of `t` such that the derivative of `f` within `s` at `g y` is
invertible. -/
theorem ContDiffOn.contDiffWithinAt_of_leftInverse {n : ℕ∞} (hf : ContDiffOn 𝕜 n f s)
    (hn : 1 ≤ n) (hs : UniqueDiffOn 𝕜 s) (hg : ContinuousOn g t) (hgt : MapsTo g t s)
    (hfg : ∀ z ∈ t, f (g z) = z) {y : F} (hy : y ∈ t)
    (hf' : ∃ e : E ≃L[𝕜] F, (e : E →L[𝕜] F) = fderivWithin 𝕜 f s (g y)) :
    ContDiffWithinAt 𝕜 n g t y := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hcont : ContinuousOn (fderivWithin 𝕜 f s) s := hf.continuousOn_fderivWithin hs hn'
  obtain ⟨U, hU, hUs⟩ := (continuousOn_iff'.1 hcont) _
    (ContinuousLinearEquiv.isOpen (𝕜 := 𝕜) (E := E) (F := F))
  obtain ⟨V, hV, hVt⟩ := (continuousOn_iff'.1 hg) U hU
  have hgyU : g y ∈ U := by
    have : g y ∈ fderivWithin 𝕜 f s ⁻¹' range ((↑) : (E ≃L[𝕜] F) → E →L[𝕜] F) ∩ s :=
      ⟨by obtain ⟨e, he⟩ := hf'; exact ⟨e, he⟩, hgt hy⟩
    rw [hUs] at this
    exact this.1
  have hyV : y ∈ V := by
    have : y ∈ g ⁻¹' U ∩ t := ⟨hgyU, hy⟩
    rw [hVt] at this
    exact this.1
  have hgt' : MapsTo g (t ∩ V) (s ∩ U) := by
    intro z hz
    have : z ∈ g ⁻¹' U ∩ t := by
      rw [hVt]
      exact ⟨hz.2, hz.1⟩
    exact ⟨hgt hz.1, this.1⟩
  have hinv : ∀ x ∈ s ∩ U, ∃ e : E ≃L[𝕜] F,
      HasFDerivWithinAt f (e : E →L[𝕜] F) (s ∩ U) x := by
    intro x hx
    have : x ∈ fderivWithin 𝕜 f s ⁻¹' range ((↑) : (E ≃L[𝕜] F) → E →L[𝕜] F) ∩ s := by
      rw [hUs]
      exact ⟨hx.2, hx.1⟩
    obtain ⟨e, he⟩ := this.1
    refine ⟨e, ?_⟩
    rw [he]
    exact ((hf.differentiableOn (one_pos.trans_le hn').ne' x hx.1).hasFDerivWithinAt).mono
      inter_subset_left
  have hmain : ContDiffOn 𝕜 n g (t ∩ V) :=
    (hf.mono inter_subset_left).of_leftInverse (hs.inter hU) hinv (hg.mono inter_subset_left)
      hgt' fun z hz => hfg z hz.1
  exact (contDiffWithinAt_inter (hV.mem_nhds hyV)).1 (hmain y ⟨hy, hyV⟩)

end Within

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- **A local inverse of a smooth parametrisation is smooth.**  Let `g : E' → M` be smooth on a
set `P` with unique derivatives, and let `h : M → E'` be continuous on a neighbourhood `W` of the
point `x₀`, with values in `P` and `g (h x) = x` there.  If the differential of `g` within `P`
at `h x₀` is bijective, then `h` is smooth at `x₀`.  The point `x₀` may be a boundary point of
`M`, and `h x₀` need not be an interior point of `P`. -/
theorem contMDiffAt_of_rightInverseOn_of_contMDiffOn {P : Set E'} (hP : UniqueDiffOn ℝ P)
    {g : E' → M} {h : M → E'} {W : Set M} {x₀ : M} (hW : W ∈ 𝓝 x₀)
    (hg : ContMDiffOn 𝓘(ℝ, E') I ∞ g P) (hh : ContinuousOn h W) (hhP : ∀ x ∈ W, h x ∈ P)
    (hgh : ∀ x ∈ W, g (h x) = x)
    (hbij : Function.Bijective (mfderivWithin 𝓘(ℝ, E') I g P (h x₀))) :
    ContMDiffAt I 𝓘(ℝ, E') ∞ h x₀ := by
  have hx₀W : x₀ ∈ W := mem_of_mem_nhds hW
  rw [contMDiffAt_iff]
  refine ⟨hh.continuousAt hW, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  set φ := extChartAt I x₀ with hφ
  obtain ⟨U, hU, hUP⟩ := (continuousOn_iff'.1 hg.continuousOn) φ.source (isOpen_extChartAt_source x₀)
  have hs : P ∩ g ⁻¹' φ.source = P ∩ U := by
    rw [inter_comm, hUP, inter_comm]
  have hcd : ContDiffOn ℝ ∞ (φ ∘ g) (P ∩ U) := by
    have h1 := (contMDiffOn_iff.1 hg).2 (h x₀) x₀
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, PartialEquiv.refl_target, univ_inter, preimage_id_eq, id_eq] at h1
    rw [← hs]
    exact h1
  have hpU : h x₀ ∈ U := by
    have : h x₀ ∈ g ⁻¹' φ.source ∩ P := ⟨by
      change g (h x₀) ∈ φ.source
      rw [hgh x₀ hx₀W]
      exact mem_extChartAt_source x₀, hhP x₀ hx₀W⟩
    rw [hUP] at this
    exact this.1
  have hx₀t : φ x₀ ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨mem_extChartAt_target x₀, by
      change φ.symm (φ x₀) ∈ W
      rwa [φ.left_inv (mem_extChartAt_source x₀)]⟩
  have hmain : ContDiffWithinAt ℝ ∞ (h ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W) (φ x₀) := by
    refine hcd.contDiffWithinAt_of_leftInverse (by simp) (hP.inter hU)
      (hh.comp ((continuousOn_extChartAt_symm x₀).mono inter_subset_left) fun z hz => hz.2) ?_ ?_
      hx₀t ?_
    · intro z hz
      rw [← hs]
      refine ⟨hhP _ hz.2, ?_⟩
      change g (h (φ.symm z)) ∈ φ.source
      rw [hgh _ hz.2]
      exact φ.map_target hz.1
    · intro z hz
      change φ (g (h (φ.symm z))) = z
      rw [hgh _ hz.2]
      exact φ.right_inv hz.1
    · have hx : (h ∘ φ.symm) (φ x₀) = h x₀ := by
        change h (φ.symm (φ x₀)) = h x₀
        rw [φ.left_inv (mem_extChartAt_source x₀)]
      rw [hx, fderivWithin_inter (hU.mem_nhds hpU)]
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, E') I g P (h x₀) :=
        (hg (h x₀) (hhP x₀ hx₀W)).mdifferentiableWithinAt (by simp)
      have hder : mfderivWithin 𝓘(ℝ, E') I g P (h x₀) =
          fderivWithin ℝ (extChartAt I (g (h x₀)) ∘ g) P (h x₀) := by
        rw [hmd.mfderivWithin]
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, Function.comp_id, preimage_id_eq, id_eq, modelWithCornersSelf_coe,
          range_id, inter_univ]
        rfl
      have hder' : fderivWithin ℝ (φ ∘ g) P (h x₀) = mfderivWithin 𝓘(ℝ, E') I g P (h x₀) := by
        rw [hder, hφ, hgh x₀ hx₀W]
      rw [hder']
      exact ⟨ContinuousLinearEquiv.ofBijective (mfderivWithin 𝓘(ℝ, E') I g P (h x₀))
        (LinearMap.ker_eq_bot_of_injective hbij.1)
        (LinearMap.range_eq_top_of_surjective _ hbij.2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact hmain.mono_of_mem_nhdsWithin (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hW)))

/-- **The inverse of a smooth parametrisation is smooth.**  Let `g : E' → M` be smooth on a set
`P` with unique derivatives, with bijective differential within `P` at every point of `P`, and
let `h : M → E'` be continuous with values in `P` and `g (h x) = x` for all `x`.  Then `h` is
smooth. -/
theorem contMDiff_of_rightInverse_of_contMDiffOn {P : Set E'} (hP : UniqueDiffOn ℝ P)
    {g : E' → M} {h : M → E'} (hg : ContMDiffOn 𝓘(ℝ, E') I ∞ g P) (hh : Continuous h)
    (hhP : ∀ x, h x ∈ P) (hgh : ∀ x, g (h x) = x)
    (hbij : ∀ p ∈ P, Function.Bijective (mfderivWithin 𝓘(ℝ, E') I g P p)) :
    ContMDiff I 𝓘(ℝ, E') ∞ h := fun x₀ =>
  contMDiffAt_of_rightInverseOn_of_contMDiffOn hP univ_mem hg hh.continuousOn (fun x _ => hhP x)
    (fun x _ => hgh x) (hbij _ (hhP x₀))
