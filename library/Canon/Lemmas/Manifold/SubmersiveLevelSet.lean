/-
Zero sets of submersions between finite-dimensional spaces are smooth manifolds.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic

/-!
# Zero sets of submersions

`Canon.Lemmas.Manifold.RegularLevelSet` treats one real equation; here several are allowed.  Let
`G : E → F` be smooth, with surjective derivative on its zero set `S`, and `dim E = n + dim F`.
Then the restrictions to `S` of suitable linear maps `E → ℝⁿ` are the charts of a smooth atlas.

## Main statements

* `Manifold.IsSubmersiveLevelSet.chartedSpace`, `Manifold.IsSubmersiveLevelSet.isManifold`: the
  smooth structure of `S`.
* `Manifold.IsSubmersiveLevelSet.contMDiff_val`,
  `Manifold.IsSubmersiveLevelSet.injective_mfderiv_val`: the inclusion is a smooth immersion.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The set `S` is a submersive level set of the map `G` into a vector space: it is the zero set of
`G`, the map `G` is smooth, and its derivative is surjective at every point of `S`. -/
structure IsSubmersiveLevelSet (S : Set E) (G : E → F) : Prop where
  /-- `S` is the zero set of `G`. -/
  mem_iff : ∀ q, q ∈ S ↔ G q = 0
  /-- `G` is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The derivative of `G` is surjective on `S`. -/
  surjective_fderiv : ∀ q ∈ S, Function.Surjective (fderiv ℝ G q)

/-- A slice chart at the point `p` of the set `S`, for the function `G`: a homeomorphism `Φ`
between an open neighbourhood of `p` in the ambient space and an open subset of `ℝⁿ × F`, of the
form `q ↦ (π q, G q)` for a continuous linear map `π`, with smooth inverse. -/
structure LevelData (S : Set E) (G : E → F) (n : ℕ) (p : S) where
  /-- The homeomorphism `q ↦ (π q, G q)`. -/
  toFlat : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × F)
  /-- The linear map `π`. -/
  proj : E →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The point `p` lies in the domain. -/
  mem_source : (p : E) ∈ toFlat.source
  /-- The homeomorphism is `q ↦ (π q, G q)` on its domain. -/
  apply_eq : ∀ q ∈ toFlat.source, toFlat q = (proj q, G q)
  /-- The inverse is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ toFlat.symm toFlat.target

namespace LevelData

variable {S : Set E} {G : E → F} {n : ℕ} {p : S}

/-- The inverse of a slice chart maps the slice `ℝⁿ × {0}` into the zero set of `G`. -/
theorem apply_symm_zero (d : LevelData S G n p) {u : EuclideanSpace ℝ (Fin n)}
    (hu : (u, (0 : F)) ∈ d.toFlat.target) :
    d.proj (d.toFlat.symm (u, 0)) = u ∧ G (d.toFlat.symm (u, 0)) = 0 := by
  have h1 := d.apply_eq _ (d.toFlat.map_target hu)
  rw [d.toFlat.right_inv hu] at h1
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

open Classical in
/-- The inverse of the chart given by a slice chart: `u ↦ Φ⁻¹ (u, 0)` where this is defined, and
the point `p` elsewhere. -/
def chartInv (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p)
    (u : EuclideanSpace ℝ (Fin n)) : S :=
  if hu : (u, (0 : F)) ∈ d.toFlat.target then
    ⟨d.toFlat.symm (u, 0), (hS _).2 (d.apply_symm_zero hu).2⟩ else p

/-- The inverse of the chart is `u ↦ Φ⁻¹ (u, 0)`. -/
theorem chartInv_val (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : (u, (0 : F)) ∈ d.toFlat.target) :
    (d.chartInv hS u : E) = d.toFlat.symm (u, 0) := by
  rw [chartInv, dif_pos hu]

/-- The chart of the zero set `S` of `G` given by a slice chart of the ambient space: the
restriction of the linear map `π`, with inverse `u ↦ Φ⁻¹ (u, 0)`. -/
def chart (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p) :
    OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)) where
  toFun z := d.proj z
  invFun := d.chartInv hS
  source := {z | (z : E) ∈ d.toFlat.source}
  target := {u | (u, (0 : F)) ∈ d.toFlat.target}
  map_source' z hz := by
    have h1 := d.apply_eq _ hz
    rw [(hS _).1 z.2] at h1
    show (d.proj z, (0 : F)) ∈ d.toFlat.target
    rw [← h1]
    exact d.toFlat.map_source hz
  map_target' u hu := by
    show (d.chartInv hS u : E) ∈ d.toFlat.source
    rw [d.chartInv_val hS hu]
    exact d.toFlat.map_target hu
  left_inv' z hz := by
    have h1 := d.apply_eq _ hz
    rw [(hS _).1 z.2] at h1
    have h2 : (d.proj z, (0 : F)) ∈ d.toFlat.target := by
      rw [← h1]
      exact d.toFlat.map_source hz
    apply Subtype.ext
    rw [d.chartInv_val hS h2, ← h1]
    exact d.toFlat.left_inv hz
  right_inv' u hu := by
    show d.proj (d.chartInv hS u : E) = u
    rw [d.chartInv_val hS hu]
    exact (d.apply_symm_zero hu).1
  open_source := d.toFlat.open_source.preimage continuous_subtype_val
  open_target := d.toFlat.open_target.preimage (by fun_prop)
  continuousOn_toFun := (d.proj.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) => d.toFlat.symm (u, (0 : F)))
        {u | (u, (0 : F)) ∈ d.toFlat.target} :=
      d.toFlat.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) (fun u hu => hu)
    exact h1.congr fun u hu => d.chartInv_val hS hu

/-- The inverse of the chart is `u ↦ Φ⁻¹ (u, 0)`. -/
theorem chart_symm_apply (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (d.chart hS).target) :
    (((d.chart hS).symm u : S) : E) = d.toFlat.symm (u, 0) :=
  d.chartInv_val hS hu

/-- The point `p` lies in the domain of the chart at `p`. -/
theorem mem_chart_source (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p) :
    p ∈ (d.chart hS).source := d.mem_source

/-- The inverse of the chart, followed by the inclusion into the ambient space, is smooth. -/
theorem contDiffOn_chart_symm (hS : ∀ q, q ∈ S ↔ G q = 0) (d : LevelData S G n p) :
    ContDiffOn ℝ ∞ (fun u => (((d.chart hS).symm u : S) : E)) (d.chart hS).target := by
  have h1 : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => d.toFlat.symm (u, (0 : F)))
      (d.chart hS).target :=
    d.contDiffOn_symm.comp (contDiff_prodMk_left (0 : F)).contDiffOn (fun u hu => hu)
  exact h1.congr fun u hu => d.chart_symm_apply hS hu

end LevelData

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {S : Set E} {G : E → F} {n : ℕ}

/-- Every point of a submersive level set has a slice chart. -/
theorem IsSubmersiveLevelSet.nonempty_sliceData (h : IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = n + finrank ℝ F) (p : S) : Nonempty (LevelData S G n p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective hE (h.surjective_fderiv p p.2)
  set f : E → EuclideanSpace ℝ (Fin n) × F := fun q => (π q, G q) with hf
  have hfc : ContDiff ℝ ∞ f := π.contDiff.prodMk h.contDiff
  have hGd : ∀ q, HasFDerivAt G (fderiv ℝ G q) q := fun q =>
    ((h.contDiff.differentiable (by simp)) q).hasFDerivAt
  have hfd : ∀ q, HasFDerivAt f (π.prod (fderiv ℝ G q)) q := fun q =>
    π.hasFDerivAt.prodMk (hGd q)
  have hfp : HasFDerivAt f (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) p := by
    rw [hT]
    exact hfd p
  set Φ₀ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × F) :=
    ContDiffAt.toOpenPartialHomeomorph f hfc.contDiffAt hfp (by simp) with hΦ₀
  have hΦ₀f : ∀ q, Φ₀ q = f q := fun q =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe hfc.contDiffAt hfp (by simp)) q
  set U : Set E := fderiv ℝ f ⁻¹' Set.range
    (ContinuousLinearEquiv.toContinuousLinearMap :
      (E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F) → E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) with hU
  have hUo : IsOpen U :=
    ContinuousLinearEquiv.isOpen.preimage (hfc.continuous_fderiv (by simp))
  have hpU : (p : E) ∈ U := ⟨T, hfp.fderiv.symm⟩
  set Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × F) := Φ₀.restrOpen U hUo with hΦ
  have hsrc : Φ.source = Φ₀.source ∩ U := Φ₀.restrOpen_source U hUo
  refine ⟨⟨Φ, π, ?_, fun q _ => hΦ₀f q, ?_⟩⟩
  · rw [hsrc]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hfc.contDiffAt hfp (by simp), hpU⟩
  · intro a ha
    have h1 : Φ.symm a ∈ Φ.source := Φ.map_target ha
    rw [hsrc] at h1
    obtain ⟨A, hA⟩ := h1.2
    have h2 : HasFDerivAt Φ (A : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) (Φ.symm a) := by
      have h3 : HasFDerivAt f (fderiv ℝ f (Φ.symm a)) (Φ.symm a) :=
        (hfd (Φ.symm a)).differentiableAt.hasFDerivAt
      rw [← hA] at h3
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    have h4 : ContDiffAt ℝ ∞ Φ (Φ.symm a) :=
      hfc.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    exact (Φ.contDiffAt_symm ha h2 h4).contDiffWithinAt

/-- The atlas of slice charts on a submersive level set of a map from a space of dimension
`n + dim F` to `F`: it makes the level set a manifold modelled on `ℝⁿ`. -/
@[reducible]
def IsSubmersiveLevelSet.chartedSpace (h : IsSubmersiveLevelSet S G) (hE : finrank ℝ E = n + finrank ℝ F) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) S where
  atlas := {c | ∃ (p : S) (d : LevelData S G n p), c = d.chart h.mem_iff}
  chartAt p := (Classical.choice (h.nonempty_sliceData hE p)).chart h.mem_iff
  mem_chart_source p := (Classical.choice (h.nonempty_sliceData hE p)).mem_chart_source h.mem_iff
  chart_mem_atlas p := ⟨p, _, rfl⟩

/-- The atlas of slice charts of a submersive level set is smooth. -/
theorem IsSubmersiveLevelSet.isManifold (h : IsSubmersiveLevelSet S G) (hE : finrank ℝ E = n + finrank ℝ F) :
    letI := h.chartedSpace hE
    IsManifold (𝓡 n) ∞ S := by
  let _ := h.chartedSpace hE
  refine isManifold_of_contDiffOn (𝓡 n) ∞ S ?_
  rintro e e' ⟨p, d, rfl⟩ ⟨p', d', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have h1 : ContDiffOn ℝ ∞ (fun u => d'.proj (((d.chart h.mem_iff).symm u : S) : E))
      (d.chart h.mem_iff).target :=
    d'.proj.contDiff.comp_contDiffOn (d.contDiffOn_chart_symm h.mem_iff)
  refine (h1.mono ?_).congr fun u _ => rfl
  intro u hu
  exact hu.1

/-- The inclusion of a submersive level set into the ambient space is smooth. -/
theorem IsSubmersiveLevelSet.contMDiff_val (h : IsSubmersiveLevelSet S G) (hE : finrank ℝ E = n + finrank ℝ F) :
    letI := h.chartedSpace hE
    ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (Subtype.val : S → E) := by
  let _ := h.chartedSpace hE
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  set d := Classical.choice (h.nonempty_sliceData hE x) with hd
  have hx : d.chart h.mem_iff x ∈ (d.chart h.mem_iff).target :=
    (d.chart h.mem_iff).map_source (d.mem_chart_source h.mem_iff)
  have h1 : ContDiffAt ℝ ∞ (fun u => (((d.chart h.mem_iff).symm u : S) : E))
      (d.chart h.mem_iff x) :=
    (d.contDiffOn_chart_symm h.mem_iff).contDiffAt
      ((d.chart h.mem_iff).open_target.mem_nhds hx)
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe, range_id,
    contDiffWithinAt_univ, modelWithCornersSelf_coe]
  exact h1

/-- The differential of the inclusion of a submersive level set is injective at every point. -/
theorem IsSubmersiveLevelSet.injective_mfderiv_val (h : IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = n + finrank ℝ F) (x : S) :
    letI := h.chartedSpace hE
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x) := by
  let _ := h.chartedSpace hE
  have hm : IsManifold (𝓡 n) ∞ S := h.isManifold hE
  have hm1 : IsManifold (𝓡 n) 1 S := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set d := Classical.choice (h.nonempty_sliceData hE x) with hd
  have hval : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x :=
    ((h.contMDiff_val hE) x).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) d.proj (x : E) :=
    d.proj.hasMFDerivAt.mdifferentiableAt
  have hcomp : mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x =
      (d.proj : E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x) := by
    have h1 : (chartAt (EuclideanSpace ℝ (Fin n)) x : S → EuclideanSpace ℝ (Fin n)) =
        d.proj ∘ Subtype.val := rfl
    rw [h1, mfderiv_comp x hproj hval, d.proj.hasMFDerivAt.mfderiv]
    rfl
  have hker := (mdifferentiable_chart (I := 𝓡 n) x).ker_mfderiv_eq_bot
    (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  intro v w hvw
  refine LinearMap.ker_eq_bot.1 hker ?_
  rw [hcomp]
  show d.proj (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x v) =
    d.proj (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x w)
  rw [hvw]

end Manifold
