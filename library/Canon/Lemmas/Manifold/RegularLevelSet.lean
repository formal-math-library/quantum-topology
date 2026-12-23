/-
Regular level sets of real functions on a finite-dimensional space are smooth manifolds.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regular level sets are smooth manifolds

Let `G : E → ℝ` be a smooth function on a real vector space of dimension `n + 1` and let `S` be
its zero set.  If the derivative of `G` vanishes nowhere on `S`, then `S` is a smooth manifold of
dimension `n`, modelled on `EuclideanSpace ℝ (Fin n)`.

The charts are slice charts.  Near a point `p` of `S` choose a linear map `π : E → ℝⁿ` which
together with the derivative of `G` at `p` is an isomorphism `E ≃ ℝⁿ × ℝ`.  By the inverse
function theorem `q ↦ (π q, G q)` is a diffeomorphism `Φ` from a neighbourhood of `p` onto an
open subset of `ℝⁿ × ℝ`, which carries `S` to the slice `ℝⁿ × {0}`.  The chart of `S` is the
restriction of `π`, with inverse `u ↦ Φ⁻¹ (u, 0)`.

## Main definitions and statements

* `Manifold.IsRegularLevelSet S G`: the set `S` is the zero set of the smooth function `G`, whose
  derivative does not vanish on `S`.
* `Manifold.SliceData S G n p`: a slice chart of the ambient space at the point `p` of `S`.
* `Manifold.IsRegularLevelSet.chartedSpace`: the atlas of all slice charts.
* `Manifold.IsRegularLevelSet.isManifold`: it is a smooth atlas.
* `Manifold.IsRegularLevelSet.contMDiff_val`: the inclusion of `S` is smooth.
* `Manifold.IsRegularLevelSet.injective_mfderiv_val`,
  `Manifold.IsRegularLevelSet.fderiv_mfderiv_val`: its differential is injective, with range in
  the kernel of the derivative of `G`.
* `Manifold.IsRegularLevelSet.contMDiff_of_comp_val`: a map into `S` is smooth as soon as it is
  smooth as a map into the ambient space.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `S` is a regular level set of the real function `G`: it is the zero set of `G`, the
function `G` is smooth, and its derivative is not zero at any point of `S`. -/
structure IsRegularLevelSet (S : Set E) (G : E → ℝ) : Prop where
  /-- `S` is the zero set of `G`. -/
  mem_iff : ∀ q, q ∈ S ↔ G q = 0
  /-- `G` is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The derivative of `G` does not vanish on `S`. -/
  fderiv_ne_zero : ∀ q ∈ S, fderiv ℝ G q ≠ 0

/-- A slice chart at the point `p` of the set `S`, for the function `G`: a homeomorphism `Φ`
between an open neighbourhood of `p` in the ambient space and an open subset of `ℝⁿ × ℝ`, of the
form `q ↦ (π q, G q)` for a continuous linear map `π`, with smooth inverse. -/
structure SliceData (S : Set E) (G : E → ℝ) (n : ℕ) (p : S) where
  /-- The homeomorphism `q ↦ (π q, G q)`. -/
  toFlat : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ)
  /-- The linear map `π`. -/
  proj : E →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The point `p` lies in the domain. -/
  mem_source : (p : E) ∈ toFlat.source
  /-- The homeomorphism is `q ↦ (π q, G q)` on its domain. -/
  apply_eq : ∀ q ∈ toFlat.source, toFlat q = (proj q, G q)
  /-- The inverse is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ toFlat.symm toFlat.target

namespace SliceData

variable {S : Set E} {G : E → ℝ} {n : ℕ} {p : S}

/-- The inverse of a slice chart maps the slice `ℝⁿ × {0}` into the zero set of `G`. -/
theorem apply_symm_zero (d : SliceData S G n p) {u : EuclideanSpace ℝ (Fin n)}
    (hu : (u, (0 : ℝ)) ∈ d.toFlat.target) :
    d.proj (d.toFlat.symm (u, 0)) = u ∧ G (d.toFlat.symm (u, 0)) = 0 := by
  have h1 := d.apply_eq _ (d.toFlat.map_target hu)
  rw [d.toFlat.right_inv hu] at h1
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

open Classical in
/-- The inverse of the chart given by a slice chart: `u ↦ Φ⁻¹ (u, 0)` where this is defined, and
the point `p` elsewhere. -/
def chartInv (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p)
    (u : EuclideanSpace ℝ (Fin n)) : S :=
  if hu : (u, (0 : ℝ)) ∈ d.toFlat.target then
    ⟨d.toFlat.symm (u, 0), (hS _).2 (d.apply_symm_zero hu).2⟩ else p

/-- The inverse of the chart is `u ↦ Φ⁻¹ (u, 0)`. -/
theorem chartInv_val (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : (u, (0 : ℝ)) ∈ d.toFlat.target) :
    (d.chartInv hS u : E) = d.toFlat.symm (u, 0) := by
  rw [chartInv, dif_pos hu]

/-- The chart of the zero set `S` of `G` given by a slice chart of the ambient space: the
restriction of the linear map `π`, with inverse `u ↦ Φ⁻¹ (u, 0)`. -/
def chart (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p) :
    OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)) where
  toFun z := d.proj z
  invFun := d.chartInv hS
  source := {z | (z : E) ∈ d.toFlat.source}
  target := {u | (u, (0 : ℝ)) ∈ d.toFlat.target}
  map_source' z hz := by
    have h1 := d.apply_eq _ hz
    rw [(hS _).1 z.2] at h1
    show (d.proj z, (0 : ℝ)) ∈ d.toFlat.target
    rw [← h1]
    exact d.toFlat.map_source hz
  map_target' u hu := by
    show (d.chartInv hS u : E) ∈ d.toFlat.source
    rw [d.chartInv_val hS hu]
    exact d.toFlat.map_target hu
  left_inv' z hz := by
    have h1 := d.apply_eq _ hz
    rw [(hS _).1 z.2] at h1
    have h2 : (d.proj z, (0 : ℝ)) ∈ d.toFlat.target := by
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
    have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) => d.toFlat.symm (u, (0 : ℝ)))
        {u | (u, (0 : ℝ)) ∈ d.toFlat.target} :=
      d.toFlat.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) (fun u hu => hu)
    exact h1.congr fun u hu => d.chartInv_val hS hu

/-- The chart is the restriction of the linear map `π`. -/
theorem chart_apply (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p) (z : S) :
    d.chart hS z = d.proj z := rfl

/-- The inverse of the chart is `u ↦ Φ⁻¹ (u, 0)`. -/
theorem chart_symm_apply (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (d.chart hS).target) :
    (((d.chart hS).symm u : S) : E) = d.toFlat.symm (u, 0) :=
  d.chartInv_val hS hu

/-- The point `p` lies in the domain of the chart at `p`. -/
theorem mem_chart_source (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p) :
    p ∈ (d.chart hS).source := d.mem_source

/-- The inverse of the chart, followed by the inclusion into the ambient space, is smooth. -/
theorem contDiffOn_chart_symm (hS : ∀ q, q ∈ S ↔ G q = 0) (d : SliceData S G n p) :
    ContDiffOn ℝ ∞ (fun u => (((d.chart hS).symm u : S) : E)) (d.chart hS).target := by
  have h1 : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => d.toFlat.symm (u, (0 : ℝ)))
      (d.chart hS).target :=
    d.contDiffOn_symm.comp (contDiff_prodMk_left (0 : ℝ)).contDiffOn (fun u hu => hu)
  exact h1.congr fun u hu => d.chart_symm_apply hS hu

end SliceData

variable [FiniteDimensional ℝ E] {S : Set E} {G : E → ℝ} {n : ℕ}

/-- A linear functional `G'` which is not zero on a space of dimension `n + 1` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × ℝ`. -/
theorem exists_continuousLinearEquiv_prod (hE : finrank ℝ E = n + 1) {G' : E →L[ℝ] ℝ}
    (hG' : G' ≠ 0) :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) = π.prod G' := by
  have h0 : (G' : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => hG' (ContinuousLinearMap.coe_injective h)
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] ℝ) with hK
  have hKn : finrank ℝ K = n := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    have h2 : finrank ℝ K + 1 = n + 1 := h1.trans hE
    exact Nat.succ.inj h2
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ := π₀.prod (G' : E →ₗ[ℝ] ℝ)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := by
    rw [hE, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

/-- Every point of a regular level set has a slice chart. -/
theorem IsRegularLevelSet.nonempty_sliceData (h : IsRegularLevelSet S G)
    (hE : finrank ℝ E = n + 1) (p : S) : Nonempty (SliceData S G n p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod hE (h.fderiv_ne_zero p p.2)
  set f : E → EuclideanSpace ℝ (Fin n) × ℝ := fun q => (π q, G q) with hf
  have hfc : ContDiff ℝ ∞ f := π.contDiff.prodMk h.contDiff
  have hGd : ∀ q, HasFDerivAt G (fderiv ℝ G q) q := fun q =>
    ((h.contDiff.differentiable (by simp)) q).hasFDerivAt
  have hfd : ∀ q, HasFDerivAt f (π.prod (fderiv ℝ G q)) q := fun q =>
    π.hasFDerivAt.prodMk (hGd q)
  have hfp : HasFDerivAt f (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) p := by
    rw [hT]
    exact hfd p
  set Φ₀ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ) :=
    ContDiffAt.toOpenPartialHomeomorph f hfc.contDiffAt hfp (by simp) with hΦ₀
  have hΦ₀f : ∀ q, Φ₀ q = f q := fun q =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe hfc.contDiffAt hfp (by simp)) q
  set U : Set E := fderiv ℝ f ⁻¹' Set.range
    (ContinuousLinearEquiv.toContinuousLinearMap :
      (E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) → E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) with hU
  have hUo : IsOpen U :=
    ContinuousLinearEquiv.isOpen.preimage (hfc.continuous_fderiv (by simp))
  have hpU : (p : E) ∈ U := ⟨T, hfp.fderiv.symm⟩
  set Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n) × ℝ) := Φ₀.restrOpen U hUo with hΦ
  have hsrc : Φ.source = Φ₀.source ∩ U := Φ₀.restrOpen_source U hUo
  refine ⟨⟨Φ, π, ?_, fun q _ => hΦ₀f q, ?_⟩⟩
  · rw [hsrc]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hfc.contDiffAt hfp (by simp), hpU⟩
  · intro a ha
    have h1 : Φ.symm a ∈ Φ.source := Φ.map_target ha
    rw [hsrc] at h1
    obtain ⟨A, hA⟩ := h1.2
    have h2 : HasFDerivAt Φ (A : E →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) (Φ.symm a) := by
      have h3 : HasFDerivAt f (fderiv ℝ f (Φ.symm a)) (Φ.symm a) :=
        (hfd (Φ.symm a)).differentiableAt.hasFDerivAt
      rw [← hA] at h3
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    have h4 : ContDiffAt ℝ ∞ Φ (Φ.symm a) :=
      hfc.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    exact (Φ.contDiffAt_symm ha h2 h4).contDiffWithinAt

/-- The atlas of slice charts on a regular level set of a function on a space of dimension
`n + 1`: it makes the level set a manifold modelled on `ℝⁿ`. -/
@[reducible]
def IsRegularLevelSet.chartedSpace (h : IsRegularLevelSet S G) (hE : finrank ℝ E = n + 1) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) S where
  atlas := {c | ∃ (p : S) (d : SliceData S G n p), c = d.chart h.mem_iff}
  chartAt p := (Classical.choice (h.nonempty_sliceData hE p)).chart h.mem_iff
  mem_chart_source p := (Classical.choice (h.nonempty_sliceData hE p)).mem_chart_source h.mem_iff
  chart_mem_atlas p := ⟨p, _, rfl⟩

/-- The atlas of slice charts of a regular level set is smooth. -/
theorem IsRegularLevelSet.isManifold (h : IsRegularLevelSet S G) (hE : finrank ℝ E = n + 1) :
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

/-- The inclusion of a regular level set into the ambient space is smooth. -/
theorem IsRegularLevelSet.contMDiff_val (h : IsRegularLevelSet S G) (hE : finrank ℝ E = n + 1) :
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

/-- A map into a regular level set is smooth as soon as it is smooth as a map into the ambient
space. -/
theorem IsRegularLevelSet.contMDiff_of_comp_val (h : IsRegularLevelSet S G)
    (hE : finrank ℝ E = n + 1) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {k : WithTop ℕ∞} {f : M' → S}
    (hf : ContMDiff I' 𝓘(ℝ, E) k fun x => (f x : E)) :
    letI := h.chartedSpace hE
    ContMDiff I' (𝓡 n) k f := by
  let _ := h.chartedSpace hE
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(Topology.IsInducing.subtypeVal.continuous_iff.2 hf.continuous).continuousAt, ?_⟩
  set d := Classical.choice (h.nonempty_sliceData hE (f x)) with hd
  have h1 : ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k (fun y => d.proj (f y : E)) x :=
    d.proj.contMDiff.contMDiffAt.comp x (hf x)
  exact h1

/-- The differential of the inclusion of a regular level set is injective at every point. -/
theorem IsRegularLevelSet.injective_mfderiv_val (h : IsRegularLevelSet S G)
    (hE : finrank ℝ E = n + 1) (x : S) :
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

/-- The differential of the inclusion of a regular level set takes its values in the kernel of
the derivative of the function `G`. -/
theorem IsRegularLevelSet.fderiv_mfderiv_val (h : IsRegularLevelSet S G)
    (hE : finrank ℝ E = n + 1) (x : S) :
    letI := h.chartedSpace hE
    ∀ v, fderiv ℝ G x (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x v) = 0 := by
  let _ := h.chartedSpace hE
  intro v
  have hconst : (G ∘ (Subtype.val : S → E)) = fun _ => (0 : ℝ) :=
    funext fun z => (h.mem_iff _).1 z.2
  have hval : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (Subtype.val : S → E) x :=
    ((h.contMDiff_val hE) x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G (x : E) :=
    (h.contDiff.differentiable (by simp) _).mdifferentiableAt
  have h1 := mfderiv_comp x hG hval
  rw [hconst, mfderiv_const, mfderiv_eq_fderiv] at h1
  exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) h1).symm

end Manifold
