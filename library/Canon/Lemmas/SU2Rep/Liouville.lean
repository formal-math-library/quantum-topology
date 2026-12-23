/-
Existence and uniqueness of the measure on the representation space of a surface group that has a
prescribed multiple of the symplectic density in every smooth parametrisation of irreducible
classes.
-/
import Canon.Lemmas.SU2Rep.ChartCompat
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.SU2Rep.TraceCharts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Liouville measure of the representation space of a surface group

Let `Γ` be a group with standard generators `a`, `b` of genus `g` and let `κ ≥ 0`.  This file
constructs a Borel measure on the representation space of `Γ` that vanishes outside the
irreducible locus and gives to every set of classes parametrised injectively by a smooth family
`ρ` of irreducible representations, with `6g - 6` parameters in a measurable set `W`, the integral
over `W` of `κ` times the symplectic density of `ρ`; and it shows that there is only one such
measure.

## Main definitions

* `SU2Rep.TraceChart Γ n`: a chart of the irreducible locus by `n` trace functions.
* `SU2Rep.atlasMeasure κ a b c`: the measure defined by a sequence `c` of charts.

## Main results

* `SU2Rep.IsStandardGenerators.exists_atlas`: countably many charts cover the irreducible locus.
* `SU2Rep.atlasMeasure_family`: the measure of a parametrised set of classes.
* `SU2Rep.eq_atlasMeasure`: uniqueness.
-/

open Matrix MeasureTheory Topology
open scoped ContDiff ENNReal

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

attribute [local instance] homTopology

/-! ### Trace functions and families of representations -/

/-- The trace functions are continuous on the representation space. -/
theorem continuous_repSpaceTrace (γ : Γ) : Continuous (RepSpace.trace γ) := by
  refine continuous_coinduced_dom.2 ?_
  have h : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ γ).1.trace).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_hom_apply γ)).matrix_trace
  exact h

/-- The value of a trace function at the class of a representation. -/
theorem repSpaceTrace_mk (γ : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.trace γ (RepSpace.mk ρ) = ((ρ γ).1.trace).re := rfl

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The class of a family of representations with smooth matrix entries depends continuously on
the parameter. -/
theorem continuousOn_mk_of_contDiffOn {V : Set E}
    {ρ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) :
    ContinuousOn (fun x => RepSpace.mk (ρ x)) V :=
  continuous_repSpaceMk.comp_continuousOn
    (continuousOn_of_entries fun γ p q => (hρ γ p q).continuousOn)

/-- The trace functions of a family of representations with smooth matrix entries are smooth. -/
theorem contDiffOn_re_trace {V : Set E} {ρ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) (γ : Γ) :
    ContDiffOn ℝ ∞ (fun x => ((ρ x γ).1.trace).re) V := by
  have e : (fun x => ((ρ x γ).1.trace).re) =
      fun x => Complex.reCLM ((ρ x γ).1 0 0 + (ρ x γ).1 1 1) := by
    funext x
    rw [Matrix.trace_fin_two]
    rfl
  rw [e]
  exact Complex.reCLM.contDiff.comp_contDiffOn ((hρ γ 0 0).add (hρ γ 1 1))

end Family

/-! ### Charts by trace functions -/

/-- A chart of the irreducible locus of the representation space of `Γ` by `n` trace functions:
an open subset `V` of `ℝⁿ`, a family `σ` of representations whose matrix entries are smooth on
`V` and which are irreducible for the parameters in `V`, and elements `γ j` of `Γ` whose trace
functions on `σ y` are the coordinates of `y`, such that the classes of the `σ y` for `y` in `V`
form an open subset of the representation space. -/
structure TraceChart (Γ : Type*) [Group Γ] (n : ℕ) where
  /-- The domain of the parameters. -/
  V : Set (EuclideanSpace ℝ (Fin n))
  /-- The family of representations. -/
  σ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ
  /-- The elements whose trace functions are the coordinates. -/
  γ : Fin n → Γ
  isOpen_V : IsOpen V
  contDiffOn : ∀ (δ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun y => (σ y δ).1 p q) V
  isIrreducible : ∀ y ∈ V, IsIrreducible (σ y)
  re_trace : ∀ y ∈ V, ∀ j, ((σ y (γ j)).1.trace).re = y j
  isOpen_image : IsOpen {x : RepSpace Γ | ∃ y ∈ V, x = RepSpace.mk (σ y)}

namespace TraceChart

variable {n : ℕ} (c : TraceChart Γ n)

/-- The set of the classes of the representations of the chart. -/
def image : Set (RepSpace Γ) := {x | ∃ y ∈ c.V, x = RepSpace.mk (c.σ y)}

/-- The coordinates of a class in the chart: the values of the trace functions. -/
noncomputable def coord (x : RepSpace Γ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => RepSpace.trace (c.γ j) x

/-- The class of the representation with parameter `y` in the domain of a trace chart lies in
the set of classes of the chart. -/
theorem mk_mem_image {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) :
    RepSpace.mk (c.σ y) ∈ c.image := ⟨y, hy, rfl⟩

/-- The coordinates of the class of `σ y` are `y`. -/
theorem coord_mk {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) :
    c.coord (RepSpace.mk (c.σ y)) = y :=
  PiLp.ext fun j => c.re_trace y hy j

/-- The coordinates are continuous. -/
theorem continuous_coord : Continuous c.coord :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_repSpaceTrace (c.γ j))

/-- The coordinates of a class of the chart lie in the domain. -/
theorem coord_mem {x : RepSpace Γ} (hx : x ∈ c.image) : c.coord x ∈ c.V := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [c.coord_mk hy]
  exact hy

/-- A class of the chart is the class of the representation with its coordinates. -/
theorem mk_coord {x : RepSpace Γ} (hx : x ∈ c.image) : RepSpace.mk (c.σ (c.coord x)) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [c.coord_mk hy]

/-- The classes of a chart are classes of irreducible representations. -/
theorem image_subset : c.image ⊆ irreducibleLocus Γ := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨c.σ y, rfl, c.isIrreducible y hy⟩

/-- The class of `σ y` determines `y`. -/
theorem injOn_mk : Set.InjOn (fun y => RepSpace.mk (c.σ y)) c.V := by
  intro y hy y' hy' h
  have h' := congrArg c.coord h
  rwa [c.coord_mk hy, c.coord_mk hy'] at h'

/-- The class of the representation of a chart depends continuously on the parameter. -/
theorem continuousOn_mk : ContinuousOn (fun y => RepSpace.mk (c.σ y)) c.V :=
  continuousOn_mk_of_contDiffOn c.contDiffOn

/-- The matrix entries of the family of a chart are differentiable on the domain. -/
theorem differentiableAt {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) (δ : Γ) (p q : Fin 2) :
    DifferentiableAt ℝ (fun y => (c.σ y δ).1 p q) y :=
  ((c.contDiffOn δ p q).contDiffAt (c.isOpen_V.mem_nhds hy)).differentiableAt (by simp)

/-- The coordinates of the classes of a family of representations with smooth matrix entries
are smooth. -/
theorem contDiffOn_coord_mk {V : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) :
    ContDiffOn ℝ ∞ (fun x => c.coord (RepSpace.mk (ρ x))) V :=
  contDiffOn_euclidean.2 fun j => contDiffOn_re_trace hρ (c.γ j)

/-- **Change of chart.**  At a parameter `x` of a smooth family `ρ` of representations whose
class lies in the chart, the symplectic density of `ρ` is the density of the chart at the
coordinates of the class, times the absolute value of the determinant of the derivative of the
coordinates along the family. -/
theorem familyDensity_eq {g : ℕ} {a b : Fin g → Γ}
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (hxc : RepSpace.mk (ρ x) ∈ c.image) :
    familyDensity a b ρ x =
      |(fderiv ℝ (fun x => c.coord (RepSpace.mk (ρ x))) x).det| *
        familyDensity a b c.σ (c.coord (RepSpace.mk (ρ x))) := by
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => c.coord (RepSpace.mk (ρ x)) with hh
  have hdiff : DifferentiableAt ℝ h x :=
    ((c.contDiffOn_coord_mk hρ).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hσd : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (c.σ y γ).1 p q) (h x) :=
    fun γ p q => c.differentiableAt (c.coord_mem hxc) γ p q
  have hρd : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x :=
    fun γ p q => ((hρ γ p q).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hρ'd : ∀ (γ : Γ) (p q : Fin 2),
      DifferentiableAt ℝ (fun y => (c.σ (h y) γ).1 p q) x :=
    fun γ p q => (hσd γ p q).comp x hdiff
  -- the open set of the parameters whose class lies in the chart
  have hU : IsOpen (V ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' c.image) :=
    (continuousOn_mk_of_contDiffOn hρ).isOpen_inter_preimage hV c.isOpen_image
  have htr : ∀ γ : Γ, (fun y => ((ρ y γ).1.trace).re) =ᶠ[𝓝 x]
      fun y => ((c.σ (h y) γ).1.trace).re := by
    intro γ
    filter_upwards [hU.mem_nhds ⟨hx, hxc⟩] with y hy
    have h1 := congrArg (RepSpace.trace γ) (c.mk_coord hy.2)
    rw [repSpaceTrace_mk, repSpaceTrace_mk] at h1
    exact h1.symm
  obtain ⟨A, hA⟩ := Quotient.exact (c.mk_coord hxc)
  rw [familyDensity_eq_of_re_trace_eq hR ρ (fun y => c.σ (h y)) hρd hρ'd htr hA.symm
    (c.isIrreducible _ (c.coord_mem hxc))]
  exact familyDensity_comp a b c.σ h x hdiff hσd

end TraceChart

/-! ### The measure of a chart -/

/-- The part of a measurable set on which a function is continuous that is mapped into a
measurable set is measurable. -/
theorem measurableSet_inter_preimage_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    {t : Set Y} (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h1 : Measurable (s.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).measurable
  have h2 : s ∩ f ⁻¹' t = Subtype.val '' (s.domRestrict f ⁻¹' t) := by
    ext x
    constructor
    · rintro ⟨hxs, hxt⟩
      exact ⟨⟨x, hxs⟩, hxt, rfl⟩
    · rintro ⟨⟨y, hys⟩, hyt, rfl⟩
      exact ⟨hys, hyt⟩
  rw [h2]
  exact hs.subtype_image (h1 ht)

section Measure

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {n : ℕ}

namespace TraceChart

variable (c : TraceChart Γ n)

/-- The parameters of a chart whose classes lie in a measurable set form a measurable set. -/
theorem measurableSet_inter_preimage {D : Set (RepSpace Γ)} (hD : MeasurableSet D) :
    MeasurableSet (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) :=
  measurableSet_inter_preimage_of_continuousOn c.continuousOn_mk c.isOpen_V.measurableSet hD

/-- The measure on the representation space carried by the part of a chart over a set `D` of
classes: the image of the measure with density `f` on the parameters whose class lies in `D`. -/
noncomputable def measure (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (D : Set (RepSpace Γ)) :
    Measure (RepSpace Γ) :=
  ((volume.restrict (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D)).withDensity f).map
    fun y => RepSpace.mk (c.σ y)

/-- The measure of a chart on a measurable set `S`: the integral of the density over the
parameters whose class lies in `D` and in `S`. -/
theorem measure_apply (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {D : Set (RepSpace Γ)}
    (hD : MeasurableSet D) {S : Set (RepSpace Γ)} (hS : MeasurableSet S) :
    c.measure f D S = ∫⁻ y in c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' (D ∩ S), f y := by
  have hB := c.measurableSet_inter_preimage hD
  have hae : AEMeasurable (fun y => RepSpace.mk (c.σ y))
      ((volume.restrict (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D)).withDensity f) :=
    ((c.continuousOn_mk.mono Set.inter_subset_left).aemeasurable hB).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [measure, Measure.map_apply_of_aemeasurable hae hS, withDensity_apply',
    Measure.restrict_restrict' hB]
  have hset : (fun y => RepSpace.mk (c.σ y)) ⁻¹' S ∩
      (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) =
      c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' (D ∩ S) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [hset]

/-- **The measure of a parametrised set in a chart.**  Let `ρ` be a smooth family of
representations on an open set `V`, injective on classes, let `W` be a measurable subset of `V`
and `D` a measurable set of classes of the chart `c`.  Then the classes of `ρ` with parameter in
`W` that lie in `D` form a measurable set, and the integral of `κ` times the density of the
chart over the parameters of the chart whose class lies in `D` and is a class of `ρ` with
parameter in `W` is the integral of `κ` times the density of `ρ` over the parameters in `W`
whose class lies in `D`. -/
theorem lintegral_familyDensity_eq (κ : ℝ) {g : ℕ} {a b : Fin g → Γ}
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {D : Set (RepSpace Γ)} (hD : MeasurableSet D) (hDc : D ⊆ c.image)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    MeasurableSet ({x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} ∩ D) ∧
      ∫⁻ y in c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹'
          (D ∩ {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)}),
          ENNReal.ofReal (κ * familyDensity a b c.σ y) =
        ∫⁻ x in W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D,
          ENNReal.ofReal (κ * familyDensity a b ρ x) := by
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => c.coord (RepSpace.mk (ρ x)) with hh
  set WD : Set (EuclideanSpace ℝ (Fin n)) := W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D with hWDdef
  have hWD : MeasurableSet WD := by
    have e : WD = W ∩ (V ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D) := by
      ext x
      simp only [hWDdef, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun hx => ⟨hx.1, hWV hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
    rw [e]
    exact hW.inter (measurableSet_inter_preimage_of_continuousOn
      (continuousOn_mk_of_contDiffOn hρ) hV.measurableSet hD)
  have hmem : ∀ x ∈ WD, RepSpace.mk (ρ x) ∈ c.image := fun x hx => hDc hx.2
  have hWDV : WD ⊆ V := fun x hx => hWV hx.1
  have hinjh : Set.InjOn h WD := by
    intro x hx x' hx' hxx'
    refine hinj (hWDV hx) (hWDV hx') ?_
    change RepSpace.mk (ρ x) = RepSpace.mk (ρ x')
    rw [← c.mk_coord (hmem x hx), ← c.mk_coord (hmem x' hx')]
    exact congrArg (fun y => RepSpace.mk (c.σ y)) hxx'
  have hsmooth : ContDiffOn ℝ ∞ h V := c.contDiffOn_coord_mk hρ
  have hdiffh : ∀ x ∈ WD, DifferentiableAt ℝ h x := fun x hx =>
    (hsmooth.contDiffAt (hV.mem_nhds (hWDV hx))).differentiableAt (by simp)
  have hcont : ContinuousOn h WD := hsmooth.continuousOn.mono hWDV
  have himg : MeasurableSet (h '' WD) := hWD.image_of_continuousOn_injOn hcont hinjh
  have hset : c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹'
      (D ∩ {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)}) = h '' WD := by
    ext y
    constructor
    · rintro ⟨hy, hyD, x, hxW, hx⟩
      have hx' : RepSpace.mk (c.σ y) = RepSpace.mk (ρ x) := hx
      refine ⟨x, ⟨hxW, ?_⟩, ?_⟩
      · change RepSpace.mk (ρ x) ∈ D
        rw [← hx']
        exact hyD
      · change c.coord (RepSpace.mk (ρ x)) = y
        rw [← hx', c.coord_mk hy]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c.coord_mem (hmem x hx), ?_, x, hx.1, ?_⟩
      · change RepSpace.mk (c.σ (c.coord (RepSpace.mk (ρ x)))) ∈ D
        rw [c.mk_coord (hmem x hx)]
        exact hx.2
      · exact c.mk_coord (hmem x hx)
  refine ⟨?_, ?_⟩
  · have e : {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} ∩ D =
        c.image ∩ c.coord ⁻¹' (h '' WD) := by
      ext x
      constructor
      · rintro ⟨⟨y, hyW, rfl⟩, hxD⟩
        exact ⟨hDc hxD, y, ⟨hyW, hxD⟩, rfl⟩
      · rintro ⟨hxc, y, hy, hyx⟩
        have hyx' : c.coord (RepSpace.mk (ρ y)) = c.coord x := hyx
        have e1 : RepSpace.mk (ρ y) = x := by
          rw [← c.mk_coord (hmem y hy), ← c.mk_coord hxc, hyx']
        exact ⟨⟨y, hy.1, e1.symm⟩, e1 ▸ hy.2⟩
    rw [e]
    exact c.isOpen_image.measurableSet.inter (c.continuous_coord.measurable himg)
  · rw [hset, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hWD
      (fun x hx => (hdiffh x hx).hasFDerivAt.hasFDerivWithinAt) hinjh]
    refine setLIntegral_congr_fun hWD fun x hx => ?_
    rw [c.familyDensity_eq hR hV hρ (hWDV hx) (hmem x hx), ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    ring

/-- The chart with empty domain. -/
def empty (Γ : Type*) [Group Γ] (n : ℕ) : TraceChart Γ n where
  V := ∅
  σ := fun _ => 1
  γ := fun _ => 1
  isOpen_V := isOpen_empty
  contDiffOn := fun _ _ _ x hx => (Set.notMem_empty x hx).elim
  isIrreducible := fun y hy => (Set.notMem_empty y hy).elim
  re_trace := fun y hy => (Set.notMem_empty y hy).elim
  isOpen_image := by
    have e : {x : RepSpace Γ | ∃ y ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))),
        x = RepSpace.mk (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ)} = ∅ := by
      ext x
      simp
    rw [e]
    exact isOpen_empty

/-- The empty chart has no classes. -/
theorem image_empty (Γ : Type*) [Group Γ] (n : ℕ) : (empty Γ n).image = ∅ := by
  ext x
  simp [image, empty]

end TraceChart

/-! ### The measure of a sequence of charts -/

/-- The measure on the representation space defined by a sequence `c` of charts, a constant `κ`
and two families `a`, `b`: the sum over `m` of the images, by the chart `c m`, of the measure
with density `κ` times the symplectic density on the parameters whose class is not a class of
an earlier chart. -/
noncomputable def atlasMeasure (κ : ℝ) {g : ℕ} (a b : Fin g → Γ) (c : ℕ → TraceChart Γ n) :
    Measure (RepSpace Γ) :=
  Measure.sum fun m => (c m).measure
    (fun y => ENNReal.ofReal (κ * familyDensity a b (c m).σ y))
    (disjointed (fun m => (c m).image) m)

/-- The sets of classes of a sequence of trace charts, made disjoint, are measurable. -/
theorem measurableSet_disjointed_image (c : ℕ → TraceChart Γ n) (m : ℕ) :
    MeasurableSet (disjointed (fun m => (c m).image) m) :=
  MeasurableSet.disjointed (fun m => (c m).isOpen_image.measurableSet) m

/-- The value of the measure of a sequence of charts on a measurable set. -/
theorem atlasMeasure_apply (κ : ℝ) {g : ℕ} (a b : Fin g → Γ) (c : ℕ → TraceChart Γ n)
    {S : Set (RepSpace Γ)} (hS : MeasurableSet S) :
    atlasMeasure κ a b c S = ∑' m, ∫⁻ y in (c m).V ∩ (fun y => RepSpace.mk ((c m).σ y)) ⁻¹'
      (disjointed (fun m => (c m).image) m ∩ S),
      ENNReal.ofReal (κ * familyDensity a b (c m).σ y) := by
  rw [atlasMeasure, Measure.sum_apply _ hS]
  exact tsum_congr fun m => (c m).measure_apply _ (measurableSet_disjointed_image c m) hS

/-- **The measure of a parametrised set of classes.**  Let the charts `c m` cover the
irreducible locus and let `ρ` be a smooth family of irreducible representations on an open set
`V`, injective on classes.  For a measurable subset `W` of `V`, the set of the classes of `ρ`
with parameter in `W` is measurable, and its measure is the integral over `W` of `κ` times the
symplectic density of `ρ`. -/
theorem atlasMeasure_family (κ : ℝ) {g : ℕ} {a b : Fin g → Γ}
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (c : ℕ → TraceChart Γ n) (hc : irreducibleLocus Γ ⊆ ⋃ m, (c m).image)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x))
    (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    MeasurableSet {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} ∧
      atlasMeasure κ a b c {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} =
        ∫⁻ x in W, ENNReal.ofReal (κ * familyDensity a b ρ x) := by
  set S : Set (RepSpace Γ) := {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} with hSdef
  set D : ℕ → Set (RepSpace Γ) := disjointed (fun m => (c m).image) with hDdef
  have hD : ∀ m, MeasurableSet (D m) := measurableSet_disjointed_image c
  have hDc : ∀ m, D m ⊆ (c m).image := fun m => disjointed_subset _ m
  have hDU : ⋃ m, D m = ⋃ m, (c m).image := iUnion_disjointed
  have hchart := fun m => (c m).lintegral_familyDensity_eq κ hR (hD m) (hDc m) hV hρ hinj hWV hW
  have hScover : S ⊆ ⋃ m, D m := by
    rintro x ⟨y, hy, rfl⟩
    rw [hDU]
    exact hc ⟨ρ y, rfl, hirr y (hWV hy)⟩
  have hSm : MeasurableSet S := by
    have e : S = ⋃ m, S ∩ D m := by
      rw [← Set.inter_iUnion]
      exact (Set.inter_eq_left.2 hScover).symm
    rw [e]
    exact MeasurableSet.iUnion fun m => (hchart m).1
  refine ⟨hSm, ?_⟩
  rw [atlasMeasure_apply κ a b c hSm]
  have hWU : W = ⋃ m, W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D m := by
    rw [← Set.inter_iUnion, ← Set.preimage_iUnion]
    refine (Set.inter_eq_left.2 fun x hx => ?_).symm
    exact hScover ⟨x, hx, rfl⟩
  have hmeas : ∀ m, MeasurableSet (W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D m) := by
    intro m
    have e : W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D m =
        W ∩ (V ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D m) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun hx => ⟨hx.1, hWV hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
    rw [e]
    exact hW.inter (measurableSet_inter_preimage_of_continuousOn
      (continuousOn_mk_of_contDiffOn hρ) hV.measurableSet (hD m))
  have hdisj : Pairwise (Function.onFun Disjoint
      fun m => W ∩ (fun x => RepSpace.mk (ρ x)) ⁻¹' D m) := by
    intro i j hij
    have h := disjoint_disjointed (fun m => (c m).image) hij
    exact (h.preimage _).mono Set.inter_subset_right Set.inter_subset_right
  conv_rhs => rw [hWU]
  rw [lintegral_iUnion hmeas hdisj]
  exact tsum_congr fun m => (hchart m).2

/-- The measure of a sequence of charts vanishes outside the irreducible locus. -/
theorem atlasMeasure_compl_irreducibleLocus (κ : ℝ) {g : ℕ} (a b : Fin g → Γ)
    (c : ℕ → TraceChart Γ n) (hc : ⋃ m, (c m).image = irreducibleLocus Γ) :
    atlasMeasure κ a b c (irreducibleLocus Γ)ᶜ = 0 := by
  have hopen : IsOpen (irreducibleLocus Γ) := by
    rw [← hc]
    exact isOpen_iUnion fun m => (c m).isOpen_image
  rw [atlasMeasure_apply κ a b c hopen.measurableSet.compl]
  have h0 : ∀ m, (c m).V ∩ (fun y => RepSpace.mk ((c m).σ y)) ⁻¹'
      (disjointed (fun m => (c m).image) m ∩ (irreducibleLocus Γ)ᶜ) = ∅ := by
    intro m
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hy _
    exact (c m).image_subset ((c m).mk_mem_image hy)
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  rw [h0 m, Measure.restrict_empty, lintegral_zero_measure]

/-- **Uniqueness.**  A measure on the representation space that vanishes outside the irreducible
locus and has the density `κ` times the symplectic density in each of the charts `c m`, which
cover the irreducible locus, is the measure of the sequence of charts. -/
theorem eq_atlasMeasure (κ : ℝ) {g : ℕ} (a b : Fin g → Γ) (c : ℕ → TraceChart Γ n)
    (hc : ⋃ m, (c m).image = irreducibleLocus Γ) (μ : Measure (RepSpace Γ))
    (h0 : μ (irreducibleLocus Γ)ᶜ = 0)
    (hμ : ∀ m, ∀ W ⊆ (c m).V, MeasurableSet W →
      μ {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk ((c m).σ y)} =
        ∫⁻ y in W, ENNReal.ofReal (κ * familyDensity a b (c m).σ y)) :
    μ = atlasMeasure κ a b c := by
  refine Measure.ext fun S hS => ?_
  set D : ℕ → Set (RepSpace Γ) := disjointed (fun m => (c m).image) with hDdef
  have hD : ∀ m, MeasurableSet (D m) := measurableSet_disjointed_image c
  have hDc : ∀ m, D m ⊆ (c m).image := fun m => disjointed_subset _ m
  have hDU : ⋃ m, D m = irreducibleLocus Γ := by
    rw [← hc]
    exact iUnion_disjointed
  have hopen : IsOpen (irreducibleLocus Γ) := by
    rw [← hc]
    exact isOpen_iUnion fun m => (c m).isOpen_image
  have h1 : μ S = μ (S ∩ irreducibleLocus Γ) := by
    have h := measure_inter_add_sdiff (μ := μ) S hopen.measurableSet
    have h2 : μ (S \ irreducibleLocus Γ) = 0 :=
      measure_mono_null (fun x hx => hx.2) h0
    rw [h2, add_zero] at h
    exact h.symm
  have h2 : S ∩ irreducibleLocus Γ = ⋃ m, S ∩ D m := by
    rw [← Set.inter_iUnion, hDU]
  have hdisj : Pairwise (Function.onFun Disjoint fun m => S ∩ D m) := by
    intro i j hij
    exact (disjoint_disjointed (fun m => (c m).image) hij).mono Set.inter_subset_right
      Set.inter_subset_right
  rw [h1, h2, measure_iUnion hdisj fun m => hS.inter (hD m), atlasMeasure_apply κ a b c hS]
  refine tsum_congr fun m => ?_
  have hWm := (c m).measurableSet_inter_preimage ((hD m).inter hS)
  rw [← hμ m _ Set.inter_subset_left hWm]
  congr 1
  ext x
  constructor
  · rintro ⟨hxS, hxD⟩
    obtain ⟨y, hy, rfl⟩ := hDc m hxD
    exact ⟨y, ⟨hy, hxD, hxS⟩, rfl⟩
  · rintro ⟨y, ⟨-, hyD, hyS⟩, rfl⟩
    exact ⟨hyS, hyD⟩

end Measure

/-! ### Existence and uniqueness -/

section Existence

variable {g : ℕ} {a b : Fin g → Γ}

/-- Countably many charts by trace functions cover the irreducible locus of a group with
standard generators. -/
theorem IsStandardGenerators.exists_atlas (hab : IsStandardGenerators a b) :
    ∃ c : ℕ → TraceChart Γ (6 * g - 6), ⋃ m, (c m).image = irreducibleLocus Γ := by
  have := hab.countable
  have := secondCountableTopology_repSpace (Γ := Γ)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun c : TraceChart Γ (6 * g - 6) => c.image) (fun c => c.isOpen_image)
  have hall : ⋃ c : TraceChart Γ (6 * g - 6), c.image = irreducibleLocus Γ := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun c => c.image_subset
    · rintro x ⟨ρ₀, rfl, h₀⟩
      obtain ⟨V, σ, γ, hV, hs, hi, ht, ho, y, hy, hyρ⟩ := hab.exists_traceChart h₀
      exact Set.mem_iUnion.2 ⟨⟨V, σ, γ, hV, hs, hi, ht, ho⟩, y, hy, congrArg RepSpace.mk hyρ.symm⟩
  obtain ⟨f, hf⟩ := (hT.insert (TraceChart.empty Γ (6 * g - 6))).exists_eq_range
    (Set.insert_nonempty _ _)
  refine ⟨f, ?_⟩
  rw [← hall, ← hTU, ← Set.biUnion_range (f := f) (g := fun c => c.image), ← hf,
    Set.biUnion_insert, TraceChart.image_empty, Set.empty_union]

/-- The irreducible locus of the representation space of a group with standard generators is
open. -/
theorem IsStandardGenerators.isOpen_irreducibleLocus (hab : IsStandardGenerators a b) :
    IsOpen (irreducibleLocus Γ) := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  rw [← hc]
  exact isOpen_iUnion fun m => (c m).isOpen_image

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- The measure `μ` on the representation space has the density `κ` times the symplectic density
formed with `a`, `b` in every smooth parametrisation of classes of irreducible representations
by `n` parameters: whenever an open subset `V` of `ℝⁿ` parametrises classes of irreducible
representations injectively through a family `ρ` with smooth matrix entries, the measure of the
set of the classes with parameter in a measurable subset `W` of `V` is the integral over `W` of
`κ` times the symplectic density of `ρ`. -/
def HasFamilyDensity (κ : ℝ) (a b : Fin g → Γ) (n : ℕ) (μ : Measure (RepSpace Γ)) : Prop :=
  ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ),
    IsOpen V →
    (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
    (∀ x ∈ V, IsIrreducible (ρ x)) →
    Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
    ∀ W : Set (EuclideanSpace ℝ (Fin n)), W ⊆ V → MeasurableSet W →
      μ {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} =
        ∫⁻ x in W, ENNReal.ofReal (κ * familyDensity a b ρ x)

omit [BorelSpace (RepSpace Γ)] in
/-- The condition `HasFamilyDensity` does not depend on the system of standard generators. -/
theorem HasFamilyDensity.of_isStandardGenerators {κ : ℝ} {n : ℕ} {a' b' : Fin g → Γ}
    {μ : Measure (RepSpace Γ)} (h : HasFamilyDensity κ a b n μ)
    (hab : IsStandardGenerators a b) (hab' : IsStandardGenerators a' b') :
    HasFamilyDensity κ a' b' n μ := by
  intro V ρ hV hρ hirr hinj W hWV hW
  rw [h V ρ hV hρ hirr hinj W hWV hW]
  refine setLIntegral_congr_fun hW fun x hx => ?_
  rw [hab.familyDensity_eq hab' ρ fun γ p q =>
    ((hρ γ p q).contDiffAt (hV.mem_nhds (hWV hx))).differentiableAt (by simp)]

/-- **Existence.**  On the representation space of a group with standard generators `a`, `b`
of genus `g` there is a measure that vanishes outside the irreducible locus and has the density
`κ` times the symplectic density in every smooth parametrisation of classes of irreducible
representations by `6g - 6` parameters. -/
theorem IsStandardGenerators.exists_hasFamilyDensity (hab : IsStandardGenerators a b) (κ : ℝ) :
    ∃ μ : Measure (RepSpace Γ), μ (irreducibleLocus Γ)ᶜ = 0 ∧
      HasFamilyDensity κ a b (6 * g - 6) μ := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  refine ⟨atlasMeasure κ a b c, atlasMeasure_compl_irreducibleLocus κ a b c hc, ?_⟩
  intro V ρ hV hρ hirr hinj W hWV hW
  exact (atlasMeasure_family κ hab.prod_ofFn_eq_one c hc.ge hV hρ hirr hinj hWV hW).2

/-- The set of the classes of a smooth family of irreducible representations of a group with
standard generators, injective on classes and defined on an open set `V` of `ℝ^(6g-6)`, with
parameter in a measurable subset `W` of `V`, is a Borel set of the representation space. -/
theorem IsStandardGenerators.measurableSet_family (hab : IsStandardGenerators a b)
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hV : IsOpen V)
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x))
    (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    MeasurableSet {x : RepSpace Γ | ∃ y ∈ W, x = RepSpace.mk (ρ y)} := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  exact (atlasMeasure_family 1 hab.prod_ofFn_eq_one c hc.ge hV hρ hirr hinj hWV hW).1

/-- **Uniqueness.**  Two measures on the representation space of a group with standard
generators `a`, `b` of genus `g` that vanish outside the irreducible locus and have the density
`κ` times the symplectic density in every smooth parametrisation of classes of irreducible
representations by `6g - 6` parameters are equal. -/
theorem IsStandardGenerators.eq_of_hasFamilyDensity (hab : IsStandardGenerators a b) {κ : ℝ}
    {μ₁ μ₂ : Measure (RepSpace Γ)} (h₁ : μ₁ (irreducibleLocus Γ)ᶜ = 0)
    (h₁' : HasFamilyDensity κ a b (6 * g - 6) μ₁) (h₂ : μ₂ (irreducibleLocus Γ)ᶜ = 0)
    (h₂' : HasFamilyDensity κ a b (6 * g - 6) μ₂) : μ₁ = μ₂ := by
  obtain ⟨c, hc⟩ := hab.exists_atlas
  rw [eq_atlasMeasure κ a b c hc μ₁ h₁ fun m W hWV hW =>
      h₁' (c m).V (c m).σ (c m).isOpen_V (c m).contDiffOn (c m).isIrreducible (c m).injOn_mk
        W hWV hW,
    eq_atlasMeasure κ a b c hc μ₂ h₂ fun m W hWV hW =>
      h₂' (c m).V (c m).σ (c m).isOpen_V (c m).contDiffOn (c m).isIrreducible (c m).injOn_mk
        W hWV hW]

omit [BorelSpace (RepSpace Γ)] in
/-- The condition `HasFamilyDensity` for standard generators `a`, `b`, read on the crossed
homomorphisms tangent to the families: `μ` has the density `κ` times the symplectic density
formed with `a`, `b` exactly when, for every smooth injective family `ρ` of irreducible
representations on an open set `V` and all crossed homomorphisms `τ x i` equal to the tangents
`(∂ρ/∂xᵢ) ρ⁻¹` of the family on `V`, the measure of the classes with parameter in a measurable
subset `W` of `V` is the integral over `W` of `κ` times the symplectic density of `τ`. -/
theorem hasFamilyDensity_iff_symplecticDensity (hab : IsStandardGenerators a b) (κ : ℝ) (n : ℕ)
    (μ : Measure (RepSpace Γ)) :
    HasFamilyDensity κ a b n μ ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
        (τ : (x : EuclideanSpace ℝ (Fin n)) → Fin n → cocycles (ρ x)),
        IsOpen V →
        (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
        (∀ x ∈ V, IsIrreducible (ρ x)) →
        Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
        (∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i) →
        ∀ W : Set (EuclideanSpace ℝ (Fin n)), W ⊆ V → MeasurableSet W →
          μ {c : RepSpace Γ | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
            ∫⁻ x in W, ENNReal.ofReal (κ * symplecticDensity hab (ρ x) (τ x)) := by
  classical
  constructor
  · intro h V ρ τ hV hρ hirr hinj hτ W hWV hW
    rw [h V ρ hV hρ hirr hinj W hWV hW]
    exact setLIntegral_congr_fun hW fun x hx => by
      rw [symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hWV hx))]
  · intro h V ρ hV hρ hirr hinj W hWV hW
    have hd : ∀ x ∈ V, ∀ (γ : Γ) (p q : Fin 2),
        DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x := fun x hx γ p q =>
      ((hρ γ p q).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    set τ : (x : EuclideanSpace ℝ (Fin n)) → Fin n → cocycles (ρ x) :=
      fun x i => if hx : tangentCocycle ρ x i ∈ cocycles (ρ x) then ⟨_, hx⟩ else 0 with hτdef
    have hτ : ∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i := by
      intro x hx i
      simp only [hτdef, dif_pos (tangentCocycle_mem_cocycles ρ (hd x hx) i)]
    rw [h V ρ τ hV hρ hirr hinj hτ W hWV hW]
    exact setLIntegral_congr_fun hW fun x hx => by
      rw [symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hWV hx))]

end Existence

end SU2Rep
