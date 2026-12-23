/-
Supporting facts about smooth local trivialisations with fibre the unit interval.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local trivialisations with fibre the unit interval

Mathlib-only material used by the tests of smooth `I`-bundles:

* `unitInterval.fracHomeomorph a`: the fractional linear self-map `t ↦ a t / (a t + (1 - t))`
  of the unit interval, smooth in both directions, which moves any interior level to any other;
* interior points of the fibre of an interval bundle are the same in every local trivialisation;
* changing the fibre coordinate of a smooth trivialisation by a smooth homeomorphism of the
  interval keeps it smooth;
* the product trivialisation of `B × F → B`;
* the product of a smooth local trivialisation of `p : M → B` with a manifold `N`, a smooth local
  trivialisation of `p × id : M × N → B × N`;
* the cube map on the line and the bundle `(x, t) ↦ x ^ 3`, which is topologically trivial but
  has no smooth local section.
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace unitInterval

/-- The middle point `1/2` of the unit interval. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The middle point of the unit interval is the real number `1/2`. -/
@[simp] theorem coe_half : (half : ℝ) = 1 / 2 := rfl

/-- The fractional linear map `t ↦ a t / (a t + (1 - t))` of the real line.  For `a > 0` it
maps `[0, 1]` onto itself, fixing the end points. -/
def fracMap (a t : ℝ) : ℝ := a * t / (a * t + (1 - t))

/-- The denominator of `fracMap a` is positive on the unit interval when `a > 0`. -/
theorem fracMap_den_pos {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < a * t + (1 - t) := by
  rcases ht with ⟨h0, h1⟩
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  · have : 0 < a * t := mul_pos ha h0'
    linarith

/-- For `a > 0` the map `fracMap a` sends the unit interval into itself. -/
theorem fracMap_mem {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fracMap a t ∈ Icc (0 : ℝ) 1 := by
  have hd := fracMap_den_pos ha ht
  rcases ht with ⟨h0, h1⟩
  refine ⟨div_nonneg (mul_nonneg ha.le h0) hd.le, ?_⟩
  rw [fracMap, div_le_one hd]
  linarith

/-- On the unit interval `fracMap a⁻¹` undoes `fracMap a`. -/
theorem fracMap_inv {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fracMap a⁻¹ (fracMap a t) = t := by
  have hd := fracMap_den_pos ha ht
  have ha' : a ≠ 0 := ha.ne'
  unfold fracMap
  have h2 : a⁻¹ * (a * t / (a * t + (1 - t))) + (1 - a * t / (a * t + (1 - t))) =
      1 / (a * t + (1 - t)) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- With `a = (1 - c) / c` the map `fracMap a` moves the level `c` to the level `1/2`. -/
theorem fracMap_level {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : fracMap ((1 - c) / c) c = 1 / 2 := by
  have hc : c ≠ 0 := h0.ne'
  have h1c : 1 - c ≠ 0 := by linarith
  unfold fracMap
  rw [div_mul_cancel₀ _ hc]
  have : (1 - c) + (1 - c) = 2 * (1 - c) := by ring
  rw [this]
  field_simp

/-- The homeomorphism `t ↦ a t / (a t + (1 - t))` of the unit interval, for `a > 0`.  It fixes
the end points, and its inverse is the map of the same shape for `a⁻¹`. -/
def fracHomeomorph (a : ℝ) (ha : 0 < a) : unitInterval ≃ₜ unitInterval where
  toFun t := ⟨fracMap a t, fracMap_mem ha t.2⟩
  invFun t := ⟨fracMap a⁻¹ t, fracMap_mem (inv_pos.2 ha) t.2⟩
  left_inv t := Subtype.ext (fracMap_inv ha t.2)
  right_inv t := Subtype.ext (by
    have := fracMap_inv (inv_pos.2 ha) t.2
    rwa [inv_inv] at this)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold fracMap
    exact Continuous.div (by fun_prop) (by fun_prop) fun t => (fracMap_den_pos ha t.2).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold fracMap
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun t => (fracMap_den_pos (inv_pos.2 ha) t.2).ne'

/-- The value of `fracHomeomorph a` as a real number. -/
@[simp] theorem coe_fracHomeomorph (a : ℝ) (ha : 0 < a) (t : unitInterval) :
    (fracHomeomorph a ha t : ℝ) = fracMap a t := rfl

/-- The value of the inverse of `fracHomeomorph a` as a real number. -/
@[simp] theorem coe_fracHomeomorph_symm (a : ℝ) (ha : 0 < a) (t : unitInterval) :
    ((fracHomeomorph a ha).symm t : ℝ) = fracMap a⁻¹ t := rfl

/-- The homeomorphism `fracHomeomorph a` of the unit interval is smooth. -/
theorem contMDiff_fracHomeomorph (a : ℝ) (ha : 0 < a) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fracHomeomorph a ha) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨(fracHomeomorph a ha).continuous, ?_⟩
  have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval => (t : ℝ)) := contMDiff_subtypeVal_Icc
  have hnum : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval => a * (t : ℝ)) :=
    contMDiff_const.mul hv
  have hden : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval => a * (t : ℝ) + (1 - (t : ℝ))) :=
    hnum.add (contMDiff_const.sub hv)
  exact hnum.div₀ hden fun t => (fracMap_den_pos ha t.2).ne'

/-- The inverse of `fracHomeomorph a` is smooth. -/
theorem contMDiff_fracHomeomorph_symm (a : ℝ) (ha : 0 < a) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fracHomeomorph a ha).symm :=
  contMDiff_fracHomeomorph a⁻¹ (inv_pos.2 ha)

/-- A continuous injective self-map of the unit interval sends interior points to interior
points. -/
theorem pos_and_lt_one_of_continuous_injective {φ : unitInterval → unitInterval}
    (hc : Continuous φ) (hi : Function.Injective φ) {t : unitInterval} (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1) : 0 < (φ t : ℝ) ∧ (φ t : ℝ) < 1 := by
  set g : ℝ → ℝ := fun x => φ (projIcc 0 1 zero_le_one x) with hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    (continuous_subtype_val.comp (hc.comp continuous_projIcc)).continuousOn
  have hgi : InjOn g (Icc 0 1) := by
    intro x hx y hy hxy
    have h := hi (Subtype.ext hxy)
    have hx' := projIcc_of_mem (zero_le_one (α := ℝ)) hx
    have hy' := projIcc_of_mem (zero_le_one (α := ℝ)) hy
    rw [hx', hy'] at h
    exact congrArg Subtype.val h
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
  have hgt : g t = φ t := by
    simp only [hg]
    rw [projIcc_of_mem (zero_le_one (α := ℝ)) ht]
  have hg0 : g 0 ∈ Icc (0 : ℝ) 1 := (φ _).2
  have hg1 : g 1 ∈ Icc (0 : ℝ) 1 := (φ _).2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← hgt]
  rcases hgc.strictMonoOn_of_injOn_Icc' zero_le_one hgi with h | h
  · have a := h m0 ht h0
    have b := h ht m1 h1
    exact ⟨lt_of_le_of_lt hg0.1 a, lt_of_lt_of_le b hg1.2⟩
  · have a := h m0 ht h0
    have b := h ht m1 h1
    exact ⟨lt_of_le_of_lt hg1.1 b, lt_of_lt_of_le a hg0.2⟩

end unitInterval

namespace Bundle.Trivialization

section Topological

variable {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z] {p : Z → B}

/-- Being an interior point of the fibre does not depend on the local trivialisation of an
interval bundle in which the fibre coordinate is read. -/
theorem snd_mem_Ioo_of_snd_mem_Ioo (e e' : Trivialization unitInterval p) {z : Z}
    (hz : p z ∈ e.baseSet) (hz' : p z ∈ e'.baseSet) (h0 : 0 < ((e z).2 : ℝ))
    (h1 : ((e z).2 : ℝ) < 1) : 0 < ((e' z).2 : ℝ) ∧ ((e' z).2 : ℝ) < 1 := by
  have hc : Continuous (e.coordChange e' (p z)) := e.continuous_coordChange e' hz hz'
  have hi : Function.Injective (e.coordChange e' (p z)) :=
    (e.coordChangeHomeomorph e' hz hz').injective
  have := unitInterval.pos_and_lt_one_of_continuous_injective hc hi h0 h1
  rwa [e.coordChange_apply_snd e' hz] at this

/-- The identity of `B × F`, as a local trivialisation of the projection to `B` over the whole
base. -/
def prodFst (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    Trivialization F (Prod.fst : B × F → B) where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- The product trivialisation is the identity map. -/
@[simp] theorem prodFst_apply (B F : Type*) [TopologicalSpace B] [TopologicalSpace F]
    (x : B × F) : prodFst B F x = x := rfl

/-- The product trivialisation is defined over the whole base. -/
@[simp] theorem prodFst_baseSet (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    (prodFst B F).baseSet = univ := rfl

/-- The product trivialisation restricted to the empty open set: a local trivialisation of
`B × F → B` whose base set is empty. -/
def prodFstEmpty (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    Trivialization F (Prod.fst : B × F → B) :=
  (prodFst B F).restrOpen ∅ isOpen_empty

/-- The base set of `prodFstEmpty` is empty. -/
@[simp] theorem prodFstEmpty_baseSet (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    (prodFstEmpty B F).baseSet = ∅ := by
  simp [prodFstEmpty, Trivialization.restrOpen]

/-- The source of `prodFstEmpty` is empty. -/
@[simp] theorem prodFstEmpty_source (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    (prodFstEmpty B F).source = ∅ := by
  rw [(prodFstEmpty B F).source_eq, prodFstEmpty_baseSet, preimage_empty]

/-- The target of `prodFstEmpty` is empty. -/
@[simp] theorem prodFstEmpty_target (B F : Type*) [TopologicalSpace B] [TopologicalSpace F] :
    (prodFstEmpty B F).target = ∅ := by
  rw [(prodFstEmpty B F).target_eq, prodFstEmpty_baseSet, empty_prod]

/-- The product of a local trivialisation of `p : Z → B` with a space `N`: a local trivialisation
of `p × id : Z × N → B × N`, over the product of the base set with `N`. -/
def prodRight {F : Type*} [TopologicalSpace F] (e : Trivialization F p) (N : Type*)
    [TopologicalSpace N] :
    Trivialization F (Prod.map p (id : N → N)) where
  toFun x := ((p x.1, x.2), (e x.1).2)
  invFun q := (e.toOpenPartialHomeomorph.symm (q.1.1, q.2), q.1.2)
  source := e.source ×ˢ univ
  target := (e.baseSet ×ˢ univ) ×ˢ univ
  map_source' x hx := ⟨⟨e.mem_source.1 hx.1, mem_univ _⟩, mem_univ _⟩
  map_target' q hq := ⟨e.toOpenPartialHomeomorph.map_target (e.mem_target.2 hq.1.1), mem_univ _⟩
  left_inv' x hx := by
    have h : (p x.1, (e x.1).2) = e x.1 := Prod.ext (e.coe_fst hx.1).symm rfl
    refine Prod.ext ?_ rfl
    change e.toOpenPartialHomeomorph.symm (p x.1, (e x.1).2) = x.1
    rw [h]
    exact e.toOpenPartialHomeomorph.left_inv hx.1
  right_inv' q hq := by
    have hq' : (q.1.1, q.2) ∈ e.target := e.mem_target.2 hq.1.1
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · exact e.proj_symm_apply hq'
    · change (e (e.toOpenPartialHomeomorph.symm (q.1.1, q.2))).2 = q.2
      rw [e.apply_symm_apply hq']
  open_source := e.open_source.prod isOpen_univ
  open_target := (e.open_baseSet.prod isOpen_univ).prod isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun x : Z × N => e x.1) (e.source ×ˢ univ) :=
      e.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn fun x hx => hx.1
    refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ continuous_snd.continuousOn)
      (continuous_snd.comp_continuousOn h1)
    exact (continuous_fst.comp_continuousOn h1).congr fun x hx => (e.coe_fst hx.1).symm
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_fst).continuousOn
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd).continuousOn ?_
    exact fun q hq => e.mem_target.2 hq.1.1
  baseSet := e.baseSet ×ˢ univ
  open_baseSet := e.open_baseSet.prod isOpen_univ
  source_eq := by
    ext x
    simp [e.source_eq]
  target_eq := rfl
  proj_toFun x hx := rfl

/-- The base set of the product of a local trivialisation with a space. -/
@[simp] theorem prodRight_baseSet {F : Type*} [TopologicalSpace F] (e : Trivialization F p)
    (N : Type*) [TopologicalSpace N] :
    (e.prodRight N).baseSet = e.baseSet ×ˢ univ := rfl

/-- The product of a local trivialisation with a space keeps the fibre coordinate. -/
@[simp] theorem prodRight_apply {F : Type*} [TopologicalSpace F] (e : Trivialization F p)
    (N : Type*) [TopologicalSpace N] (x : Z × N) :
    e.prodRight N x = ((p x.1, x.2), (e x.1).2) := rfl

end Topological

section Smooth

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F}

/-- Changing the fibre coordinate of a smooth local trivialisation with fibre the interval by a
smooth self-map of the interval gives a smooth map again. -/
theorem contMDiffOn_transFiberHomeomorph (e : Trivialization unitInterval p)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source)
    (μ : unitInterval ≃ₜ unitInterval) (hμ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ μ) :
    ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ (e.transFiberHomeomorph μ)
      (e.transFiberHomeomorph μ).source := by
  have h : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (Prod.map (id : F → F) μ) := contMDiff_id.prodMap hμ
  exact h.comp_contMDiffOn he

/-- The inverse of a smooth local trivialisation with fibre the interval stays smooth when the
fibre coordinate is changed by a self-map of the interval with smooth inverse. -/
theorem contMDiffOn_transFiberHomeomorph_symm (e : Trivialization unitInterval p)
    (he : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (μ : unitInterval ≃ₜ unitInterval) (hμ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ μ.symm) :
    ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ (e.transFiberHomeomorph μ).toOpenPartialHomeomorph.symm
      (e.transFiberHomeomorph μ).target := by
  have h : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (Prod.map (id : F → F) μ.symm) := contMDiff_id.prodMap hμ
  have hmaps : MapsTo (Prod.map (id : F → F) μ.symm) (e.transFiberHomeomorph μ).target
      e.target := by
    rintro ⟨y, t⟩ hy
    rw [e.target_eq]
    rw [(e.transFiberHomeomorph μ).target_eq] at hy
    exact ⟨hy.1, mem_univ _⟩
  exact he.comp h.contMDiffOn hmaps

/-- A section of a bundle which a smooth local trivialisation reads as the constant level `c`
of the fibre is smooth over the base set of that trivialisation. -/
theorem contMDiffOn_section_of_level (e : Trivialization unitInterval p)
    (he : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (c : unitInterval) {s : F → M} (hs : ∀ y ∈ e.baseSet, p (s y) = y ∧ (e (s y)).2 = c) :
    ContMDiffOn J I ∞ s e.baseSet := by
  have h1 : ContMDiffOn J (J.prod (𝓡∂ 1)) ∞ (fun y : F => (y, c)) e.baseSet :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have hmaps : MapsTo (fun y : F => (y, c)) e.baseSet e.target := by
    intro y hy
    rw [e.target_eq]
    exact ⟨hy, mem_univ _⟩
  refine (he.comp h1 hmaps).congr fun y hy => ?_
  obtain ⟨h2, h3⟩ := hs y hy
  have hsrc : s y ∈ e.source := by
    rw [e.mem_source, h2]
    exact hy
  have : e (s y) = (y, c) := Prod.ext (by rw [e.coe_fst hsrc, h2]) h3
  simp only [Function.comp_apply]
  rw [← this]
  exact (e.toOpenPartialHomeomorph.left_inv hsrc).symm

/-- A smooth local trivialisation of an interval bundle in which a section is the constant
interior level `c` can be replaced by one, over the same base set, in which the section is any
other interior level `c'`: compose the fibre coordinate with a fractional linear map. -/
theorem exists_level_of_level (e : Trivialization unitInterval p)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source)
    (he' : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    {s : F → M} {c c' : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc0' : 0 < c') (hc1' : c' < 1)
    (hs : ∀ y ∈ e.baseSet, p (s y) = y ∧ ((e (s y)).2 : ℝ) = c) :
    ∃ e' : Trivialization unitInterval p, e'.baseSet = e.baseSet ∧
      ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e' e'.source ∧
      ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ y ∈ e'.baseSet, p (s y) = y ∧ ((e' (s y)).2 : ℝ) = c' := by
  have ha : 0 < (1 - c) / c := div_pos (by linarith) hc0
  have ha' : 0 < (1 - c') / c' := div_pos (by linarith) hc0'
  set μ : unitInterval ≃ₜ unitInterval := (unitInterval.fracHomeomorph ((1 - c) / c) ha).trans
    (unitInterval.fracHomeomorph ((1 - c') / c') ha').symm with hμ
  have hμ1 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ μ :=
    (unitInterval.contMDiff_fracHomeomorph_symm _ ha').comp
      (unitInterval.contMDiff_fracHomeomorph _ ha)
  have hμ2 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ μ.symm :=
    (unitInterval.contMDiff_fracHomeomorph_symm _ ha).comp
      (unitInterval.contMDiff_fracHomeomorph _ ha')
  refine ⟨e.transFiberHomeomorph μ, rfl, e.contMDiffOn_transFiberHomeomorph he μ hμ1,
    e.contMDiffOn_transFiberHomeomorph_symm he' μ hμ2, fun y hy => ⟨(hs y hy).1, ?_⟩⟩
  rw [Trivialization.transFiberHomeomorph_apply]
  have h1 : unitInterval.fracHomeomorph ((1 - c) / c) ha (e (s y)).2 = unitInterval.half :=
    Subtype.ext (by
      rw [unitInterval.coe_fracHomeomorph, (hs y hy).2]
      exact unitInterval.fracMap_level hc0 hc1)
  have h2 : unitInterval.fracHomeomorph ((1 - c') / c') ha' ⟨c', hc0'.le, hc1'.le⟩ =
      unitInterval.half :=
    Subtype.ext (by
      rw [unitInterval.coe_fracHomeomorph]
      exact unitInterval.fracMap_level hc0' hc1')
  simp only [hμ, Homeomorph.trans_apply]
  rw [h1, ← h2, Homeomorph.symm_apply_apply]

end Smooth

section SmoothProd

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} (K : ModelWithCorners ℝ E'' H'')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F}
  (N : Type*) [TopologicalSpace N] [ChartedSpace H'' N]

/-- The product of a smooth local trivialisation with a manifold is smooth. -/
theorem contMDiffOn_prodRight (e : Trivialization unitInterval p)
    (he : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source) :
    ContMDiffOn (I.prod K) ((J.prod K).prod (𝓡∂ 1)) ∞ (e.prodRight N) (e.prodRight N).source := by
  have h1 : ContMDiffOn (I.prod K) (J.prod (𝓡∂ 1)) ∞ (fun x : M × N => e x.1)
      (e.source ×ˢ univ) :=
    he.comp contMDiff_fst.contMDiffOn fun x hx => hx.1
  have h2 : ContMDiffOn (I.prod K) ((J.prod K).prod (𝓡∂ 1)) ∞
      (fun x : M × N => (((e x.1).1, x.2), (e x.1).2)) (e.source ×ˢ univ) :=
    ((contMDiff_fst.comp_contMDiffOn h1).prodMk contMDiff_snd.contMDiffOn).prodMk
      (contMDiff_snd.comp_contMDiffOn h1)
  refine h2.congr fun x hx => ?_
  rw [prodRight_apply, e.coe_fst hx.1]

/-- The inverse of the product of a local trivialisation with smooth inverse and a manifold is
smooth. -/
theorem contMDiffOn_prodRight_symm (e : Trivialization unitInterval p)
    (he : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target) :
    ContMDiffOn ((J.prod K).prod (𝓡∂ 1)) (I.prod K) ∞
      (e.prodRight N).toOpenPartialHomeomorph.symm (e.prodRight N).target := by
  have h1 : ContMDiff ((J.prod K).prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (fun q : (F × N) × unitInterval => (q.1.1, q.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiffOn ((J.prod K).prod (𝓡∂ 1)) I ∞
      (fun q : (F × N) × unitInterval => e.toOpenPartialHomeomorph.symm (q.1.1, q.2))
      ((e.baseSet ×ˢ univ) ×ˢ univ) :=
    he.comp h1.contMDiffOn fun q hq => e.mem_target.2 hq.1.1
  exact h2.prodMk (contMDiff_snd.comp contMDiff_fst).contMDiffOn

end SmoothProd

end Bundle.Trivialization

namespace Real

/-- Every real number is a cube. -/
theorem cube_surjective : Function.Surjective (fun x : ℝ => x ^ 3) := by
  intro y
  rcases le_total 0 y with hy | hy
  · exact ⟨y ^ ((3 : ℕ)⁻¹ : ℝ), Real.rpow_inv_natCast_pow hy (by norm_num)⟩
  · refine ⟨-((-y) ^ ((3 : ℕ)⁻¹ : ℝ)), ?_⟩
    have h : ((-y) ^ ((3 : ℕ)⁻¹ : ℝ)) ^ 3 = -y :=
      Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    simp only
    rw [neg_pow, h]
    norm_num

/-- The cube map `x ↦ x ^ 3` as a homeomorphism of the real line. -/
def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    cube_surjective).toHomeomorph

/-- The homeomorphism `cubeHomeomorph` is the cube map. -/
@[simp] theorem cubeHomeomorph_apply (x : ℝ) : cubeHomeomorph x = x ^ 3 := rfl

/-- The map `(x, t) ↦ x ^ 3` of the strip `ℝ × [0, 1]` to the line is, topologically, a
trivial bundle with fibre the interval: `(x, t) ↦ (x ^ 3, t)` is a global trivialisation. -/
def cubeTrivialization :
    Trivialization unitInterval (fun q : ℝ × unitInterval => q.1 ^ 3) where
  toOpenPartialHomeomorph :=
    (cubeHomeomorph.prodCongr (Homeomorph.refl unitInterval)).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- The global trivialisation of the cube bundle is defined over the whole line. -/
@[simp] theorem cubeTrivialization_baseSet : cubeTrivialization.baseSet = univ := rfl

/-- No local trivialisation of the bundle `(x, t) ↦ x ^ 3` over a neighbourhood of `0` has a
smooth inverse: a smooth inverse would give a smooth local section, hence a differentiable cube
root at `0`. -/
theorem not_contMDiffOn_symm_of_cube
    (e : Trivialization unitInterval (fun q : ℝ × unitInterval => q.1 ^ 3))
    (hb : (0 : ℝ) ∈ e.baseSet) :
    ¬ ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      e.toOpenPartialHomeomorph.symm e.target := by
  intro hsymm
  set σ : ℝ → ℝ := fun y => (e.toOpenPartialHomeomorph.symm (y, unitInterval.half)).1 with hσ
  have hmaps : MapsTo (fun y : ℝ => (y, unitInterval.half)) e.baseSet e.target := by
    intro y hy
    rw [e.target_eq]
    exact ⟨hy, mem_univ _⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      (fun y : ℝ => (y, unitInterval.half)) e.baseSet :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ σ e.baseSet :=
    contMDiff_fst.comp_contMDiffOn (hsymm.comp h1 hmaps)
  have h3 : ContDiffOn ℝ ∞ σ e.baseSet := contMDiffOn_iff_contDiffOn.mp h2
  have h4 : DifferentiableAt ℝ σ 0 :=
    ((h3 0 hb).contDiffAt (e.open_baseSet.mem_nhds hb)).differentiableAt (by simp)
  have h5 : ∀ y ∈ e.baseSet, σ y ^ 3 = y := by
    intro y hy
    have := e.proj_symm_apply (hmaps hy)
    simpa [hσ] using this
  have h6 : HasDerivAt (fun y => σ y ^ 3) 1 0 := by
    have : HasDerivAt (fun y : ℝ => y) 1 0 := hasDerivAt_id 0
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hb] with y hy using h5 y hy
  have h7 : HasDerivAt (fun y => σ y ^ 3) (3 * σ 0 ^ 2 * deriv σ 0) 0 := by
    simpa using h4.hasDerivAt.fun_pow 3
  have h8 : σ 0 = 0 := by
    have := h5 0 hb
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this
  have := h6.unique h7
  rw [h8] at this
  norm_num at this

/-- The global trivialisation of the cube bundle is the map `(x, t) ↦ (x ^ 3, t)`. -/
@[simp] theorem cubeTrivialization_apply (q : ℝ × unitInterval) :
    cubeTrivialization q = (q.1 ^ 3, q.2) := rfl

/-- The global trivialisation `(x, t) ↦ (x ^ 3, t)` of the cube bundle is a smooth map (its
inverse is not). -/
theorem contMDiff_cubeTrivialization :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ cubeTrivialization := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x ^ 3) := (contDiff_id.pow 3).contMDiff
  exact h.prodMap contMDiff_id

/-- The cube root, the inverse of the cube map, is not differentiable at `0`. -/
theorem not_differentiableAt_cubeHomeomorph_symm :
    ¬ DifferentiableAt ℝ cubeHomeomorph.symm 0 := by
  intro h4
  have h5 : ∀ y : ℝ, cubeHomeomorph.symm y ^ 3 = y := fun y => cubeHomeomorph.apply_symm_apply y
  have h6 : HasDerivAt (fun y => cubeHomeomorph.symm y ^ 3) 1 0 := by
    have : HasDerivAt (fun y : ℝ => y) 1 0 := hasDerivAt_id 0
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall h5)
  have h7 : HasDerivAt (fun y => cubeHomeomorph.symm y ^ 3)
      (3 * cubeHomeomorph.symm 0 ^ 2 * deriv cubeHomeomorph.symm 0) 0 := by
    simpa using h4.hasDerivAt.fun_pow 3
  have h8 : cubeHomeomorph.symm 0 = 0 :=
    pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (h5 0)
  have := h6.unique h7
  rw [h8] at this
  norm_num at this

/-- The map `(x, t) ↦ ∛x` of the strip `ℝ × [0, 1]` to the line is, topologically, a trivial
bundle with fibre the interval: `(x, t) ↦ (∛x, t)` is a global trivialisation. -/
def cbrtTrivialization :
    Trivialization unitInterval (fun q : ℝ × unitInterval => cubeHomeomorph.symm q.1) where
  toOpenPartialHomeomorph :=
    (cubeHomeomorph.symm.prodCongr (Homeomorph.refl unitInterval)).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- The global trivialisation of the cube root bundle is defined over the whole line. -/
@[simp] theorem cbrtTrivialization_baseSet : cbrtTrivialization.baseSet = univ := rfl

/-- The global trivialisation of the cube root bundle is the map `(x, t) ↦ (∛x, t)`. -/
@[simp] theorem cbrtTrivialization_apply (q : ℝ × unitInterval) :
    cbrtTrivialization q = (cubeHomeomorph.symm q.1, q.2) := rfl

/-- The inverse `(y, t) ↦ (y ^ 3, t)` of the global trivialisation of the cube root bundle is a
smooth map. -/
theorem contMDiff_cbrtTrivialization_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
      cbrtTrivialization.toOpenPartialHomeomorph.symm := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x ^ 3) := (contDiff_id.pow 3).contMDiff
  exact h.prodMap contMDiff_id

/-- The projection `(x, t) ↦ ∛x` of the cube root bundle is not a smooth map. -/
theorem not_contMDiff_cbrt_fst :
    ¬ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × unitInterval => cubeHomeomorph.symm q.1) := by
  intro h
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ (fun y : ℝ => (y, unitInterval.half)) :=
    contMDiff_id.prodMk contMDiff_const
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ => cubeHomeomorph.symm y) := h.comp h1
  have h3 : ContDiff ℝ ∞ (fun y : ℝ => cubeHomeomorph.symm y) := contMDiff_iff_contDiff.mp h2
  exact not_differentiableAt_cubeHomeomorph_symm (h3.differentiable (by simp) 0)

end Real
