/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Group.Multiplicator
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ShrinkingLemma

/-!
# The central extension of a group by the circle of an associative multiplicator

An associative multiplicator of a cocycle on a group `G`, whose cover consists of the positivity
sets of some weights, defines a group: pairs of an element of `G` and a phase in the chart of a
chosen index, with the topology that they get from their coordinates in all charts.  It is a
compact Hausdorff group with a central circle and quotient `G`.

## Main definitions

* `AngleCocycle.MultiplicatorData`: weights, cocycle and associative multiplicator.
* `AngleCocycle.MultiplicatorData.Extension`: the extension.
* `AngleCocycle.MultiplicatorData.phaseIn`: the phase in the chart of an index.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {ι G : Type} [Group G] [TopologicalSpace G]

/-- A cocycle on the positivity sets of weights, an index at every point and an associative
multiplicator. -/
structure MultiplicatorData (ι G : Type) [Group G] [TopologicalSpace G] where
  /-- The weights. -/
  weight : ι → C(G, ℝ)
  /-- The weights are non-negative. -/
  weight_nonneg : ∀ c x, 0 ≤ weight c x
  /-- The cocycle. -/
  cocycle : ι → ι → G → UnitAddCircle
  /-- It is a cocycle of the positivity sets. -/
  isCocycle : IsCocycle₁ (fun c => {x | 0 < weight c x}) cocycle
  /-- An index at every point. -/
  index : G → ι
  /-- The weight of the index is positive. -/
  index_pos : ∀ x, 0 < weight (index x) x
  /-- The multiplicator. -/
  factor : ι × ι × ι → G × G → UnitAddCircle
  /-- It is a multiplicator. -/
  isMultiplicator : IsMultiplicator (fun c => {x | 0 < weight c x}) cocycle factor
  /-- It is associative. -/
  phaseFactor_assoc : ∀ x y w,
    phaseFactor factor index x y + phaseFactor factor index (x * y) w =
      phaseFactor factor index y w + phaseFactor factor index x (y * w)

namespace MultiplicatorData

variable (D : MultiplicatorData ι G)

/-- The points of the extension: a point and a phase in the chart of its index. -/
@[ext]
structure Extension (D : MultiplicatorData ι G) where
  /-- The point of `G`. -/
  point : G
  /-- The phase in the chart of the index of the point. -/
  phase : UnitAddCircle

variable {D}

/-- The phase in the chart of an index. -/
def phaseIn (c : ι) (p : D.Extension) : UnitAddCircle :=
  p.phase + D.cocycle c (D.index p.point) p.point

/-- The coordinate in the chart of an index: the weight times the phase. -/
def coord (c : ι) (p : D.Extension) : ℂ :=
  (D.weight c p.point : ℂ) * (AddCircle.toCircle (phaseIn c p) : ℂ)

instance : TopologicalSpace D.Extension :=
  TopologicalSpace.induced (fun p => (p.point, fun c => coord c p)) inferInstance

/-- The projection is continuous. -/
theorem continuous_point : Continuous (Extension.point : D.Extension → G) :=
  (continuous_induced_dom (f := fun p : D.Extension => (p.point, fun c => coord c p))).fst

/-- The coordinates are continuous. -/
theorem continuous_coord (c : ι) : Continuous (coord c : D.Extension → ℂ) :=
  (continuous_apply c).comp
    (continuous_induced_dom (f := fun p : D.Extension => (p.point, fun c => coord c p))).snd

/-- The change of the chart. -/
theorem phaseIn_change {c d : ι} {p : D.Extension} (hc : 0 < D.weight c p.point)
    (hd : 0 < D.weight d p.point) : phaseIn d p = phaseIn c p + D.cocycle d c p.point := by
  have h := D.isCocycle.2 d c (D.index p.point) p.point ⟨⟨hd, hc⟩, D.index_pos _⟩
  simp only [phaseIn, ← h]
  abel

/-- The phase in a chart is continuous where the weight is positive. -/
theorem continuousOn_phaseIn (c : ι) :
    ContinuousOn (phaseIn c : D.Extension → UnitAddCircle)
      {p | 0 < D.weight c p.point} := by
  have h : ContinuousOn (fun p : D.Extension => (AddCircle.toCircle (phaseIn c p) : ℂ))
      {p | 0 < D.weight c p.point} := by
    refine ((((Complex.continuous_ofReal.comp
      ((D.weight c).continuous.comp continuous_point)).continuousOn.inv₀ fun p hp => ?_).mul
      (continuous_coord c).continuousOn).congr fun p hp => ?_)
    · exact Complex.ofReal_ne_zero.2 (ne_of_gt hp)
    · have hne : (D.weight c p.point : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hp)
      simp [coord, inv_mul_cancel_left₀ hne]
  have h' : ContinuousOn (fun p : D.Extension => AddCircle.toCircle (phaseIn c p))
      {p | 0 < D.weight c p.point} :=
    (IsInducing.subtypeVal.continuousOn_iff).2 h
  refine ((AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp_continuousOn h').congr
    fun p _ => ?_
  simp [← AddCircle.homeomorphCircle_apply one_ne_zero]

/-- **Continuity into the extension.** A map is continuous if its point is and near every point
its phase in some chart is. -/
theorem continuous_of_phaseIn {X : Type*} [TopologicalSpace X] {f : X → D.Extension}
    (hf : Continuous fun x => (f x).point)
    (h : ∀ x₀, ∃ c, 0 < D.weight c (f x₀).point ∧ ContinuousAt (fun x => phaseIn c (f x)) x₀) :
    Continuous f := by
  refine continuous_induced_rng.2 (hf.prodMk (continuous_pi fun d => ?_))
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hw : ∀ e, Continuous fun x => D.weight e (f x).point := fun e =>
    (D.weight e).continuous.comp hf
  rcases (D.weight_nonneg d (f x₀).point).lt_or_eq with hd | hd
  · obtain ⟨c, hc, hcont⟩ := h x₀
    have ho : ∀ᶠ x in 𝓝 x₀, 0 < D.weight d (f x).point ∧ 0 < D.weight c (f x).point :=
      ((hw d).continuousAt.eventually_const_lt hd).and
        ((hw c).continuousAt.eventually_const_lt hc)
    have hz : ContinuousAt (fun x => D.cocycle d c (f x).point) x₀ :=
      ((D.isCocycle.1 d c).continuousAt (((isOpen_lt continuous_const
        (D.weight d).continuous).inter (isOpen_lt continuous_const
          (D.weight c).continuous)).mem_nhds ⟨hd, hc⟩)).comp (f := fun x => (f x).point)
        hf.continuousAt
    refine ((Complex.continuous_ofReal.comp (hw d)).continuousAt.mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt.comp
        (hcont.add hz))).congr ?_
    filter_upwards [ho] with x hx
    simp only [coord, phaseIn_change hx.2 hx.1]
    rfl
  · have h0 : coord d (f x₀) = 0 := by simp [coord, ← hd]
    show Tendsto (fun x => coord d (f x)) (𝓝 x₀) (𝓝 (coord d (f x₀)))
    rw [h0]
    refine squeeze_zero_norm (a := fun x => D.weight d (f x).point) (fun x => ?_) ?_
    · simp [coord, abs_of_nonneg (D.weight_nonneg d (f x).point), Circle.norm_coe]
    · simpa [← hd] using (hw d).tendsto x₀

instance [T2Space G] : T2Space D.Extension := by
  refine T2Space.of_injective_continuous (f := fun p => (p.point, fun c => coord c p))
    (fun p q h => ?_) continuous_induced_dom
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  refine Extension.ext h₁ ?_
  have hne : (D.weight (D.index p.point) p.point : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ne_of_gt (D.index_pos _))
  have h₃ : phaseIn (D.index p.point) p = phaseIn (D.index p.point) q := by
    have h := congrFun h₂ (D.index p.point)
    simp only [coord, ← h₁] at h
    exact AddCircle.injective_toCircle one_ne_zero
      (Subtype.val_injective (mul_left_cancel₀ hne h))
  simpa [phaseIn, ← h₁] using h₃

/-- The constant term of the multiplication. -/
theorem phaseFactor_one_left (w : G) :
    phaseFactor D.factor D.index 1 w = phaseFactor D.factor D.index 1 1 := by
  simpa using (D.phaseFactor_assoc 1 1 w).symm

/-- The constant term of the multiplication. -/
theorem phaseFactor_one_right (x : G) :
    phaseFactor D.factor D.index x 1 = phaseFactor D.factor D.index 1 1 := by
  simpa using D.phaseFactor_assoc x 1 1

instance : Mul D.Extension :=
  ⟨fun p q => ⟨p.point * q.point,
    p.phase + q.phase + phaseFactor D.factor D.index p.point q.point⟩⟩

instance : One D.Extension :=
  ⟨⟨1, -phaseFactor D.factor D.index 1 1⟩⟩

instance : Inv D.Extension :=
  ⟨fun p => ⟨p.point⁻¹, -phaseFactor D.factor D.index 1 1 - p.phase -
    phaseFactor D.factor D.index p.point⁻¹ p.point⟩⟩

/-- The point of a product. -/
@[simp]
theorem point_mul (p q : D.Extension) : (p * q).point = p.point * q.point :=
  rfl

/-- The phase of a product. -/
theorem phase_mul (p q : D.Extension) :
    (p * q).phase = p.phase + q.phase + phaseFactor D.factor D.index p.point q.point :=
  rfl

/-- The point of the identity. -/
@[simp]
theorem point_one : (1 : D.Extension).point = 1 :=
  rfl

/-- The phase of the identity. -/
theorem phase_one : (1 : D.Extension).phase = -phaseFactor D.factor D.index 1 1 :=
  rfl

/-- The point of an inverse. -/
@[simp]
theorem point_inv (p : D.Extension) : p⁻¹.point = p.point⁻¹ :=
  rfl

/-- The phase of an inverse. -/
theorem phase_inv (p : D.Extension) : p⁻¹.phase = -phaseFactor D.factor D.index 1 1 - p.phase -
    phaseFactor D.factor D.index p.point⁻¹ p.point :=
  rfl

instance : Group D.Extension :=
  Group.ofLeftAxioms
    (fun p q r => by
      refine Extension.ext (by simp [mul_assoc]) ?_
      simp only [phase_mul, point_mul]
      linear_combination (norm := abel) D.phaseFactor_assoc p.point q.point r.point)
    (fun p => by
      refine Extension.ext (by simp) ?_
      simp only [phase_mul, phase_one, point_one, phaseFactor_one_left]
      abel)
    (fun p => by
      refine Extension.ext (by simp) ?_
      simp only [phase_mul, phase_inv, phase_one, point_inv]
      abel)

/-- The phase of a product in any charts. -/
theorem phaseIn_mul {a b c : ι} {p q : D.Extension} (ha : 0 < D.weight a p.point)
    (hb : 0 < D.weight b q.point) (hc : 0 < D.weight c (p.point * q.point)) :
    phaseIn c (p * q) = phaseIn a p + phaseIn b q + D.factor (a, b, c) (p.point, q.point) := by
  have h := D.isMultiplicator.2 (a, b, c)
    (D.index p.point, D.index q.point, D.index (p.point * q.point)) (p.point, q.point)
    ⟨⟨ha, hb, hc⟩, D.index_pos _, D.index_pos _, D.index_pos _⟩
  simp only [phaseIn, phase_mul, point_mul, phaseFactor, h]
  abel

/-- The phase of an inverse in any charts. -/
theorem phaseIn_inv {a b : ι} {p : D.Extension} (ha : 0 < D.weight a p.point)
    (hb : 0 < D.weight b p.point⁻¹) :
    phaseIn b p⁻¹ = -phaseFactor D.factor D.index 1 1 - phaseIn a p -
      D.factor (b, a, D.index 1) (p.point⁻¹, p.point) := by
  have hm : p.point⁻¹ * p.point = 1 := inv_mul_cancel _
  have h1 : 0 < D.weight (D.index 1) (p.point⁻¹ * p.point) := by
    rw [hm]
    exact D.index_pos _
  have h := D.isMultiplicator.2 (b, a, D.index 1)
    (D.index p.point⁻¹, D.index p.point, D.index 1) (p.point⁻¹, p.point)
    ⟨⟨hb, ha, h1⟩, D.index_pos _, D.index_pos _, h1⟩
  have h0 := D.isCocycle.apply_self (a := D.index 1) (x := (1 : G)) (D.index_pos 1)
  simp only [phaseIn, phase_inv, point_inv, phaseFactor, hm, h, h0]
  abel

/-- The central element of a phase. -/
def central (t : UnitAddCircle) : D.Extension :=
  ⟨1, t - phaseFactor D.factor D.index 1 1⟩

/-- The point of a central element. -/
@[simp]
theorem point_central (t : UnitAddCircle) : (central t : D.Extension).point = 1 :=
  rfl

/-- Multiplication by a central element adds to the phase. -/
theorem central_mul (t : UnitAddCircle) (p : D.Extension) :
    central t * p = ⟨p.point, t + p.phase⟩ := by
  refine Extension.ext (by simp) ?_
  simp only [phase_mul, phaseFactor_one_left, central]
  abel

/-- The central elements commute with everything. -/
theorem central_comm (t : UnitAddCircle) (p : D.Extension) : central t * p = p * central t := by
  rw [central_mul]
  refine Extension.ext (by simp) ?_
  simp only [phase_mul, phaseFactor_one_right, central]
  abel

/-- The central element of zero. -/
@[simp]
theorem central_zero : (central 0 : D.Extension) = 1 :=
  Extension.ext rfl (zero_sub _)

/-- The central elements form a homomorphism. -/
theorem central_add (s t : UnitAddCircle) :
    (central (s + t) : D.Extension) = central s * central t := by
  rw [central_mul]
  refine Extension.ext rfl ?_
  simp only [central]
  abel

/-- The phase of a central element is injective. -/
theorem central_injective : Function.Injective (central : UnitAddCircle → D.Extension) := by
  intro s t h
  simpa [central] using congrArg Extension.phase h

/-- An element over the identity is central. -/
theorem eq_central_of_point_eq_one {p : D.Extension} (h : p.point = 1) :
    p = central (p.phase + phaseFactor D.factor D.index 1 1) :=
  Extension.ext (by simp [h]) (by simp [central])

/-- The central elements depend continuously on the phase. -/
theorem continuous_central : Continuous (central : UnitAddCircle → D.Extension) :=
  continuous_of_phaseIn continuous_const fun _ => ⟨D.index 1, D.index_pos 1, by
    refine ((continuous_id.sub continuous_const).add continuous_const).continuousAt⟩

variable [IsTopologicalGroup G]

instance : ContinuousMul D.Extension := by
  refine ⟨continuous_of_phaseIn ((continuous_point.comp continuous_fst).mul
    (continuous_point.comp continuous_snd)) fun z₀ => ?_⟩
  obtain ⟨p₀, q₀⟩ := z₀
  let a := D.index p₀.point
  let b := D.index q₀.point
  let c := D.index (p₀.point * q₀.point)
  refine ⟨c, D.index_pos _, ?_⟩
  let N : Set (D.Extension × D.Extension) :=
    {z | 0 < D.weight a z.1.point ∧ 0 < D.weight b z.2.point ∧
      0 < D.weight c (z.1.point * z.2.point)}
  have hN : N ∈ 𝓝 (p₀, q₀) := by
    refine IsOpen.mem_nhds ?_ ⟨D.index_pos _, D.index_pos _, D.index_pos _⟩
    exact ((isOpen_lt continuous_const (D.weight a).continuous).preimage
      (continuous_point.comp continuous_fst)).inter
      (((isOpen_lt continuous_const (D.weight b).continuous).preimage
        (continuous_point.comp continuous_snd)).inter
      ((isOpen_lt continuous_const (D.weight c).continuous).preimage
        ((continuous_point.comp continuous_fst).mul (continuous_point.comp continuous_snd))))
  have hc : ContinuousOn (fun z : D.Extension × D.Extension => phaseIn a z.1 + phaseIn b z.2 +
      D.factor (a, b, c) (z.1.point, z.2.point)) N :=
    (((continuousOn_phaseIn a).comp continuousOn_fst fun z hz => hz.1).add
      ((continuousOn_phaseIn b).comp continuousOn_snd fun z hz => hz.2.1)).add
      ((D.isMultiplicator.1 (a, b, c)).comp ((continuous_point.comp continuous_fst).prodMk
        (continuous_point.comp continuous_snd)).continuousOn fun z hz => hz)
  refine (hc.continuousAt hN).congr ?_
  filter_upwards [hN] with z hz
  exact (phaseIn_mul hz.1 hz.2.1 hz.2.2).symm

instance : ContinuousInv D.Extension := by
  refine ⟨continuous_of_phaseIn continuous_point.inv fun p₀ => ?_⟩
  let a := D.index p₀.point
  let b := D.index p₀.point⁻¹
  refine ⟨b, D.index_pos _, ?_⟩
  let N : Set D.Extension := {p | 0 < D.weight a p.point ∧ 0 < D.weight b p.point⁻¹}
  have hN : N ∈ 𝓝 p₀ := by
    refine IsOpen.mem_nhds ?_ ⟨D.index_pos _, D.index_pos _⟩
    exact ((isOpen_lt continuous_const (D.weight a).continuous).preimage continuous_point).inter
      ((isOpen_lt continuous_const (D.weight b).continuous).preimage continuous_point.inv)
  have hc : ContinuousOn (fun p : D.Extension => -phaseFactor D.factor D.index 1 1 - phaseIn a p -
      D.factor (b, a, D.index 1) (p.point⁻¹, p.point)) N :=
    (continuousOn_const.sub ((continuousOn_phaseIn a).mono fun p hp => hp.1)).sub
      ((D.isMultiplicator.1 (b, a, D.index 1)).comp
        (continuous_point.inv.prodMk continuous_point).continuousOn fun p hp =>
          ⟨hp.2, hp.1, by simpa using D.index_pos 1⟩)
  refine (hc.continuousAt hN).congr ?_
  filter_upwards [hN] with p hp
  exact (phaseIn_inv hp.1 hp.2).symm

instance : IsTopologicalGroup D.Extension where

instance [Fintype ι] [CompactSpace G] [T2Space G] : CompactSpace D.Extension := by
  obtain ⟨K, hKcov, hKc, hKU⟩ := exists_iUnion_eq_closed_subset
    (u := fun c => {x | 0 < D.weight c x})
    (fun c => isOpen_lt continuous_const (D.weight c).continuous) (fun _ => Set.toFinite _)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨D.index x, D.index_pos x⟩)
  let g : ∀ c, K c × UnitAddCircle → D.Extension := fun c z =>
    ⟨z.1.1, z.2 - D.cocycle c (D.index z.1.1) z.1.1⟩
  have hg : ∀ c, Continuous (g c) := fun c =>
    continuous_of_phaseIn (continuous_subtype_val.comp continuous_fst) fun z =>
      ⟨c, hKU c z.1.2, by
        refine continuous_snd.continuousAt.congr (.of_forall fun w => ?_)
        simp [g, phaseIn]⟩
  have : ∀ c, CompactSpace (K c) := fun c => isCompact_iff_compactSpace.1 (hKc c).isCompact
  have he : (univ : Set D.Extension) = ⋃ c, Set.range (g c) := by
    refine (eq_univ_of_forall fun p => ?_).symm
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hKcov.ge (mem_univ p.point))
    exact mem_iUnion.2 ⟨c, (⟨p.point, hc⟩, phaseIn c p), Extension.ext rfl (by simp [g, phaseIn])⟩
  exact ⟨he ▸ isCompact_iUnion fun c => isCompact_range (hg c)⟩

end MultiplicatorData

end AngleCocycle
