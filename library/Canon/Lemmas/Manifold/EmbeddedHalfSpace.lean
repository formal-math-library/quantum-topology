/-
The half-space `{0} × ℝⁿ₊` inside `F × ℝⁿ`, as an embedded manifold with boundary.
-/
import Canon.Lemmas.Manifold.HalfSpaceCollar
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The half-space embedded in a product `F × ℝⁿ`

For a normed space `F`, the set `{0} × {f | 0 ≤ f 0}` of `F × ℝⁿ` is a closed subset. Its
coordinates identify it with the model half-space `ℝⁿ₊`; with this single chart it is a smooth
manifold with boundary, smoothly embedded in `F × ℝⁿ`, whose boundary is the edge
`{0} × {f | f 0 = 0}`. The straight maps `(x, t) ↦ x + v + a t e₀` from the edge are open
embeddings into it.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Manifold.EmbeddedHalfSpace

variable (F : Type*) [NormedAddCommGroup F] (n : ℕ) [NeZero n]

/-- The half-space `{0} × {f | 0 ≤ f 0}` in `F × ℝⁿ`. -/
def carrier : Set (F × (Fin n → ℝ)) := {p | p.1 = 0 ∧ 0 ≤ p.2 0}

/-- The edge `{0} × {f | f 0 = 0}` of the half-space. -/
def edge : Set (F × (Fin n → ℝ)) := {p | p.1 = 0 ∧ p.2 0 = 0}

/-- The embedded half-space is a closed subset of `F × ℝⁿ`. -/
theorem isClosed_carrier : IsClosed (carrier F n) :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd))

/-- The embedded half-space contains the origin, so it is not empty. -/
instance : Nonempty (carrier F n) := ⟨⟨(0, 0), rfl, le_rfl⟩⟩

/-- The coordinates of the embedded half-space. -/
def coord : carrier F n ≃ₜ EuclideanHalfSpace n where
  toFun p := ⟨WithLp.toLp 2 p.1.2, p.2.2⟩
  invFun y := ⟨(0, WithLp.ofLp y.val), rfl, y.2⟩
  left_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)) _

/-- The embedded half-space is charted by its coordinates. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace n) (carrier F n) :=
  (coord F n).toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- With its coordinates as the single chart, the embedded half-space is a smooth manifold with
boundary. -/
theorem isManifold :
    letI := chartedSpace F n
    IsManifold (𝓡∂ n) ∞ (carrier F n) :=
  letI := chartedSpace F n
  haveI := (coord F n).toOpenPartialHomeomorph.singleton_hasGroupoid rfl
    (contDiffGroupoid ∞ (𝓡∂ n))
  IsManifold.mk' _ _ _

/-- A point of the embedded half-space lies on its boundary exactly when its first coordinate
vanishes. -/
theorem mem_boundary_iff (x : carrier F n) :
    letI := chartedSpace F n
    x ∈ (𝓡∂ n).boundary (carrier F n) ↔ x.1.2 0 = 0 := by
  let _ := chartedSpace F n
  change (𝓡∂ n).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The boundary of the embedded half-space is its edge. -/
theorem image_boundary :
    letI := chartedSpace F n
    Subtype.val '' (𝓡∂ n).boundary (carrier F n) = edge F n := by
  let _ := chartedSpace F n
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2.1, (mem_boundary_iff F n x).1 hx⟩
  · intro hp
    exact ⟨⟨p, hp.1, hp.2.ge⟩, (mem_boundary_iff F n _).2 hp.2, rfl⟩

/-- The edge lies in the embedded half-space. -/
theorem edge_subset_carrier : edge F n ⊆ carrier F n := fun _ hp => ⟨hp.1, hp.2.ge⟩

/-- The origin lies on the edge. -/
theorem zero_mem_edge : (0 : F × (Fin n → ℝ)) ∈ edge F n := ⟨rfl, rfl⟩

/-- The open half-space `{0} × {f | 0 < f 0}` is not closed in `F × ℝⁿ`. -/
theorem not_isClosed_interior : ¬ IsClosed {p : F × (Fin n → ℝ) | p.1 = 0 ∧ 0 < p.2 0} := by
  intro h
  have hγ : Continuous fun s : ℝ => ((0, s • Pi.single 0 1) : F × (Fin n → ℝ)) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  have h1 := h.preimage hγ
  have h2 : (fun s : ℝ => ((0, s • Pi.single 0 1) : F × (Fin n → ℝ))) ⁻¹'
      {p : F × (Fin n → ℝ) | p.1 = 0 ∧ 0 < p.2 0} = Ioi 0 := by
    ext s
    simp
  rw [h2] at h1
  have h3 := h1.closure_eq
  rw [closure_Ioi] at h3
  have h4 : (0 : ℝ) ∈ Ioi (0 : ℝ) := h3 ▸ (Set.mem_Ici.2 le_rfl)
  exact lt_irrefl (0 : ℝ) h4

section Smooth

variable [NormedSpace ℝ F]

/-- The linear change of coordinates `(u, w) ↦ (w, u)` from `ℝⁿ × F` to `F × ℝⁿ`. -/
def straighten : (EuclideanSpace ℝ (Fin n) × F) ≃L[ℝ] (F × (Fin n → ℝ)) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((ContinuousLinearEquiv.refl ℝ F).prodCongr (EuclideanSpace.equiv (Fin n) ℝ))

/-- The inclusion of the embedded half-space into `F × ℝⁿ` is a smooth embedding. -/
theorem isSmoothEmbedding_val :
    letI := chartedSpace F n
    IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, F × (Fin n → ℝ)) ∞
      (Subtype.val : carrier F n → F × (Fin n → ℝ)) := by
  let _ := chartedSpace F n
  have := isManifold F n
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.subtypeVal⟩
  refine IsImmersionAtOfComplement.mk_of_charts (straighten F n) (chartAt _ x)
    (OpenPartialHomeomorph.refl _) (mem_chart_source _ x) trivial
    (IsManifold.chart_mem_maximalAtlas x) ?_ (fun _ _ => trivial) ?_
  · exact IsManifold.subset_maximalAtlas ((chartedSpaceSelf_atlas).2 rfl)
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    obtain ⟨y, rfl⟩ := hu.2
    simp only [Function.comp_apply, mfld_simps]
    rfl

/-- The embedded half-space is a smooth manifold with boundary, smoothly embedded in `F × ℝⁿ`,
with boundary its edge. -/
theorem exists_chartedSpace :
    ∃ _ : ChartedSpace (EuclideanHalfSpace n) (carrier F n),
      IsManifold (𝓡∂ n) ∞ (carrier F n) ∧
        IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, F × (Fin n → ℝ)) ∞
          (Subtype.val : carrier F n → F × (Fin n → ℝ)) ∧
          Subtype.val '' (𝓡∂ n).boundary (carrier F n) = edge F n :=
  ⟨chartedSpace F n, isManifold F n, isSmoothEmbedding_val F n, image_boundary F n⟩

/-- The embedded half-space is not open in `F × ℝⁿ`. -/
theorem not_isOpen_carrier : ¬ IsOpen (carrier F n) := by
  intro h
  have hc : IsClopen (carrier F n) := ⟨isClosed_carrier F n, h⟩
  have hu := hc.eq_univ ⟨0, rfl, le_rfl⟩
  have hm : ((0, -Pi.single 0 1) : F × (Fin n → ℝ)) ∈ carrier F n := hu ▸ mem_univ _
  have h1 := hm.2
  simp at h1
  linarith

end Smooth

/-- A point of the embedded half-line is determined by its coordinate. -/
theorem carrier_one_ext {p q : F × (Fin 1 → ℝ)} (hp : p ∈ carrier F 1) (hq : q ∈ carrier F 1)
    (h : p.2 0 = q.2 0) : p = q :=
  Prod.ext (hp.1.trans hq.1.symm) (funext fun i => by rwa [Subsingleton.elim i 0])

/-- The edge of the embedded half-line is the origin. -/
theorem edge_one : edge F 1 = {0} := by
  ext p
  constructor
  · intro hp
    exact carrier_one_ext F (edge_subset_carrier F 1 hp) ⟨rfl, le_rfl⟩ hp.2
  · rintro rfl
    exact zero_mem_edge F 1

/-- A family of points of the embedded half-line whose coordinates fill `[0, 1)` does not have
closed range. -/
theorem not_isClosed_range_of_coord_lt {C : Set (F × (Fin 1 → ℝ))} (hC : C = carrier F 1)
    {X : Type*} (f : X → C) (hlt : ∀ x, (f x).1.2 0 < 1)
    (hsurj : ∀ s ∈ Ico (0 : ℝ) 1, ∃ x, (f x).1.2 0 = s) : ¬ IsClosed (range f) := by
  subst hC
  intro h
  have hγ : Continuous fun s : ℝ => ((0, fun _ => s) : F × (Fin 1 → ℝ)) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hT := ((isClosed_carrier F 1).isClosedEmbedding_subtypeVal.isClosedMap _ h).preimage hγ
  have hsub : Ico (0 : ℝ) 1 ⊆ (fun s : ℝ => ((0, fun _ => s) : F × (Fin 1 → ℝ))) ⁻¹'
      (Subtype.val '' range f) := by
    intro s hs
    obtain ⟨x, hx⟩ := hsurj s hs
    exact ⟨f x, mem_range_self x, carrier_one_ext F (f x).2 ⟨rfl, hs.1⟩ hx⟩
  have h1 := closure_minimal hsub hT (closure_Ico (zero_ne_one' ℝ) ▸ right_mem_Icc.2 zero_le_one)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h1
  have h2 := hlt x
  rw [hx] at h2
  exact lt_irrefl (1 : ℝ) h2

section Push

variable {F n}
variable (v : Fin n → ℝ) (hv : v 0 = 0) (a : ℝ) (ha : 0 ≤ a)

/-- The straight push `(x, t) ↦ x + v + a t e₀` of the edge into the embedded half-space, for `v`
parallel to the edge and `a ≥ 0`. -/
def push (p : edge F n × Ico (0 : ℝ) 1) : carrier F n :=
  ⟨(0, p.1.1.2 + v + (a * p.2) • Pi.single 0 1), rfl, by
    have h := p.1.2.2
    simp [h, hv, mul_nonneg ha p.2.2.1]⟩

/-- The second component of the push of `(x, t)` is `x + v + a t e₀`. -/
theorem push_val (p : edge F n × Ico (0 : ℝ) 1) :
    (push v hv a ha p).1.2 = p.1.1.2 + v + (a * p.2) • Pi.single 0 1 := rfl

/-- The coordinate `0` of the push of `(x, t)` is `a * t`. -/
theorem push_coord (p : edge F n × Ico (0 : ℝ) 1) : (push v hv a ha p).1.2 0 = a * p.2 := by
  have h := p.1.2.2
  simp [push, h, hv]

/-- With `v = 0`, the push starts at the point of the edge itself. -/
theorem push_zero (x : edge F n) :
    (push 0 rfl a ha (x, ⟨0, left_mem_Ico.2 zero_lt_one⟩) : F × (Fin n → ℝ)) = x :=
  Prod.ext x.2.1.symm (by simp [push])

/-- The push is continuous. -/
theorem continuous_push : Continuous (push (F := F) v hv a ha) := by
  have h : Continuous fun p : edge F n × Ico (0 : ℝ) 1 => a * (p.2 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  exact Continuous.subtype_mk (continuous_const.prodMk
    (((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).add
      continuous_const).add (h.smul continuous_const))) _

/-- A continuous left inverse of the push, up to the inclusions of its two factors. -/
def retract (y : carrier F n) : (F × (Fin n → ℝ)) × ℝ :=
  ((0, y.1.2 - v - y.1.2 0 • Pi.single 0 1), y.1.2 0 / a)

/-- The map `retract` is continuous. -/
theorem continuous_retract : Continuous (retract (F := F) v a) := by
  have h0 : Continuous fun y : carrier F n => y.1.2 0 :=
    (continuous_apply 0).comp (continuous_snd.comp continuous_subtype_val)
  exact (continuous_const.prodMk (((continuous_snd.comp continuous_subtype_val).sub
    continuous_const).sub (h0.smul continuous_const))).prodMk (h0.div_const a)

/-- For `a > 0`, the map `retract` sends the push of `(x, t)` back to `(x, t)`. -/
theorem retract_push (ha' : 0 < a) (p : edge F n × Ico (0 : ℝ) 1) :
    retract v a (push v hv a ha p) = (p.1.1, (p.2 : ℝ)) := by
  refine Prod.ext (Prod.ext p.1.2.1.symm ?_) ?_
  · change (push v hv a ha p).1.2 - v - (push v hv a ha p).1.2 0 • Pi.single 0 1 = p.1.1.2
    rw [push_coord, push_val]
    abel
  · change (push v hv a ha p).1.2 0 / a = p.2
    rw [push_coord]
    exact mul_div_cancel_left₀ _ ha'.ne'

/-- For `a > 0`, the push is a topological embedding. -/
theorem isEmbedding_push (ha' : 0 < a) : IsEmbedding (push (F := F) v hv a ha) := by
  refine .of_comp (continuous_push v hv a ha) (continuous_retract v a) ?_
  have e : retract v a ∘ push (F := F) v hv a ha = Prod.map Subtype.val Subtype.val :=
    funext fun p => retract_push v hv a ha ha' p
  rw [e]
  exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

/-- The push covers exactly the points of height less than `a`. -/
theorem range_push (ha' : 0 < a) :
    range (push (F := F) v hv a ha) = {y | y.1.2 0 < a} := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    change (push v hv a ha p).1.2 0 < a
    rw [push_coord]
    calc a * (p.2 : ℝ) < a * 1 := mul_lt_mul_of_pos_left p.2.2.2 ha'
      _ = a := mul_one a
  · intro hy
    have hy0 : 0 ≤ y.1.2 0 := y.2.2
    have hx : (y.1.2 - v - y.1.2 0 • Pi.single 0 1 : Fin n → ℝ) 0 = 0 := by
      simp [hv]
    refine ⟨(⟨(0, y.1.2 - v - y.1.2 0 • Pi.single 0 1), rfl, hx⟩,
      ⟨y.1.2 0 / a, div_nonneg hy0 ha'.le, (div_lt_one ha').2 hy⟩), ?_⟩
    refine Subtype.ext (Prod.ext y.2.1.symm ?_)
    rw [push_val]
    change y.1.2 - v - y.1.2 0 • Pi.single 0 1 + v + (a * (y.1.2 0 / a)) • Pi.single 0 1 = y.1.2
    rw [mul_div_cancel₀ _ ha'.ne']
    abel

/-- For `a > 0`, the push is an open embedding. -/
theorem isOpenEmbedding_push (ha' : 0 < a) : IsOpenEmbedding (push (F := F) v hv a ha) :=
  ⟨isEmbedding_push v hv a ha ha', by
    rw [range_push v hv a ha ha']
    exact isOpen_lt ((continuous_apply 0).comp (continuous_snd.comp continuous_subtype_val))
      continuous_const⟩

end Push

end Manifold.EmbeddedHalfSpace
