/-
Lemmas only: the data of an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Invariance.Nodal

/-!
# The data of an elliptic crossing

The data asserted by `SkeinsOnBranes.IsEllipticCrossing`, with the curve near
the crossing one at each time and the smoothed one on one side of the crossing
(`SkeinsOnBranes.EllipticData`).  The interior point on the Lagrangian is the origin of the
coordinates, the only point of the crossing curve on the Lagrangian in the chart
(`SkeinsOnBranes.EllipticData.coord_point`, `SkeinsOnBranes.EllipticData.eq_point_of_mem_range`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- The data of an elliptic crossing along the path `γ` at the time `t₀` at the curve `c`. -/
structure EllipticData (S : WeightedScheme B) (γ : ℝ → S.Param) (t₀ : ℝ)
    (c : S.Point) where
  /-- The nodal curve. -/
  nodal : S.Point
  /-- The interior point on the Lagrangian. -/
  point : (S.curve c).carrier
  /-- The times. -/
  times : Set ℝ
  /-- The weight of the nearby curves. -/
  weight : ℤ
  /-- The parameter `g` of the model at each time. -/
  param : ℝ → ℝ
  /-- The weight of the smoothed curves. -/
  smoothWeight : ℤ
  /-- The parameter of the smoothing at each time: it is positive where there is one. -/
  smoothParam : ℝ → ℝ
  /-- The radius of the smoothing at each time. -/
  radius : ℝ → ℝ
  /-- The domains of the charts. -/
  dom : ℝ → Set X
  /-- The charts. -/
  coord : ℝ → X → Fin 3 → ℂ
  /-- The domains as one open set. -/
  region : Set (ℝ × X)
  /-- The open set of the curves near `c`. -/
  near : Set S.Point
  /-- The open set of the curves near the nodal curve. -/
  nearNodal : Set S.Point
  /-- The curve near `c` at each time. -/
  curveAt : ℝ → S.Point
  /-- The smoothed curve where its parameter is positive. -/
  smoothAt : ℝ → S.Point
  smoothSide : smoothParam = param ∧ smoothWeight = weight ∨
    smoothParam = -param ∧ smoothWeight = -weight
  isEmbedded : (S.curve c).IsEmbedded
  point_mem_interior : point ∈ (𝓡∂ 2).interior (S.curve c).carrier
  point_mem_range : (S.curve c).toFun point ∈ range (B.map (S.time (γ t₀)))
  isTransverseOff : (S.curve c).IsTransverseOff B (S.time (γ t₀)) {point}
  isomorphic : (S.curve nodal).IsomorphicWithNodes (S.curve c) {s(point, point)}
  times_mem : times ∈ 𝓝[Icc 0 1] t₀
  mem_times : t₀ ∈ times
  times_subset : times ⊆ Icc 0 1
  continuousOn_param : ContinuousOn param times
  param_mono : StrictMonoOn param times ∨ StrictAntiOn param times
  param_zero : param t₀ = 0
  point_mem : (S.curve c).toFun point ∈ dom t₀
  isOpen_region : IsOpen region
  mem_dom_iff : ∀ t ∈ times, ∀ x, x ∈ dom t ↔ (t, x) ∈ region
  continuousOn_coord : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (coord q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (coord q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
    {q | q.1 ∈ times ∧ (q.1, q.2.proj) ∈ region}
  isAdaptedChart : ∀ t ∈ times, B.IsAdaptedChart (S.time (γ t)) (dom t) (coord t)
  isOpen_near : IsOpen near
  mem_near : c ∈ near
  isOpen_nearNodal : IsOpen nearNodal
  mem_nearNodal : nodal ∈ nearNodal
  inter_moduli : ∀ t ∈ times, near ∩ S.moduli (γ t) = {curveAt t}
  weight_eq : ∀ t ∈ times, t ≠ t₀ → S.weight (γ t) (curveAt t) = weight
  isModelPiece : ∀ t ∈ times, (S.curve (curveAt t)).IsModelPiece (dom t) (coord t) univ
    fun _ : Unit => ellipticBranch (param t)
  inter_nodal_of_neg : ∀ t ∈ times, smoothParam t < 0 → nearNodal ∩ S.moduli (γ t) = ∅
  inter_nodal_self : nearNodal ∩ S.moduli (γ t₀) = {nodal}
  inter_nodal_of_pos : ∀ t ∈ times, 0 < smoothParam t →
    nearNodal ∩ S.moduli (γ t) = {smoothAt t}
  weight_smooth : ∀ t ∈ times, 0 < smoothParam t → S.weight (γ t) (smoothAt t) = smoothWeight
  radius_pos : ∀ t, 0 < radius t
  tendsto_radius : Tendsto radius (𝓝[{t ∈ times | 0 < smoothParam t}] t₀) (𝓝 0)
  isModelPiece_smooth : ∀ t ∈ times, 0 < smoothParam t → (S.curve (smoothAt t)).IsModelPiece (dom t)
    (coord t) (ellipticDomain (radius t)) fun _ : Unit => ellipticSmoothing (radius t)
  eventually_near : ∀ V ∈ 𝓝 c, ∀ᶠ t in 𝓝[times] t₀, near ∩ S.moduli (γ t) ⊆ V
  eventually_nearNodal : ∀ V ∈ 𝓝 nodal, ∀ᶠ t in 𝓝[times] t₀, nearNodal ∩ S.moduli (γ t) ⊆ V
  curveAt_zero : curveAt t₀ = c

variable {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- An elliptic crossing has its data. -/
theorem IsEllipticCrossing.nonempty_data
    (h : IsEllipticCrossing B S.time S.curve S.moduli S.weight γ t₀ c) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Nonempty (EllipticData S γ t₀ c) := by
  obtain ⟨hemb, p, hp, hpL, htr, -, hdeg⟩ := h
  obtain ⟨cv, T, w, w', g, k, ρ, U, Φ, W, Ωu, Ωv, a, b, hside, hiso, hmem, hT, ht₀T, hT1, hg, hmono,
    hg0, hW, hUW, hΦ, hch, hΩu, hcu, hΩv, hcv, ha, hwa, hpa, hneg, hzero, hb, hwb, hρ, hρ0, hpb,
    hlimu, hlimv, ha0⟩ := WeightedScheme.exists_data_of_isStandardDegeneration hdeg ht₀
  exact ⟨⟨cv, p, T, w, g, w', k, ρ, U, Φ, W, Ωu, Ωv, a, b, hside, hemb, hp, hpL.1, htr, hiso, hT,
    ht₀T, hT1, hg, hmono, hg0, hmem p (Sym2.mem_mk_left _ _), hW, hUW, hΦ, hch, hΩu, hcu, hΩv, hcv,
    ha, hwa, hpa, hneg, hzero, hb, hwb, hρ, hρ0, hpb, hlimu, hlimv, ha0⟩⟩

namespace EllipticData

variable (d : EllipticData S γ t₀ c)

/-- The curve near `c` is a curve of its time. -/
theorem curveAt_mem {t : ℝ} (ht : t ∈ d.times) : d.curveAt t ∈ d.near ∩ S.moduli (γ t) :=
  (d.inter_moduli t ht).ge rfl

/-- The smoothed curve is a curve of its time. -/
theorem smoothAt_mem {t : ℝ} (ht : t ∈ d.times) (hg : 0 < d.smoothParam t) :
    d.smoothAt t ∈ d.nearNodal ∩ S.moduli (γ t) :=
  (d.inter_nodal_of_pos t ht hg).ge rfl

/-- The nodal curve is a curve of the time of the crossing. -/
theorem nodal_mem : d.nodal ∈ S.moduli (γ t₀) :=
  (d.inter_nodal_self.ge rfl : d.nodal ∈ d.nearNodal ∩ S.moduli (γ t₀)).2

include d in
/-- The curve `c` is a curve of the time of the crossing. -/
theorem mem_moduli : c ∈ S.moduli (γ t₀) :=
  d.curveAt_zero ▸ (d.curveAt_mem d.mem_times).2

/-- The parameter vanishes at the time of the crossing only. -/
theorem param_ne {t : ℝ} (ht : t ∈ d.times) (hne : t ≠ t₀) : d.param t ≠ 0 := fun h0 =>
  hne ((d.param_mono.elim StrictMonoOn.injOn StrictAntiOn.injOn) ht d.mem_times
    (h0.trans d.param_zero.symm))

/-- The curves near `c` tend to it. -/
theorem tendsto_curveAt : Tendsto d.curveAt (𝓝[d.times] t₀) (𝓝 c) := fun V hV => by
  refine Filter.mem_map.2 ?_
  filter_upwards [d.eventually_near V hV, self_mem_nhdsWithin] with t ht htT
  exact ht (d.curveAt_mem htT)

/-- The smoothed curves tend to the nodal curve. -/
theorem tendsto_smoothAt :
    Tendsto d.smoothAt (𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀) (𝓝 d.nodal) := fun V hV => by
  refine Filter.mem_map.2 ?_
  filter_upwards [(d.eventually_nearNodal V hV).filter_mono (nhdsWithin_mono _ fun t ht => ht.1),
    self_mem_nhdsWithin] with t ht htT
  exact ht (d.smoothAt_mem htT.1 htT.2)

/-- The parameter tends to zero. -/
theorem tendsto_param : Tendsto d.param (𝓝[d.times] t₀) (𝓝 0) :=
  d.param_zero ▸ (d.continuousOn_param t₀ d.mem_times).tendsto

/-- The parameter of the smoothing tends to zero. -/
theorem tendsto_smoothParam : Tendsto d.smoothParam (𝓝[d.times] t₀) (𝓝 0) := by
  rcases d.smoothSide with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact d.tendsto_param
  · exact neg_zero (G := ℝ) ▸ d.tendsto_param.neg

/-- The parameter of the smoothing is monotone. -/
theorem smoothParam_mono :
    StrictMonoOn d.smoothParam d.times ∨ StrictAntiOn d.smoothParam d.times := by
  rcases d.smoothSide with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact d.param_mono
  · exact d.param_mono.symm.imp StrictAntiOn.neg StrictMonoOn.neg

/-- The parameter of the smoothing vanishes at the time of the crossing. -/
theorem smoothParam_zero : d.smoothParam t₀ = 0 := by
  rcases d.smoothSide with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, d.param_zero]

/-- The nodal curve has one less Euler characteristic. -/
theorem smoothedEuler_nodal :
    (S.curve d.nodal).smoothedEuler = (S.curve c).smoothedEuler - 1 :=
  d.isomorphic.smoothedEuler_eq_sub_one d.isEmbedded.1 (Or.inl (Sym2.mk_isDiag_iff.2 rfl))

/-- The nodal curve is not `c`. -/
theorem ne_nodal : c ≠ d.nodal := fun h => by
  have := d.smoothedEuler_nodal
  rw [← h] at this
  omega

/-- The nodal curve is the only one over `c`. -/
theorem nodalOver_eq : S.nodalOver (γ t₀) c = {d.nodal} :=
  S.nodalOver_eq_singleton_of_touchingPoint d.isEmbedded d.isTransverseOff d.nodal_mem d.isomorphic

/-- At the crossing, the curve `c` has one point of the chart on the Lagrangian, the origin. -/
theorem eq_point_of_mem_range {q : (S.curve c).carrier}
    (hq : (S.curve c).toFun q ∈ d.dom t₀)
    (hqL : (S.curve c).toFun q ∈ range (B.map (S.time (γ t₀)))) :
    q = d.point ∧ d.coord t₀ ((S.curve c).toFun q) = 0 := by
  have hpiece := d.isModelPiece t₀ d.mem_times
  rw [d.param_zero, d.curveAt_zero] at hpiece
  obtain ⟨ψ, -, himage, hψ⟩ := hpiece
  have hmodel : ∀ w, d.coord t₀ ((S.curve c).toFun (ψ () w)) = ellipticBranch 0 w :=
    fun w => (hψ ()).2.1 w (mem_univ w)
  have hch := d.isAdaptedChart t₀ d.mem_times
  have key : ∀ q, (S.curve c).toFun q ∈ d.dom t₀ →
      (S.curve c).toFun q ∈ range (B.map (S.time (γ t₀))) →
      q = ψ () 0 ∧ d.coord t₀ ((S.curve c).toFun q) = 0 := fun q hq hqL => by
    obtain ⟨⟨⟩, w, -, rfl⟩ := mem_iUnion.1 (himage.symm ▸
      (show q ∈ (S.curve c).toFun ⁻¹' d.dom t₀ from hq))
    have h := (hch.2.2.2.2.1 _ hq).1 hqL
    simp only [hmodel w] at h
    obtain rfl : w = 0 := by
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [ellipticBranch] at h0 h1 h2
      apply Complex.ext <;> simp <;> linarith
    refine ⟨rfl, ?_⟩
    rw [hmodel 0]
    funext k
    fin_cases k <;> simp [ellipticBranch]
  obtain ⟨h1, h2⟩ := key q hq hqL
  exact ⟨h1.trans (key _ d.point_mem d.point_mem_range).1.symm, h2⟩

/-- The point on the Lagrangian is the origin of the coordinates. -/
theorem coord_point : d.coord t₀ ((S.curve c).toFun d.point) = 0 :=
  (d.eq_point_of_mem_range d.point_mem d.point_mem_range).2

/-- The boundary of `c` is outside the chart. -/
theorem boundary_notMem_dom {q : (S.curve c).carrier}
    (hq : q ∈ (𝓡∂ 2).boundary (S.curve c).carrier) : (S.curve c).toFun q ∉ d.dom t₀ := fun h => by
  obtain ⟨rfl, -⟩ := d.eq_point_of_mem_range h (d.isTransverseOff.1 hq)
  exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary d.point_mem_interior hq

end EllipticData

end SkeinsOnBranes

end
