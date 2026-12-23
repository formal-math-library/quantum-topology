/-
The exterior of a tube around a knot, with charts along its boundary.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Published5.HalfSpaceChart
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The exterior of a tube

A tube around a knot in a 3-manifold is a map `e` from `S¹ × ℂ` that is a homeomorphism from the
part `|w| < R` onto an open set, for some `R > 1`.  The exterior is the manifold without the image
of `|w| < 1`, and its boundary is the torus `|w| = 1`.

## Main definitions and results

* `Published5.IsTube`: tubes.
* `Published5.IsTube.Exterior`: the exterior of a tube.
* `Published5.IsTube.torus`: the parametrisation of its boundary.
* `Published5.IsTube.exists_chart_torus`: the charts along the boundary.
* `Published5.IsTube.boundary_exterior`: the boundary is the torus.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5

variable {M : Type*} [TopologicalSpace M] {e : Circle × ℂ → M} {R : ℝ}

/-- The map `e` is a tube around the knot of the points `e (z, 0)`: a homeomorphism from the part
`|w| < R` onto an open set, with `R > 1`. -/
structure IsTube (e : Circle × ℂ → M) (R : ℝ) : Prop where
  one_lt : 1 < R
  injOn : InjOn e {p | ‖p.2‖ < R}
  isLocalHomeomorphOn : IsLocalHomeomorphOn e {p | ‖p.2‖ < R}

/-- An open embedding of the product of the circle and the plane is a tube. -/
theorem IsTube.of_isOpenEmbedding (he : IsOpenEmbedding e) : IsTube e 2 where
  one_lt := one_lt_two
  injOn := he.injective.injOn
  isLocalHomeomorphOn x _ := he.isLocalHomeomorph x

/-- The complex exponential function is a local homeomorphism. -/
theorem isLocalHomeomorph_exp : IsLocalHomeomorph Complex.exp :=
  (isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    Complex.isCoveringMap_exp.isLocalHomeomorph

namespace IsTube

/-- The open tube. -/
def openTube (e : Circle × ℂ → M) : Set M := e '' {p | ‖p.2‖ < 1}

/-- The closed tube. -/
def closedTube (e : Circle × ℂ → M) : Set M := e '' {p | ‖p.2‖ ≤ 1}

/-- The exterior of the tube. -/
abbrev Exterior (e : Circle × ℂ → M) : Type _ := ↥(openTube e)ᶜ

omit [TopologicalSpace M] in
theorem openTube_subset_closedTube : openTube e ⊆ closedTube e :=
  image_mono fun p (hp : ‖p.2‖ < 1) => hp.le

variable (he : IsTube e R)
include he

theorem mem_openTube_iff {p : Circle × ℂ} (hp : ‖p.2‖ < R) : e p ∈ openTube e ↔ ‖p.2‖ < 1 := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  rw [← he.injOn (lt_trans hq he.one_lt) hp h]
  exact hq

theorem norm_coe_lt (w : Circle) : ‖(w : ℂ)‖ < R := by
  rw [Circle.norm_coe]
  exact he.one_lt

/-- The boundary torus of the exterior: `z` runs along the knot and `w` around it. -/
def torus (p : Circle × Circle) : Exterior e :=
  ⟨e (p.1, p.2), by
    rw [mem_compl_iff, he.mem_openTube_iff (p := (p.1, (p.2 : ℂ))) (he.norm_coe_lt p.2),
      Circle.norm_coe]
    exact lt_irrefl 1⟩

theorem continuousOn : ContinuousOn e {p | ‖p.2‖ < R} := he.isLocalHomeomorphOn.continuousOn

theorem continuous_torus : Continuous he.torus :=
  Continuous.subtype_mk
    (he.continuousOn.comp_continuous (by fun_prop) fun p => he.norm_coe_lt p.2) _

theorem injective_torus : Function.Injective he.torus := fun p q h => by
  have h1 := he.injOn (he.norm_coe_lt p.2) (he.norm_coe_lt q.2) (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Circle.ext h1.2)

theorem mem_range_torus_iff (x : Exterior e) : x ∈ range he.torus ↔ (x : M) ∈ closedTube e := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2), (Circle.norm_coe p.2).le, rfl⟩
  · rintro ⟨p, hp, h⟩
    have hp1 : ‖p.2‖ = 1 := by
      refine le_antisymm hp (not_lt.1 fun h1 => x.2 ?_)
      rw [← h]
      exact ⟨p, h1, rfl⟩
    exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp1⟩), Subtype.ext h⟩

/-- The coordinates `r`, `a`, `b` of a point near the boundary torus are the logarithm of `|w|`, a
distance along the knot and an angle around it. -/
theorem exists_chart_torus (s ψ : ℝ) :
    ∃ Φ : OpenPartialHomeomorph (Exterior e) (EuclideanHalfSpace 3),
      he.torus (Circle.exp s, Circle.exp ψ) ∈ Φ.source ∧ ∀ y ∈ Φ.source, ∃ r a b : ℝ,
        |a| < 1 ∧ |b| < 1 ∧ r < Real.log R ∧ (y : M) = e (Circle.exp (s + a),
          Complex.exp (r + (ψ + b : ℝ) * Complex.I)) ∧ (Φ y).1 = vector (r, a, b) := by
  have hR : 0 < R := one_pos.trans he.one_lt
  obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_circleExp s
  obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_exp (ψ * Complex.I)
  obtain ⟨e₃, h₃, he₃⟩ := he.isLocalHomeomorphOn (Circle.exp s, Circle.exp ψ) (he.norm_coe_lt _)
  let B : ℝ × ℝ × ℝ ≃ₜ ℝ × ℂ :=
    { toFun := fun q => (s + q.2.1, (q.1 : ℂ) + ((ψ + q.2.2 : ℝ) : ℂ) * Complex.I)
      invFun := fun q => (q.2.re, q.1 - s, q.2.im - ψ)
      left_inv := fun q => by simp
      right_inv := fun q => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U : Set (ℝ × ℝ × ℝ) := {q | q.1 < Real.log R} ∩ {q | |q.2.1| < 1} ∩ {q | |q.2.2| < 1}
  have hU : IsOpen U := ((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
  let E := ((B.toOpenPartialHomeomorph.trans (e₁.prod e₂)).trans e₃).restrOpen U hU
  have hE : ∀ q, E q = e (Circle.exp (s + q.2.1),
      Complex.exp ((q.1 : ℂ) + ((ψ + q.2.2 : ℝ) : ℂ) * Complex.I)) := fun q => by
    show e₃ (e₁ _, e₂ _) = _
    rw [← he₁, ← he₂, ← he₃]
    rfl
  have hnorm : ∀ q : ℝ × ℝ × ℝ,
      ‖Complex.exp ((q.1 : ℂ) + ((ψ + q.2.2 : ℝ) : ℂ) * Complex.I)‖ = Real.exp q.1 := fun q => by
    rw [Complex.norm_exp]
    simp
  have hA : ∀ q ∈ E.source, E q ∈ (openTube e)ᶜ ↔ 0 ≤ q.1 := fun q hq => by
    have h2 : Real.exp q.1 < R := (Real.lt_log_iff_exp_lt hR).1 hq.2.1.1
    rw [hE, mem_compl_iff, he.mem_openTube_iff (by rw [hnorm]; exact h2), hnorm, not_lt,
      Real.one_le_exp_iff]
  have hB : B (0, 0, 0) = (s, (ψ : ℂ) * Complex.I) := Prod.ext (by simp [B]) (by simp [B])
  have h0 : (0, 0, 0) ∈ E.source := by
    refine ⟨⟨⟨mem_univ _, ?_⟩, ?_⟩, ⟨⟨Real.log_pos he.one_lt, by simp⟩, by simp⟩⟩
    · show B (0, 0, 0) ∈ (e₁.prod e₂).source
      rw [hB]
      exact ⟨h₁, h₂⟩
    · show (e₁.prod e₂) (B (0, 0, 0)) ∈ e₃.source
      rw [hB]
      show (e₁ s, e₂ (ψ * Complex.I)) ∈ e₃.source
      rw [← he₁, ← he₂, ← Circle.coe_exp]
      exact h₃
  have htorus : ((he.torus (Circle.exp s, Circle.exp ψ) : Exterior e) : M) = E (0, 0, 0) := by
    rw [hE]
    simp only [torus, add_zero, Complex.ofReal_zero, zero_add]
    rw [Circle.coe_exp]
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_halfSpace_chart E hA
    (a := he.torus (Circle.exp s, Circle.exp ψ)) (by rw [htorus]; exact E.map_source h0)
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  obtain ⟨q, hq, hqy, hv⟩ := hΦ' y hy
  exact ⟨q.1, q.2.1, q.2.2, hq.2.1.2, hq.2.2, hq.2.1.1, by rw [← hqy, hE], hv⟩

theorem isOpen_openTube : IsOpen (openTube e) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp1 : ‖p.2‖ < 1 := hp
  obtain ⟨f, hf, hef⟩ := he.isLocalHomeomorphOn p (hp1.trans he.one_lt)
  have hopen : IsOpen {p : Circle × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have h := Filter.image_mem_map (m := e) (hopen.mem_nhds hp)
  rwa [hef, f.map_nhds_eq hf, ← hef] at h

/-- The exterior of a tube in a compact manifold is compact. -/
theorem compactSpace_exterior [CompactSpace M] : CompactSpace (Exterior e) :=
  isCompact_iff_compactSpace.1 he.isOpen_openTube.isClosed_compl.isCompact

variable [T2Space M]

theorem isClosed_closedTube : IsClosed (closedTube e) := by
  have h : closedTube e = e '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
    rw [closedTube]
    congr 1
    ext p
    exact ⟨fun hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, fun hp =>
      mem_closedBall_zero_iff.1 hp.2⟩
  rw [h]
  exact ((isCompact_univ.prod (isCompact_closedBall 0 1)).image_of_continuousOn
    (he.continuousOn.mono fun p hp => (mem_closedBall_zero_iff.1 hp.2).trans_lt he.one_lt)).isClosed

/-- The part of the exterior off the boundary torus is open in the manifold. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding
    fun x : ↥(closedTube e)ᶜ =>
    (⟨x, fun h => x.2 (openTube_subset_closedTube h)⟩ : Exterior e) := by
  have hval : IsOpenEmbedding (Subtype.val : ↥(closedTube e)ᶜ → M) :=
    he.isClosed_closedTube.isOpen_compl.isOpenEmbedding_subtypeVal
  refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk continuous_subtype_val _)
    continuous_subtype_val hval.isEmbedding, ?_⟩
  have hr : range (fun x : ↥(closedTube e)ᶜ =>
      (⟨x, fun h => x.2 (openTube_subset_closedTube h)⟩ : Exterior e)) =
      Subtype.val ⁻¹' (closedTube e)ᶜ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hr]
  exact he.isClosed_closedTube.isOpen_compl.preimage continuous_subtype_val

/-- A flat surface of the manifold is flat in the exterior, off the boundary torus. -/
theorem hasFlatChartAt_exterior {G : Set M} {S : Set (Exterior e)}
    (hS : ∀ y : Exterior e, y ∈ S ↔ (y : M) ∈ G) {x : Exterior e} (hx : (x : M) ∉ closedTube e)
    (h : HasFlatChartAt 3 2 G (x : M)) : HasFlatChartAt 3 2 S x := by
  have hval : IsOpenEmbedding (Subtype.val : ↥(closedTube e)ᶜ → M) :=
    he.isClosed_closedTube.isOpen_compl.isOpenEmbedding_subtypeVal
  refine HasFlatChartAt.of_isOpenEmbedding (x := (⟨x, hx⟩ : ↥(closedTube e)ᶜ))
    he.isOpenEmbedding_inclusion (HasFlatChartAt.of_image_of_isOpenEmbedding hval ?_)
  have himage : Subtype.val '' ((fun x : ↥(closedTube e)ᶜ =>
      (⟨x, fun h => x.2 (openTube_subset_closedTube h)⟩ : Exterior e)) ⁻¹' S) =
      G ∩ (closedTube e)ᶜ := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hS _).1 hv, v.2⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy'⟩, (hS _).2 hy, rfl⟩
  rw [himage]
  exact h.inter_isOpen he.isClosed_closedTube.isOpen_compl hx

/-- The boundary of the exterior is the torus, if the manifold is closed. -/
theorem boundary_exterior (hM : boundary 3 M = ∅) : boundary 3 (Exterior e) = range he.torus := by
  ext x
  constructor
  · intro hx
    by_contra hxt
    have hx' : (x : M) ∉ closedTube e := fun h => hxt ((he.mem_range_torus_iff x).2 h)
    have h1 : (⟨x, hx'⟩ : ↥(closedTube e)ᶜ) ∈ boundary 3 ↥(closedTube e)ᶜ :=
      (mem_boundary_iff_of_isOpenEmbedding he.isOpenEmbedding_inclusion _).1 hx
    have h2 := (mem_boundary_iff_of_isOpenEmbedding
      he.isClosed_closedTube.isOpen_compl.isOpenEmbedding_subtypeVal _).2 h1
    rw [hM] at h2
    exact h2
  · rintro ⟨⟨z, w⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨Φ, hΦ, h⟩ := he.exists_chart_torus s ψ
    obtain ⟨r, a, b, ha, hb, hr, hy, hv⟩ := h _ hΦ
    refine ⟨Φ, hΦ, ?_⟩
    rw [hv]
    show r = 0
    have h2 := he.injOn (he.norm_coe_lt (Circle.exp ψ)) (x₂ := (_, _)) (by
      show ‖Complex.exp _‖ < R
      rw [Complex.norm_exp]
      simpa using (Real.lt_log_iff_exp_lt (one_pos.trans he.one_lt)).1 hr) hy
    have h3 := congrArg (fun p : Circle × ℂ => ‖p.2‖) h2
    simp only [Circle.norm_coe, Complex.norm_exp] at h3
    have h4 : ((r : ℂ) + ((ψ + b : ℝ) : ℂ) * Complex.I).re = r := by simp
    rw [h4, eq_comm, Real.exp_eq_one_iff] at h3
    exact h3

/-- The boundary torus, as the whole boundary. -/
def boundaryTorus (hM : boundary 3 M = ∅) : Circle × Circle ≃ₜ boundary 3 (Exterior e) :=
  (show Continuous (Equiv.ofBijective (fun p => (⟨he.torus p,
      he.boundary_exterior hM ▸ mem_range_self p⟩ : boundary 3 (Exterior e)))
      ⟨fun p q h => he.injective_torus (congrArg Subtype.val h), fun x => by
        obtain ⟨p, hp⟩ := (he.boundary_exterior hM).le x.2
        exact ⟨p, Subtype.ext hp⟩⟩) from
    Continuous.subtype_mk he.continuous_torus _).homeoOfEquivCompactToT2

end IsTube

end Published5
