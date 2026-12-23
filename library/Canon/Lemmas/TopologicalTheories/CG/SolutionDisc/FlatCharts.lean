/-
The charts of a locally flat embedding as charts of submanifolds.
-/
import Canon.Lemmas.TopManifold.FaceGluing
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Topology.Knot.Concordance.TopologicallySlice

/-!
# Charts of locally flat embeddings

A locally flat embedding of a surface in a 4-manifold has, off the part `B` that plays the part of
the boundary, flat charts, and at the points of `B` charts into `[0, ∞) × ℝ³` that carry it onto
the half-plane over the axis and `B` onto the face.

## Main results

* `FarTopology.CG.hasFlatChartAt_of_isLocallyFlatEmbedding`.
* `FarTopology.CG.exists_splitChart_of_isLocallyFlatEmbedding`.
* `FarTopology.CG.hasBoundaryChartAt_of_splitChart`.
-/

open Set Topology TopManifold
open scoped NNReal

noncomputable section

namespace FarTopology.CG

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {B : Set X} {c : S → X}

/-- The model half-space of a locally flat embedding, with the coordinate of index `3` split
off. -/
def lastSplit : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} ≃ₜ ℝ≥0 × (Fin 3 → ℝ) where
  toFun v := (⟨v.1 3, v.2⟩, ![v.1 0, v.1 1, v.1 2])
  invFun p := ⟨WithLp.toLp 2 ![p.2 0, p.2 1, p.2 2, (p.1 : ℝ)], p.1.2⟩
  left_inv v := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
  right_inv p := Prod.ext (NNReal.eq rfl) (funext fun i => by fin_cases i <;> rfl)
  continuous_toFun := Continuous.prodMk (by fun_prop) (continuous_pi fun i => by
    fin_cases i
    · show Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 0
      fun_prop
    · show Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 1
      fun_prop
    · show Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 2
      fun_prop)
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · show Continuous fun p : ℝ≥0 × (Fin 3 → ℝ) => p.2 0
      fun_prop
    · show Continuous fun p : ℝ≥0 × (Fin 3 → ℝ) => p.2 1
      fun_prop
    · show Continuous fun p : ℝ≥0 × (Fin 3 → ℝ) => p.2 2
      fun_prop
    · show Continuous fun p : ℝ≥0 × (Fin 3 → ℝ) => (p.1 : ℝ)
      fun_prop)).subtype_mk _

/-- A homeomorphism of an open set with a space, as a chart. -/
theorem exists_chart_of_homeomorph {H : Type*} [TopologicalSpace H] {U : Set X} (hU : IsOpen U)
    (h : U ≃ₜ H) (hne : U.Nonempty) :
    ∃ Φ : OpenPartialHomeomorph X H, Φ.source = U ∧ ∀ x (hx : x ∈ U), Φ x = h ⟨x, hx⟩ := by
  have : Nonempty U := hne.to_subtype
  set e := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  refine ⟨e.symm.transHomeomorph h, ?_, fun x hx => ?_⟩
  · simp [e]
  · show h (e.symm x) = _
    exact congrArg h (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
      (x := (⟨x, hx⟩ : U)))

/-- Off `B` a locally flat embedding has flat charts. -/
theorem hasFlatChartAt_of_isLocallyFlatEmbedding (hc : IsLocallyFlatEmbedding B c) {p : X}
    (hp : p ∈ range c) (hpB : p ∉ B) : HasFlatChartAt 4 2 (range c) p := by
  obtain ⟨U, hU, hpU, h, him⟩ := (hc.2 p hp).1 hpB
  obtain ⟨Φ, hs, hΦ⟩ := exists_chart_of_homeomorph hU h ⟨p, hpU⟩
  refine ⟨Φ, hs.symm ▸ hpU, image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
  have hx : x ∈ U := hs ▸ hx
  rw [hΦ x hx]
  constructor
  · intro hxc i hi
    have := him.subset ⟨⟨x, hx⟩, hxc, rfl⟩
    fin_cases i <;> simp at hi <;> first | exact this.1 | exact this.2
  · intro hv
    obtain ⟨u, hu, he⟩ := him.superset ⟨hv 2 le_rfl, hv 3 (by decide)⟩
    rwa [h.injective he] at hu

/-- At a point of `B` a locally flat embedding has a chart into `[0, ∞) × ℝ³` that carries it onto
the half-plane over the axis and `B` onto the face, inside any given neighbourhood. -/
theorem exists_splitChart_of_isLocallyFlatEmbedding (hc : IsLocallyFlatEmbedding B c) {p : X}
    (hp : p ∈ range c) (hpB : p ∈ B) {O : Set X} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ)), p ∈ Φ.source ∧ Φ.source ⊆ O ∧
      (∀ x ∈ Φ.source, x ∈ range c ↔ OnAxis (Φ x).2) ∧
      ∀ x ∈ Φ.source, x ∈ B ↔ (Φ x).1 = 0 := by
  obtain ⟨U, hU, hpU, h, him, hB⟩ := (hc.2 p hp).2 hpB
  obtain ⟨Φ, hs, hΦ⟩ := exists_chart_of_homeomorph hU (h.trans lastSplit) ⟨p, hpU⟩
  refine ⟨Φ.restrOpen O hO, ⟨hs.symm ▸ hpU, hpO⟩, fun x hx => hx.2, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hxU : x ∈ U := hs ▸ hx.1
    show _ ↔ OnAxis (Φ x).2
    rw [hΦ x hxU]
    constructor
    · exact fun hxc => him.subset ⟨⟨x, hxU⟩, hxc, rfl⟩
    · intro hv
      obtain ⟨u, hu, he⟩ := him.superset (show h ⟨x, hxU⟩ ∈ _ from hv)
      rwa [h.injective he] at hu
  · have hxU : x ∈ U := hs ▸ hx.1
    show _ ↔ (Φ x).1 = 0
    rw [hΦ x hxU]
    constructor
    · exact fun hxB => NNReal.eq (hB.subset ⟨⟨x, hxU⟩, hxB, rfl⟩)
    · intro hv
      obtain ⟨u, hu, he⟩ := hB.superset
        (show h ⟨x, hxU⟩ ∈ _ from (congrArg NNReal.toReal hv :))
      rwa [h.injective he] at hu

/-- A chart into `[0, ∞) × ℝ³` that carries a set onto the half-plane over the axis is a boundary
chart of the set. -/
theorem hasBoundaryChartAt_of_splitChart {D : Set X} {p : X}
    (Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ))) (hp : p ∈ Φ.source) (h0 : (Φ p).1 = 0)
    (hD : ∀ x ∈ Φ.source, x ∈ D ↔ OnAxis (Φ x).2) : HasBoundaryChartAt 4 2 D p := by
  refine ⟨two_pos, Φ.transHomeomorph halfSplit.symm, hp, ?_,
    image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
  · show (halfSplit.symm (Φ p)).1 0 = 0
    have := congrArg (fun q : ℝ≥0 × (Fin 3 → ℝ) => (q.1 : ℝ)) (halfSplit.apply_symm_apply (Φ p))
    exact this.trans (congrArg NNReal.toReal h0)
  · rw [hD x hx]
    show _ ↔ (halfSplit.symm (Φ x)).1 ∈ coordPlane 4 2
    rw [mem_coordPlane_iff_onAxis]
    show _ ↔ OnAxis (halfSplit (halfSplit.symm (Φ x))).2
    rw [Homeomorph.apply_symm_apply]

end FarTopology.CG
