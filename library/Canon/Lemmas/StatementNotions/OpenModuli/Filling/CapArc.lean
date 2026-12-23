/-
The half circles around the half discs of a capped surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCapped
import Canon.Lemmas.StatementNotions.OpenModuli.StripArcs

/-!
# Half circles around half discs

The half circles around a half disc of a capped surface have one class. It is the class of the arc
of a strip of the surface without the half discs that runs out of the surface towards the half disc.

## Main definitions

* `StatementNotions.OpenModuli.CappedSurface.capArc`: the half circles.

## Main results

* `StatementNotions.OpenModuli.Strip.map_mk_arc`: the class of the arc of a strip.
* `StatementNotions.OpenModuli.CappedSurface.mk_capArc`: the half circles have one class.
-/

open Set Topology Manifold HalfPlanePolar
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The class of the arc of a strip is that of each half circle in the strip. -/
theorem Strip.map_mk_arc {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace T] {B : Set T} {f : C(S, T)} (hf : MapsTo f ((𝓡∂ 2).boundary S) B)
    (κ : Strip S) {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 8) {δ : Arcs B}
    (h : ∀ t : I, f (κ.toFun (annulusPoint (t, r) ⟨t.2, hr⟩)) = δ.1 t) :
    ArcClass.map f hf (.mk κ.arc) = .mk δ := by
  let γ : Arcs ((𝓡∂ 2).boundary halfAnnulus) :=
    ⟨⟨fun t => annulusPoint (t, r) ⟨t.2, hr⟩, ((contDiff_point.continuous.comp
      (by fun_prop)).subtype_mk _).subtype_mk _⟩,
      annulusPoint_mem_boundary ⟨(0 : I).2, hr⟩ (.inl rfl),
      annulusPoint_mem_boundary ⟨(1 : I).2, hr⟩ (.inr rfl)⟩
  have hγ : ∀ t, direction (γ.1 t) = t := fun t =>
    (Prod.ext_iff.1 (polar_point t.2 (one_pos.trans hr.1))).1
  have h1 : (.mk middleArc : ArcClass ((𝓡∂ 2).boundary halfAnnulus)) = .mk γ :=
    mk_eq_mk_of_direction ((direction_middlePoint 0).trans (hγ 0).symm)
      ((direction_middlePoint 1).trans (hγ 1).symm)
  refine (congrArg (fun A => ArcClass.map f hf (mapArcs κ.isLocalDiffeomorph A)) h1).trans ?_
  exact congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext h))

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

/-- The half circle of radius `r` around a half disc. -/
def capArc (i : ι) (r : Ici (1 : ℝ)) : Arcs M.free :=
  ⟨⟨fun t => M.cap i ⟨point (t, r), point_nonneg t.2 (zero_le_one.trans r.2)⟩,
    (M.isLocalDiffeomorph_cap i).contMDiff.continuous.comp
      ((contDiff_point.continuous.comp (by fun_prop)).subtype_mk _)⟩, by
    have h : ∀ t : I, 1 ≤ ‖point (t, (r : ℝ))‖ := fun t =>
      r.2.trans_eq (norm_point (p := (t, r)) t.2 (one_pos.trans_le r.2)).symm
    simp only [ContinuousMap.coe_mk, cap_mem_free]
    exact ⟨⟨by simp [point], h 0⟩, by simp [point], h 1⟩⟩

/-- The half circles around a half disc have one class. -/
theorem mk_capArc (i : ι) (r r' : Ici (1 : ℝ)) :
    (.mk (M.capArc i r) : ArcClass M.free) = .mk (M.capArc i r') := by
  let R : I → Ici (1 : ℝ) := fun s => ⟨(1 - s) * r + s * r',
    (convex_Ici 1) r.2 r'.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  have h0 : R 0 = r := Subtype.ext (by simp [R])
  have h1 : R 1 = r' := Subtype.ext (by simp [R])
  refine ArcClass.mk_eq_mk_of_homotopy ⟨fun q => (M.capArc i (R q.1)).1 q.2, ?_⟩
    (fun t => congrArg (fun r => (M.capArc i r).1 t) h0)
    (fun t => congrArg (fun r => (M.capArc i r).1 t) h1) fun s => (M.capArc i (R s)).2
  exact (M.isLocalDiffeomorph_cap i).contMDiff.continuous.comp
    ((contDiff_point.continuous.comp (by fun_prop)).subtype_mk _)

end CappedSurface

end StatementNotions.OpenModuli
