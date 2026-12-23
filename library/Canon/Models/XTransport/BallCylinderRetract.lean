import Canon.Models.XTransport.BallCylinder
import Canon.Topology.Homotopy.Equiv

open Set Metric unitInterval

namespace XTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bottom and the central line of the cylinder `K × I`, `K × 0 ∪ {c} × I`. -/
def bottomAndAxisIn (K : Set E) (c : E) : Set (K × I) := {p | p.2 = 0 ∨ (p.1 : E) = c}

variable {S : Set E} {c : E} {r : ℝ}

/-- The cylinder retraction as a self-map of `K × I`, `K = S ∩ closedBall c r`. -/
noncomputable def cylRetractIn (hS : Convex ℝ S) (hc : c ∈ S) (hr : 0 < r) :
    C((S ∩ closedBall c r : Set E) × I, (S ∩ closedBall c r : Set E) × I) where
  toFun p := (⟨(cylRetract c hr (p.1, p.2)).1,
    (cylRetract_mapsTo hS hc hr ⟨p.1.2, mem_univ p.2⟩).1⟩, (cylRetract c hr (p.1, p.2)).2)
  continuous_toFun := by
    have h : Continuous fun p : (S ∩ closedBall c r : Set E) × I ↦ cylRetract c hr (p.1, p.2) :=
      (cylRetract c hr).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (Continuous.subtype_mk (continuous_fst.comp h) _).prodMk (continuous_snd.comp h)

/-- The cylinder retraction of `K × I` as a map onto `K × 0 ∪ {c} × I`. -/
noncomputable def cylRetractOnto (hS : Convex ℝ S) (hc : c ∈ S) (hr : 0 < r) :
    C((S ∩ closedBall c r : Set E) × I, bottomAndAxisIn (S ∩ closedBall c r) c) where
  toFun p := ⟨cylRetractIn hS hc hr p, cylRetract_mem c hr (p.1, p.2)⟩
  continuous_toFun := (cylRetractIn hS hc hr).continuous.subtype_mk _

/-- The straight-line deformation restricted to `K × I`, `K = S ∩ closedBall c r`. -/
noncomputable def cylDeformIn (hS : Convex ℝ S) (hc : c ∈ S) (hr : 0 < r)
    (q : I × ((S ∩ closedBall c r : Set E) × I)) : (S ∩ closedBall c r : Set E) × I :=
  (⟨(cylDeform c hr (q.1, (q.2.1, q.2.2))).1,
    (cylDeform_mapsTo hS hc hr q.1 ⟨q.2.1.2, mem_univ q.2.2⟩).1⟩,
    (cylDeform c hr (q.1, (q.2.1, q.2.2))).2)

/-- The restricted deformation is continuous. -/
theorem continuous_cylDeformIn (hS : Convex ℝ S) (hc : c ∈ S) (hr : 0 < r) :
    Continuous (cylDeformIn hS hc hr) := by
  have h : Continuous fun q : I × ((S ∩ closedBall c r : Set E) × I) ↦
      cylDeform c hr (q.1, (q.2.1, q.2.2)) :=
    (cylDeform c hr).continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  exact (Continuous.subtype_mk (continuous_fst.comp h) _).prodMk (continuous_snd.comp h)

/-- The deformation retraction of the cylinder `K × I` onto `K × 0 ∪ {c} × I`, for
`K = S ∩ closedBall c r`, `S` convex, `c ∈ S`, `r > 0`:
`(v, t) ↦ (c + φ • (v - c), max 0 (t - 2d))` and the straight line to it. The convex set,
the centre and the radius are free. -/
noncomputable def ballCylinderDeformationRetraction (hS : Convex ℝ S) (hc : c ∈ S)
    (hr : 0 < r) :
    ContinuousMap.DeformationRetraction (bottomAndAxisIn (S ∩ closedBall c r) c) where
  retraction := cylRetractOnto hS hc hr
  homotopy :=
    { toFun := cylDeformIn hS hc hr
      continuous_toFun := continuous_cylDeformIn hS hc hr
      map_zero_left := fun p ↦ by
        have h := (cylDeform c hr).apply_zero (p.1, p.2)
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2
      map_one_left := fun p ↦ by
        have h := (cylDeform c hr).apply_one (p.1, p.2)
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2
      prop' := fun s p hp ↦ by
        have h := (cylDeform c hr).eq_fst s (x := ((p.1 : E), p.2)) hp
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2 }

/-- `K × 0 ∪ {c} × I` is a deformation retract of `K × I` for `K = S ∩ closedBall c r`,
`S` convex, `c ∈ S`, `r > 0`. -/
theorem ballCylinder_isDeformationRetract (hS : Convex ℝ S) (hc : c ∈ S) (hr : 0 < r) :
    (bottomAndAxisIn (S ∩ closedBall c r) c).IsDeformationRetract :=
  ⟨ballCylinderDeformationRetraction hS hc hr⟩

end XTransport
