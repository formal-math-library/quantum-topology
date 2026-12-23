/-
Crossings of the projected edges of a polygonal configuration, and their behaviour in a
continuous family of configurations.
-/
import Canon.Lemmas.Reidemeister.Polygon
import Canon.Lemmas.Reidemeister.PlaneLines
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Crossings of projected edges

A polygonal configuration `v : ι → E` with successor map `next` (see
`Canon.Lemmas.Reidemeister.Polygon`) is looked at through a linear projection `π` of the ambient
space onto the plane and a linear height `z`; for polygons in `ℝ³` these are the vertical
projection and the third coordinate.  The edge that starts at the vertex `v a` is called the edge
`a`.

* `Reidemeister.pdir`: the projected edge vector.
* `Reidemeister.xParam`: the parameter on the edge `a` of the common point of the projected lines
  of the edges `a` and `b`.
* `Reidemeister.Crosses`: the projected edges `a` and `b` cross transversally at interior points.
* `Reidemeister.gap`: the height of the edge `a` above the edge `b` over the common point of the
  projected lines.
* `Reidemeister.ProjDisjoint`: the projected edges `a` and `b` are disjoint.
* `Reidemeister.ProjRegular`: the projection of the configuration has only transversal double
  points, in the interior of the edges.

The statements of this file say that all of this depends continuously on the configuration, so
that in a continuous family of configurations a crossing persists, keeps its sign and its upper
strand, and two crossings on one edge keep their order, for a short time.
-/

open Set Filter Topology Diagram

namespace Reidemeister

/-- The determinant of two plane vectors is continuous. -/
theorem continuous_planeDet :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      planeDet p.1 p.2 := by
  unfold planeDet
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  exact ((h0.comp continuous_fst).mul (h1.comp continuous_snd)).sub
    ((h1.comp continuous_fst).mul (h0.comp continuous_snd))

/-- The determinant of two plane vectors that depend continuously on a parameter is continuous. -/
theorem continuousAt_planeDet_comp {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin 2)} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => planeDet (f y) (g y)) x := by
  have h : ContinuousAt (fun y => (f y, g y)) x := hf.prodMk hg
  exact ContinuousAt.comp (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    planeDet p.1 p.2) continuous_planeDet.continuousAt h

/-- The intersection parameter of two lines that depend continuously on a parameter is continuous
as long as the lines are not parallel. -/
theorem continuousAt_lineParam_comp {X : Type*} [TopologicalSpace X]
    {p d q e : X → EuclideanSpace ℝ (Fin 2)} {x : X} (hp : ContinuousAt p x)
    (hd : ContinuousAt d x) (hq : ContinuousAt q x) (he : ContinuousAt e x)
    (h : planeDet (d x) (e x) ≠ 0) :
    ContinuousAt (fun y => lineParam (p y) (d y) (q y) (e y)) x :=
  (continuousAt_planeDet_comp (hq.sub hp) he).div (continuousAt_planeDet_comp hd he) h

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The projected edge vector of the edge `a`: from the projection of `v a` to the projection of
`v (next a)`. -/
def pdir (next : ι → ι) (v : ι → E) (a : ι) : EuclideanSpace ℝ (Fin 2) :=
  π (v (next a)) - π (v a)

/-- The parameter, on the edge `a`, of the common point of the projected lines of the edges `a`
and `b`. -/
noncomputable def xParam (next : ι → ι) (v : ι → E) (a b : ι) : ℝ :=
  lineParam (π (v a)) (pdir π next v a) (π (v b)) (pdir π next v b)

/-- The projected edges `a` and `b` cross: their directions are independent and the common point
of the two projected lines is an interior point of both edges. -/
def Crosses (next : ι → ι) (v : ι → E) (a b : ι) : Prop :=
  planeDet (pdir π next v a) (pdir π next v b) ≠ 0 ∧
    xParam π next v a b ∈ Ioo (0 : ℝ) 1 ∧ xParam π next v b a ∈ Ioo (0 : ℝ) 1

/-- The height of the edge `a` above the edge `b`, measured over the common point of the two
projected lines. -/
noncomputable def gap (next : ι → ι) (v : ι → E) (a b : ι) : ℝ :=
  z (edgePoint next v a (xParam π next v a b)) - z (edgePoint next v b (xParam π next v b a))

/-- The projected edges `a` and `b` have no common point, end points included. -/
def ProjDisjoint (next : ι → ι) (v : ι → E) (a b : ι) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, π (edgePoint next v a s) ≠ π (edgePoint next v b t)

/-- The projection of the configuration is regular: two different points of the polygons (each
edge being parametrised by the half-open interval, so that every vertex is counted once) have
the same projection only if they are the two points of a crossing of two edges, and no point of
the plane lies on three projected edges.  In particular no edge is vertical, no projected vertex
lies on another projected edge, and projected edges do not overlap. -/
def ProjRegular (next : ι → ι) (v : ι → E) : Prop :=
  (∀ a b, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      π (edgePoint next v a s) = π (edgePoint next v b t) →
        (a = b ∧ s = t) ∨ Crosses π next v a b) ∧
    ∀ a b c, Crosses π next v a b → Crosses π next v a c → b ≠ c →
      xParam π next v a b ≠ xParam π next v a c

variable {π z} {next : ι → ι}

/-- The projection of an edge point. -/
theorem map_edgePoint (v : ι → E) (a : ι) (s : ℝ) :
    π (edgePoint next v a s) = π (v a) + s • pdir π next v a := by
  rw [edgePoint_eq_add, map_add, map_smul, map_sub, pdir]

theorem Crosses.symm {v : ι → E} {a b : ι} (h : Crosses π next v a b) : Crosses π next v b a :=
  ⟨by rw [planeDet_swap]; exact neg_ne_zero.mpr h.1, h.2.2, h.2.1⟩

theorem crosses_comm {v : ι → E} {a b : ι} : Crosses π next v a b ↔ Crosses π next v b a :=
  ⟨Crosses.symm, Crosses.symm⟩

/-- An edge does not cross itself. -/
theorem not_crosses_self (v : ι → E) (a : ι) : ¬ Crosses π next v a a := fun h =>
  h.1 (planeDet_self _)

/-- At a crossing the two edge points given by `xParam` have the same projection. -/
theorem Crosses.map_edgePoint_eq {v : ι → E} {a b : ι} (h : Crosses π next v a b) :
    π (edgePoint next v a (xParam π next v a b)) =
      π (edgePoint next v b (xParam π next v b a)) := by
  rw [map_edgePoint, map_edgePoint]
  exact lineParam_spec h.1

/-- Two edge points with the same projection, on edges with independent projected directions,
have the parameters given by `xParam`. -/
theorem xParam_of_map_edgePoint_eq {v : ι → E} {a b : ι}
    (hd : planeDet (pdir π next v a) (pdir π next v b) ≠ 0) {s t : ℝ}
    (hst : π (edgePoint next v a s) = π (edgePoint next v b t)) :
    s = xParam π next v a b ∧ t = xParam π next v b a := by
  rw [map_edgePoint, map_edgePoint] at hst
  exact lineParam_unique hd hst

/-- Two projected edges cross exactly when their directions are independent and they have a
common point in the interior of both. -/
theorem crosses_iff {v : ι → E} {a b : ι} :
    Crosses π next v a b ↔ planeDet (pdir π next v a) (pdir π next v b) ≠ 0 ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        π (edgePoint next v a s) = π (edgePoint next v b t) := by
  constructor
  · intro h
    exact ⟨h.1, _, h.2.1, _, h.2.2, h.map_edgePoint_eq⟩
  · rintro ⟨hd, s, hs, t, ht, hst⟩
    obtain ⟨rfl, rfl⟩ := xParam_of_map_edgePoint_eq hd hst
    exact ⟨hd, hs, ht⟩

/-- The gap changes sign when the two edges are exchanged. -/
theorem gap_swap (v : ι → E) (a b : ι) : gap π z next v b a = -gap π z next v a b := by
  simp [gap]

/-- In an embedded configuration, seen through a projection and a height that together separate
points, two crossing edges have different heights over their crossing. -/
theorem Crosses.gap_ne_zero {v : ι → E} {a b : ι} (hπz : ∀ x y : E, π x = π y → z x = z y → x = y)
    (hv : IsEmbedded next v) (h : Crosses π next v a b) : gap π z next v a b ≠ 0 := by
  intro h0
  have hab := hv a b _ ⟨h.2.1.1.le, h.2.1.2⟩ _ ⟨h.2.2.1.le, h.2.2.2⟩
    (hπz _ _ h.map_edgePoint_eq (sub_eq_zero.mp h0))
  obtain rfl := hab.1
  exact not_crosses_self v a h

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- The projected edge vectors of a continuous family of configurations are continuous. -/
theorem continuousAt_pdir (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (a : ι) :
    ContinuousAt (fun x => pdir π next (v x) a) x₀ :=
  (π.continuous.continuousAt.comp (hv (next a))).sub (π.continuous.continuousAt.comp (hv a))

/-- The determinant of two projected edge vectors of a continuous family is continuous. -/
theorem continuousAt_planeDet_pdir (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (a b : ι) :
    ContinuousAt (fun x => planeDet (pdir π next (v x) a) (pdir π next (v x) b)) x₀ :=
  continuousAt_planeDet_comp (continuousAt_pdir hv a) (continuousAt_pdir hv b)

/-- The intersection parameter of two projected edges of a continuous family is continuous as
long as the projected directions are independent. -/
theorem continuousAt_xParam (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b : ι}
    (h : planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b) ≠ 0) :
    ContinuousAt (fun x => xParam π next (v x) a b) x₀ :=
  continuousAt_lineParam_comp (π.continuous.continuousAt.comp (hv a)) (continuousAt_pdir hv a)
    (π.continuous.continuousAt.comp (hv b)) (continuousAt_pdir hv b) h

/-- An edge point of a continuous family, at a continuously varying parameter, is continuous. -/
theorem continuousAt_edgePoint (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (a : ι) {s : X → ℝ}
    (hs : ContinuousAt s x₀) : ContinuousAt (fun x => edgePoint next (v x) a (s x)) x₀ := by
  unfold edgePoint
  exact ((continuousAt_const.sub hs).smul (hv a)).add (hs.smul (hv (next a)))

/-- The gap of two edges of a continuous family is continuous as long as the projected
directions are independent. -/
theorem continuousAt_gap (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b : ι}
    (h : planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b) ≠ 0) :
    ContinuousAt (fun x => gap π z next (v x) a b) x₀ := by
  have h' : planeDet (pdir π next (v x₀) b) (pdir π next (v x₀) a) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr h
  exact (z.continuous.continuousAt.comp (continuousAt_edgePoint hv a (continuousAt_xParam hv h))).sub
    (z.continuous.continuousAt.comp (continuousAt_edgePoint hv b (continuousAt_xParam hv h')))

/-- A crossing persists in a continuous family of configurations. -/
theorem Crosses.eventually (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b : ι}
    (h : Crosses π next (v x₀) a b) : ∀ᶠ x in 𝓝 x₀, Crosses π next (v x) a b := by
  have h' : planeDet (pdir π next (v x₀) b) (pdir π next (v x₀) a) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr h.1
  have e1 := (continuousAt_planeDet_pdir (π := π) (next := next) hv a b).eventually_ne h.1
  have e2 := (continuousAt_xParam hv h.1).eventually (isOpen_Ioo.mem_nhds h.2.1)
  have e3 := (continuousAt_xParam hv h').eventually (isOpen_Ioo.mem_nhds h.2.2)
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The order of two crossings on an edge persists in a continuous family. -/
theorem eventually_xParam_lt (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b c : ι}
    (hb : planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b) ≠ 0)
    (hc : planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) c) ≠ 0)
    (h : xParam π next (v x₀) a b < xParam π next (v x₀) a c) :
    ∀ᶠ x in 𝓝 x₀, xParam π next (v x) a b < xParam π next (v x) a c :=
  (continuousAt_xParam hv hb).eventually_lt (continuousAt_xParam hv hc) h

end Family

end Reidemeister
