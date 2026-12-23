import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationWellPointed
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# The realisation does not depend on the refinement

A path of refinements gives a homotopy coherent diagram of reduced cylinders on wedges of
spheres. Either end includes into it by a deformable inclusion, so the homotopy colimits of the
two ends are based homotopy equivalent: in dimensions above that of the cube the realisation
depends on the functor alone.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

namespace RefinementPath

variable {n k : ℕ} {F : BurnsideCubeFunctor n}

/-- The topology at a vertex, the object being written as an option. -/
local instance vertexTopology (v : CubeVertex n) :
    TopologicalSpace (SpatialRefinement.diagramSpace F k (some v)) :=
  SpatialRefinement.diagramTopology (CubePlus.vertex v)

/-- The topology at the added object, written as an option. -/
local instance starTopology : TopologicalSpace (SpatialRefinement.diagramSpace F k (none : Option
    (CubeVertex n))) :=
  SpatialRefinement.diagramTopology CubePlus.star

/-- The parameter at an end of the interval. -/
def endPoint (e : Bool) : I := if e then 1 else 0

/-- Identifies the points of a cylinder over the base point. -/
def CylinderRel (x : CubePlus n)
    (a b : SpatialRefinement.diagramSpace F k x × I) : Prop :=
  a.1 = SpatialRefinement.diagramBase x ∧ b.1 = SpatialRefinement.diagramBase x

/-- The reduced cylinder on the space of the diagram of a refinement at an object. -/
abbrev Cylinder (F : BurnsideCubeFunctor n) (k : ℕ) (x : CubePlus n) : Type :=
  Quot (CylinderRel (F := F) (k := k) x)

/-- The base point of a reduced cylinder. -/
def cylinderBase (x : CubePlus n) : Cylinder F k x :=
  Quot.mk _ (SpatialRefinement.diagramBase x, 0)

/-- The point of a reduced cylinder given by a point and a parameter. -/
theorem mk_base (x : CubePlus n) (s : I) :
    (Quot.mk _ (SpatialRefinement.diagramBase x, s) : Cylinder F k x) = cylinderBase x :=
  Quot.sound ⟨rfl, rfl⟩

/-- A path of refinements with jointly continuous boxes gives jointly continuous maps. -/
theorem continuous_diagramMap {r : I → SpatialRefinement F k}
    (hr : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w),
      Continuous fun q : I × (Fin m → I) => (r q.1).boxes hc q.2) :
    ∀ {x y : CubePlus n} {m : ℕ} {c : Fin m → CubePlus n} (hc : IsChainBetween x c y),
      Continuous fun q : (I × (Fin m → I)) × SpatialRefinement.diagramSpace F k x =>
        (r q.1.1).diagramMap hc (q.1.2, q.2)
  | some _, some _, _, _, hc =>
    SphereWedge.continuous_boxMap_family F.tgt (hr (CubePlus.isChainBetween_toVertex hc))
  | some _, none, _, _, _ => continuous_const
  | none, none, _, _, _ => continuous_const
  | none, some _, _, _, hc => absurd hc.1 CubePlus.not_lt_star

/-- The maps of the diagram of cylinders, on representatives. -/
def cylinderMapAux (r : I → SpatialRefinement F k) {x y : CubePlus n} {m : ℕ}
    {c : Fin m → CubePlus n} (hc : IsChainBetween x c y) (t : Fin m → I) :
    Cylinder F k x → Cylinder F k y :=
  Quot.lift (fun q => Quot.mk _ ((r q.2).diagramMap hc (t, q.1), q.2)) (by
    rintro ⟨p, s⟩ ⟨p', s'⟩ ⟨rfl, rfl⟩
    refine Quot.sound ⟨?_, ?_⟩
    · exact (r s).diagram.map_base hc t
    · exact (r s').diagram.map_base hc t)

/-- The homotopy coherent diagram of reduced cylinders of a path of refinements. -/
def diagram (r : I → SpatialRefinement F k)
    (hr : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w),
      Continuous fun q : I × (Fin m → I) => (r q.1).boxes hc q.2) :
    HomotopyCoherentDiagram (CubePlus n) where
  space := Cylinder F k
  topologicalSpace := fun _ => inferInstance
  base := cylinderBase
  map {x y m c} hc := ⟨fun q => cylinderMapAux r hc q.1 q.2, by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp ?_)
    exact ((continuous_diagramMap hr hc).comp (((continuous_snd.comp continuous_snd).prodMk
      continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩
  map_base {x y m c} hc t :=
    Quot.sound ⟨(r 0).diagram.map_base hc t, rfl⟩
  map_one {x y m c} hc i t ht p := by
    induction p using Quot.ind with
    | mk p =>
      exact congrArg (fun q => (Quot.mk _ (q, p.2) : Cylinder F k y))
        ((r p.2).diagram.map_one hc i t ht p.1)
  map_zero {x y m c} hc i t ht p := by
    induction p using Quot.ind with
    | mk p =>
      exact congrArg (fun q => (Quot.mk _ (q, p.2) : Cylinder F k y))
        ((r p.2).diagram.map_zero hc i t ht p.1)

/-- The inclusion of an end. -/
def incl (e : Bool) (x : CubePlus n) :
    C(SpatialRefinement.diagramSpace F k x, Cylinder F k x) :=
  ⟨fun p => Quot.mk _ (p, endPoint e),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩

/-- The projection of a reduced cylinder. -/
def retr (x : CubePlus n) : C(Cylinder F k x, SpatialRefinement.diagramSpace F k x) :=
  ⟨Quot.lift Prod.fst fun _ _ h => h.1.trans h.2.symm, continuous_quot_lift _ continuous_fst⟩

/-- A point of the cylinder is in the copy of an end iff its parameter is that end or it is the
base point. -/
theorem mem_range_incl {e : Bool} {x : CubePlus n}
    {q : SpatialRefinement.diagramSpace F k x × I} :
    (Quot.mk _ q : Cylinder F k x) ∈ range (incl e x) ↔
      q.2 = endPoint e ∨ q.1 = SpatialRefinement.diagramBase x := by
  constructor
  · rintro ⟨p, hp⟩
    let P : SpatialRefinement.diagramSpace F k x × I → Prop :=
      fun a => a.2 = endPoint e ∨ a.1 = SpatialRefinement.diagramBase x
    have hP : ∀ a b, CylinderRel x a b → P a = P b := fun a b h =>
      (eq_true (.inr h.1)).trans (eq_true (.inr h.2 : P b)).symm
    exact (congrArg (Quot.lift P hP) hp).mp (.inl rfl)
  · rintro (h | h)
    · exact ⟨q.1, congrArg (Quot.mk _) (Prod.ext rfl h.symm)⟩
    · exact ⟨q.1, Quot.sound ⟨h, h⟩⟩

/-- The copy of each end is closed in the cylinder. -/
theorem isClosed_range_incl (e : Bool) :
    ∀ x : CubePlus n, IsClosed (range (incl (F := F) (k := k) e x))
  | some v => by
    refine (isQuotientMap_quot_mk (r := CylinderRel (some v))).isClosed_preimage.1 ?_
    have h : Quot.mk (CylinderRel (F := F) (k := k) (some v)) ⁻¹' range (incl e (some v)) =
        {q | q.2 = endPoint e} ∪ {q | q.1 = SphereWedge.base} :=
      ext fun q => mem_range_incl
    refine (congrArg IsClosed h).mpr ?_
    exact (isClosed_eq continuous_snd continuous_const).union
      (SphereWedge.isClosed_base.preimage continuous_fst)
  | none => by
    have h : range (incl (F := F) (k := k) e (none : CubePlus n)) = univ :=
      eq_univ_of_forall (Quot.ind fun _ => mem_range_incl.2 (.inr rfl))
    exact (congrArg IsClosed h).mpr isClosed_univ

/-- The distance of a parameter from an end. -/
def fromEnd (e : Bool) (s : I) : I := if e then σ s else s

/-- The distance from an end is continuous. -/
theorem continuous_fromEnd (e : Bool) : Continuous (fromEnd e) := by
  cases e
  · exact continuous_id
  · exact unitInterval.continuous_symm

/-- Measuring twice from the same end gives the parameter back. -/
theorem fromEnd_fromEnd (e : Bool) (s : I) : fromEnd e (fromEnd e s) = s := by
  cases e <;> simp [fromEnd]

/-- The distance from an end vanishes only at it. -/
theorem fromEnd_eq_zero {e : Bool} {s : I} : fromEnd e s = 0 ↔ s = endPoint e := by
  cases e <;> simp [fromEnd, endPoint]

/-- The largest centred coordinate of a point of a product of two cubes. -/
def radius {m : ℕ} (t : Fin m → I) (p : Fin k → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Option (Fin m ⊕ Fin k) =>
    i.elim 0 fun i => |2 * ((Sum.elim t p i : I) : ℝ) - 1|

/-- The radius is at most `1`. -/
theorem radius_le_one {m : ℕ} (t : Fin m → I) (p : Fin k → I) : radius t p ≤ 1 := by
  refine Finset.sup'_le _ _ ?_
  rintro (_ | i) -
  · exact zero_le_one
  · exact abs_le.2 ⟨by linarith [(Sum.elim t p i).2.1], by linarith [(Sum.elim t p i).2.2]⟩

/-- The radius is `1` on the boundary of the product of cubes. -/
theorem radius_eq_one {m : ℕ} {t : Fin m → I} {p : Fin k → I}
    (h : ∃ i, Sum.elim t p i = 0 ∨ Sum.elim t p i = 1) : radius t p = 1 := by
  refine le_antisymm (radius_le_one t p) ?_
  obtain ⟨i, hi⟩ := h
  refine le_of_eq_of_le ?_ (Finset.le_sup' (fun i : Option (Fin m ⊕ Fin k) => i.elim 0 fun i =>
    |2 * ((Sum.elim t p i : I) : ℝ) - 1|) (Finset.mem_univ (some i)))
  rcases hi with hi | hi <;> simp only [Option.elim, hi] <;> norm_num

/-- The radius is continuous. -/
theorem continuous_radius (m : ℕ) :
    Continuous fun q : (Fin m → I) × (Fin k → I) => radius q.1 q.2 := by
  refine Continuous.finset_sup'_apply _ fun i _ => ?_
  rcases i with _ | i | i
  · exact continuous_const
  · simp only [Option.elim, Sum.elim_inl]; fun_prop
  · simp only [Option.elim, Sum.elim_inr]; fun_prop

/-- The factor by which the push from `(centre, 2)` scales at time `τ`. -/
def scale {m : ℕ} (e : Bool) (τ : I) (t : Fin m → I) (p : Fin k → I) (s : I) : ℝ :=
  1 + (τ : ℝ) * (2 / max (2 * radius t p) (2 - (fromEnd e s : ℝ)) - 1)

/-- The scale factor is continuous in all its arguments. -/
theorem continuous_scale (e : Bool) (m : ℕ) :
    Continuous fun q : (I × (Fin m → I)) × ((Fin k → I) × I) =>
      scale e q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hr : Continuous fun q : (I × (Fin m → I)) × ((Fin k → I) × I) => radius q.1.2 q.2.1 :=
    (continuous_radius m).comp
      (f := fun q : (I × (Fin m → I)) × ((Fin k → I) × I) => (q.1.2, q.2.1))
      ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hs : Continuous fun q : (I × (Fin m → I)) × ((Fin k → I) × I) =>
      (fromEnd e q.2.2 : ℝ) :=
    continuous_subtype_val.comp ((continuous_fromEnd e).comp (continuous_snd.comp continuous_snd))
  have hτ : Continuous fun q : (I × (Fin m → I)) × ((Fin k → I) × I) => (q.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hmax : Continuous fun q : (I × (Fin m → I)) × ((Fin k → I) × I) =>
      max (2 * radius q.1.2 q.2.1) (2 - (fromEnd e q.2.2 : ℝ)) :=
    ((continuous_const (y := (2 : ℝ))).mul hr).max ((continuous_const (y := (2 : ℝ))).sub hs)
  have hne : ∀ q : (I × (Fin m → I)) × ((Fin k → I) × I),
      max (2 * radius q.1.2 q.2.1) (2 - (fromEnd e q.2.2 : ℝ)) ≠ 0 := fun q => by
    have := (fromEnd e q.2.2).2.2
    exact (lt_max_of_lt_right (by linarith : (0 : ℝ) < 2 - (fromEnd e q.2.2 : ℝ))).ne'
  exact (continuous_const (y := (1 : ℝ))).add
    (hτ.mul (((continuous_const (y := (2 : ℝ))).div hmax hne).sub
      (continuous_const (y := (1 : ℝ)))))

/-- Nothing is scaled at time `0`, on the boundary of the cubes, or at the end. -/
theorem scale_eq_one {m : ℕ} {e : Bool} {τ : I} {t : Fin m → I} {p : Fin k → I} {s : I}
    (h : τ = 0 ∨ (∃ i, Sum.elim t p i = 0 ∨ Sum.elim t p i = 1) ∨ s = endPoint e) :
    scale e τ t p s = 1 := by
  rcases h with rfl | h | h
  · simp [scale]
  · have := (fromEnd e s).2.1
    rw [scale, radius_eq_one h, max_eq_left (by linarith)]
    norm_num
  · have := radius_le_one t p
    rw [scale, fromEnd_eq_zero.2 h, Set.Icc.coe_zero, max_eq_right (by linarith)]
    norm_num

/-- A coordinate scaled about the centre of the unit interval. -/
def scaleCoord (μ : ℝ) (a : I) : I := projIcc 0 1 zero_le_one ((μ * (2 * (a : ℝ) - 1) + 1) / 2)

/-- Scaling a coordinate by `1` does nothing. -/
theorem scaleCoord_one (a : I) : scaleCoord 1 a = a := by
  rw [scaleCoord, show ((1 : ℝ) * (2 * (a : ℝ) - 1) + 1) / 2 = a by ring, projIcc_val]

/-- A parameter pushed away from the point at distance `2` beyond an end. -/
def scaleParam (e : Bool) (μ : ℝ) (s : I) : I :=
  fromEnd e (projIcc 0 1 zero_le_one (2 - μ * (2 - (fromEnd e s : ℝ))))

/-- Scaling the parameter by `1` does nothing. -/
theorem scaleParam_one (e : Bool) (s : I) : scaleParam e 1 s = s := by
  rw [scaleParam, one_mul, sub_sub_cancel, projIcc_val, fromEnd_fromEnd]

/-- The push of a cube times a cylinder on a cube, on representatives. -/
def pushCube {v : CubeVertex n} {m : ℕ} (e : Bool) (τ : I) (t : Fin m → I) (a : F.obj v)
    (p : Fin k → I) (s : I) : (Fin m → I) × Cylinder F k (some v) :=
  (fun i => scaleCoord (scale e τ t p s) (t i),
    Quot.mk _ (SphereWedge.mk a (fun i => scaleCoord (scale e τ t p s) (p i)),
      scaleParam e (scale e τ t p s) s))

/-- Where the scale is `1` the push is the identity. -/
theorem pushCube_of_scale_eq_one {v : CubeVertex n} {m : ℕ} {e : Bool} {τ : I} {t : Fin m → I}
    {a : F.obj v} {p : Fin k → I} {s : I} (h : scale e τ t p s = 1) :
    pushCube e τ t a p s = (t, Quot.mk _ (SphereWedge.mk a p, s)) := by
  simp only [pushCube, h, scaleCoord_one, scaleParam_one]
  rfl

/-- The push keeps the boundary of the sphere at the base point. -/
theorem pushCube_boundary {v : CubeVertex n} {m : ℕ} (e : Bool) (τ : I) (t : Fin m → I)
    (a : F.obj v) {p : Fin k → I} (s : I) (hp : ∃ i, p i = 0 ∨ p i = 1) :
    pushCube e τ t a p s = (t, cylinderBase (some v)) := by
  obtain ⟨i, hi⟩ := hp
  rw [pushCube_of_scale_eq_one (scale_eq_one (.inr (.inl ⟨.inr i, hi⟩))),
    SphereWedge.mk_eq_base ⟨i, hi⟩]
  exact Prod.ext rfl (mk_base (some v) s)

/-- At time `1` the push ends on the boundary of the cube or in the end of the cylinder. -/
theorem pushCube_one {v : CubeVertex n} {m : ℕ} (e : Bool) (t : Fin m → I) (a : F.obj v)
    (p : Fin k → I) (s : I) :
    (∃ i, (pushCube e 1 t a p s).1 i = 0 ∨ (pushCube e 1 t a p s).1 i = 1) ∨
      (pushCube e 1 t a p s).2 ∈ range (incl e (some v)) := by
  have hs := (fromEnd e s).2
  have hμ : scale e 1 t p s = 2 / max (2 * radius t p) (2 - (fromEnd e s : ℝ)) := by
    simp [scale]
  rcases le_total (2 - (fromEnd e s : ℝ)) (2 * radius t p) with h | h
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      fun i : Option (Fin m ⊕ Fin k) => i.elim 0 fun i => |2 * ((Sum.elim t p i : I) : ℝ) - 1|
    change radius t p = _ at hi
    have hpos : 0 < radius t p := by linarith [hs.2]
    rcases i with _ | i
    · exact absurd hi (by simpa using hpos.ne')
    rw [max_eq_left h] at hμ
    replace hμ : scale e 1 t p s = 1 / radius t p := by rw [hμ]; field_simp
    have hcoord : scaleCoord (scale e 1 t p s) (Sum.elim t p i) = 0 ∨
        scaleCoord (scale e 1 t p s) (Sum.elim t p i) = 1 := by
      simp only [Option.elim] at hi
      rcases (abs_eq hpos.le).1 hi.symm with h' | h' <;> simp only [scaleCoord, hμ, h']
      · right
        rw [one_div_mul_cancel hpos.ne']
        exact projIcc_of_right_le _ (by norm_num)
      · left
        rw [mul_neg, one_div_mul_cancel hpos.ne']
        exact projIcc_of_le_left _ (by norm_num)
    rcases i with i | i
    · exact .inl ⟨i, hcoord⟩
    · exact .inr (mem_range_incl.2 (.inr (SphereWedge.mk_eq_base ⟨i, hcoord⟩)))
  · refine .inr (mem_range_incl.2 (.inl ?_))
    rw [max_eq_right h] at hμ
    show scaleParam e (scale e 1 t p s) s = endPoint e
    rw [← fromEnd_eq_zero, scaleParam, fromEnd_fromEnd, hμ,
      div_mul_cancel₀ _ (by linarith [hs.2]), sub_self]
    exact projIcc_left _

/-- The push of a cube times a cylinder over a vertex, before passing to the cylinder. -/
def pushWedge {v : CubeVertex n} {m : ℕ} (e : Bool) (q : I × (Fin m → I)) (s : I) :
    SphereWedge k (F.obj v) → (Fin m → I) × Cylinder F k (some v) :=
  Quot.lift (Sum.elim (fun z => pushCube e q.1 q.2 z.1 z.2 s)
    fun _ => (q.2, cylinderBase (some v))) (by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact pushCube_boundary e q.1 q.2 z.1 s hz)

/-- The push over a vertex is continuous. -/
theorem continuous_pushWedge {v : CubeVertex n} (e : Bool) (m : ℕ) :
    Continuous fun q : (I × (Fin m → I)) × (SphereWedge k (F.obj v) × I) =>
      pushWedge e q.1 q.2.2 q.2.1 := by
  have h : Continuous fun q : ((I × (Fin m → I)) × I) × SphereWedge k (F.obj v) =>
      pushWedge e q.1.1 q.1.2 q.2 := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have hcomp : (fun q : ((I × (Fin m → I)) × I) × ((Σ _ : F.obj v, Fin k → I) ⊕ PUnit.{1}) =>
        pushWedge e q.1.1 q.1.2 (Quot.mk _ q.2)) =
        Sum.elim
          ((fun w : Σ _ : F.obj v, (Fin k → I) × ((I × (Fin m → I)) × I) =>
              pushCube e w.2.2.1.1 w.2.2.1.2 w.1 w.2.1 w.2.2.2) ∘
            Homeomorph.sigmaProdDistrib ∘ Homeomorph.prodComm _ _)
          (fun z : ((I × (Fin m → I)) × I) × PUnit.{1} => (z.1.1.2, cylinderBase (some v))) ∘
            Homeomorph.prodSumDistrib := by
      funext ⟨q, z⟩
      rcases z with z | z <;> rfl
    rw [hcomp]
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    refine continuous_sumElim.2 ⟨?_, ((continuous_snd.comp continuous_fst).comp
      continuous_fst).prodMk continuous_const⟩
    refine Continuous.comp ?_ ((Homeomorph.continuous _).comp (Homeomorph.continuous _))
    refine continuous_sigma fun a => ?_
    have hμ : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        scale e w.2.1.1 w.2.1.2 w.1 w.2.2 :=
      (continuous_scale e m).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hcoord : ∀ {f : (Fin k → I) × ((I × (Fin m → I)) × I) → I}, Continuous f →
        Continuous fun w => scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (f w) := fun {f} hf => by
      have h2 : Continuous fun w => 2 * (f w : ℝ) - 1 :=
        ((continuous_const (y := (2 : ℝ))).mul (continuous_subtype_val.comp hf)).sub
          (continuous_const (y := (1 : ℝ)))
      have h3 : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
          (scale e w.2.1.1 w.2.1.2 w.1 w.2.2 * (2 * (f w : ℝ) - 1) + 1) / 2 :=
        ((hμ.mul h2).add (continuous_const (y := (1 : ℝ)))).div_const 2
      exact (continuous_projIcc (h := zero_le_one)).comp h3
    have ht : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) => fun i =>
        scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (w.2.1.2 i) :=
      continuous_pi fun i => hcoord (((continuous_apply i).comp continuous_snd).comp
        (continuous_fst.comp continuous_snd))
    have hp : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) => fun i =>
        scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (w.1 i) :=
      continuous_pi fun i => hcoord ((continuous_apply i).comp continuous_fst)
    have hd : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        (fromEnd e w.2.2 : ℝ) :=
      continuous_subtype_val.comp ((continuous_fromEnd e).comp
        (continuous_snd.comp continuous_snd))
    have hq : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        2 - scale e w.2.1.1 w.2.1.2 w.1 w.2.2 * (2 - (fromEnd e w.2.2 : ℝ)) :=
      (continuous_const (y := (2 : ℝ))).sub (hμ.mul ((continuous_const (y := (2 : ℝ))).sub hd))
    have hs' : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        scaleParam e (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) w.2.2 :=
      (continuous_fromEnd e).comp (f := fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        projIcc 0 1 zero_le_one (2 - scale e w.2.1.1 w.2.1.2 w.1 w.2.2 *
          (2 - (fromEnd e w.2.2 : ℝ)))) ((continuous_projIcc (h := zero_le_one)).comp hq)
    have hw : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        (SphereWedge.mk a (fun i => scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (w.1 i)) :
          SphereWedge k (F.obj v)) :=
      (SphereWedge.continuous_mk a).comp (f := fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        fun i => scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (w.1 i)) hp
    have hwm : Continuous fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        (Quot.mk _ (SphereWedge.mk a (fun i => scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2)
          (w.1 i)), scaleParam e (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) w.2.2) :
          Cylinder F k (some v)) :=
      continuous_quot_mk.comp (f := fun w : (Fin k → I) × ((I × (Fin m → I)) × I) =>
        (SphereWedge.mk a (fun i => scaleCoord (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) (w.1 i)),
          scaleParam e (scale e w.2.1.1 w.2.1.2 w.1 w.2.2) w.2.2)) (hw.prodMk hs')
    exact ht.prodMk hwm
  exact h.comp (f := fun q : (I × (Fin m → I)) × (SphereWedge k (F.obj v) × I) =>
      ((q.1, q.2.2), q.2.1))
    (((continuous_fst).prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd))

/-- The push of a cube times a cylinder. -/
def push (e : Bool) : ∀ (x : CubePlus n) (m : ℕ),
    C(I × ((Fin m → I) × Cylinder F k x), (Fin m → I) × Cylinder F k x)
  | some v, m => ⟨fun q => Quot.lift (fun z => pushWedge e (q.1, q.2.1) z.2 z.1) (by
      rintro ⟨_, s⟩ ⟨_, s'⟩ ⟨rfl, rfl⟩
      rfl) q.2.2, by
      have h : Continuous fun q : (I × (Fin m → I)) × Cylinder F k (some v) =>
          Quot.lift (fun z => pushWedge e q.1 z.2 z.1) (by
            rintro ⟨_, s⟩ ⟨_, s'⟩ ⟨rfl, rfl⟩
            rfl) q.2 :=
        isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_pushWedge e m)
      exact h.comp (f := fun q : I × ((Fin m → I) × Cylinder F k (some v)) =>
          ((q.1, q.2.1), q.2.2))
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩
  | none, _ => ContinuousMap.snd

/-- The inclusion of an end of a path of refinements is deformable. -/
def deformableInclusion (r : I → SpatialRefinement F k)
    (hr : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w),
      Continuous fun q : I × (Fin m → I) => (r q.1).boxes hc q.2) (e : Bool) :
    HomotopyCoherentDiagram.DeformableInclusion (r (endPoint e)).diagram (diagram r hr) where
  incl := incl e
  retr := retr
  retr_incl _ _ := rfl
  incl_base x := mk_base x _
  natural _ _ _ := rfl
  isClosed_range := isClosed_range_incl e
  push := push e
  push_zero := by
    rintro (_ | v) m ⟨t, y⟩
    · rfl
    induction y using Quot.ind with
    | mk y =>
      obtain ⟨w, s⟩ := y
      induction w using Quot.ind with
      | mk w =>
        rcases w with ⟨a, p⟩ | u
        · exact pushCube_of_scale_eq_one (scale_eq_one (.inl rfl))
        · exact Prod.ext rfl (mk_base (some v) s).symm
  push_fix := by
    rintro (_ | v) m τ ⟨t, y⟩ h
    · rfl
    induction y using Quot.ind with
    | mk y =>
      obtain ⟨w, s⟩ := y
      induction w using Quot.ind with
      | mk w =>
        rcases w with ⟨a, p⟩ | u
        · rcases h with ⟨i, hi⟩ | h
          · exact pushCube_of_scale_eq_one (scale_eq_one (.inr (.inl ⟨.inl i, hi⟩)))
          · rcases mem_range_incl.1 h with h | h
            · exact pushCube_of_scale_eq_one (scale_eq_one (.inr (.inr h)))
            · by_cases hp : ∃ i, p i = 0 ∨ p i = 1
              · refine (pushCube_boundary e τ t a s hp).trans (Prod.ext rfl ?_)
                exact (Quot.sound ⟨h, rfl⟩ :
                  (Quot.mk _ (SphereWedge.mk a p, s) : Cylinder F k (some v)) =
                    cylinderBase (some v)).symm
              · refine absurd ?_ hp
                let P : (Σ _ : F.obj v, Fin k → I) ⊕ PUnit.{1} → Prop :=
                  Sum.elim (fun z => ∃ i, z.2 i = 0 ∨ z.2 i = 1) (fun _ => True)
                have hP : ∀ a b, SphereWedge.Rel k _ a b → P a = P b := by
                  rintro _ _ ⟨z, rfl, rfl, hz⟩
                  exact eq_true hz
                exact (congrArg (Quot.lift P hP) h).mpr trivial
        · exact Prod.ext rfl (mk_base (some v) s).symm
  push_one := by
    rintro (_ | v) m ⟨t, y⟩
    · right
      induction y using Quot.ind with
      | mk y => exact (mem_range_incl (q := y)).2 (.inr rfl)
    induction y using Quot.ind with
    | mk y =>
      obtain ⟨w, s⟩ := y
      induction w using Quot.ind with
      | mk w =>
        rcases w with ⟨a, p⟩ | u
        · exact pushCube_one e t a p s
        · exact .inr (mem_range_incl.2 (.inr rfl))

end RefinementPath

variable {n k : ℕ} {F : BurnsideCubeFunctor n}

/-- In a dimension above that of the cube, the homotopy colimits of the diagrams of two spatial
refinements of the same functor are based homotopy equivalent. -/
theorem SpatialRefinement.areBasedHomotopyEquivalent_hocolim (hk : n < k)
    (r r' : SpatialRefinement F k) :
    AreBasedHomotopyEquivalent (HomotopyCoherentDiagram.Hocolim.basePoint r.diagram)
      (HomotopyCoherentDiagram.Hocolim.basePoint r'.diagram) := by
  obtain ⟨p, h₀, h₁, hp⟩ := r.exists_path r' hk
  have he₀ : p (RefinementPath.endPoint false) = r := h₀
  have he₁ : p (RefinementPath.endPoint true) = r' := h₁
  rw [← he₀, ← he₁]
  exact (RefinementPath.deformableInclusion p hp false).areBasedHomotopyEquivalent.trans
    (RefinementPath.deformableInclusion p hp true).areBasedHomotopyEquivalent.symm

end Canon.LinkHomology

end
