/-
Three half-planes along a line in a half-space of dimension four.
-/
import Canon.Topology.ThreeManifold.Shadow.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fins

Three half-planes that meet in a line which ends in the boundary of a half-space of dimension four,
in a flat slice, are locally flat, at the end of the line too.

## Main definitions

* `FundamentalShadowLink.fins`: the three half-planes.

## Main results

* `FundamentalShadowLink.exists_flat_chart_fins`.
-/

noncomputable section

open Set Topology SimplePolyhedron

namespace FundamentalShadowLink

/-- Three half-planes along a line in a half-space of dimension four: with the coordinates of
`Wedge.toHalfSpace` the points of height zero at which the least of the three numbers is attained
twice. -/
def fins : Set (EuclideanHalfSpace 4) :=
  {y | y.1 3 = 0 ∧ ∃ i j, i ≠ j ∧ (![y.1 1, y.1 2, 0] : Fin 3 → ℝ) i = ![y.1 1, y.1 2, 0] j ∧
    ∀ k, (![y.1 1, y.1 2, 0] : Fin 3 → ℝ) i ≤ ![y.1 1, y.1 2, 0] k}

/-- The three fins. -/
theorem mem_fins {y : EuclideanHalfSpace 4} : y ∈ fins ↔ y.1 3 = 0 ∧
    (y.1 2 = 0 ∧ 0 ≤ y.1 1 ∨ y.1 1 = 0 ∧ 0 ≤ y.1 2 ∨ y.1 1 = y.1 2 ∧ y.1 1 ≤ 0) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, h, hk⟩
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    fin_cases i <;> fin_cases j <;> simp at hij h h0 h1 h2 <;> simp_all
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨1, 2, by decide, h, by simp [Fin.forall_fin_succ, h, h']⟩
    · exact ⟨0, 2, by decide, h, by simp [Fin.forall_fin_succ, h, h']⟩
    · exact ⟨0, 1, by decide, h, by simp [Fin.forall_fin_succ, ← h, h']⟩

/-- The coordinates of the half-space are continuous. -/
theorem continuous_halfSpace_coord (j : Fin 4) : Continuous fun y : EuclideanHalfSpace 4 => y.1 j :=
  (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val

/-- A chart of the inside of the half-space. -/
def insideChart (c : Fin 3 → ℝ) :
    OpenPartialHomeomorph (EuclideanHalfSpace 4) (univ : Set ((Fin 3 → ℝ) × ℝ)) where
  toFun y := ⟨(![y.1 0 - c 0, y.1 1 - c 1, y.1 2 - c 2], y.1 3), trivial⟩
  invFun w := ⟨WithLp.toLp 2 ![max 0 (w.1.1 0 + c 0), w.1.1 1 + c 1, w.1.1 2 + c 2, w.1.2],
    le_max_left _ _⟩
  source := {y | 0 < y.1 0}
  target := {w | 0 < w.1.1 0 + c 0}
  map_source' y hy := by simpa using hy
  map_target' w hw := (lt_max_of_lt_right hw : 0 < max 0 (w.1.1 0 + c 0))
  left_inv' y hy := by
    refine Subtype.ext (PiLp.ext fun k => ?_)
    have hy : 0 < y.1 0 := hy
    fin_cases k <;> simp [hy.le]
  right_inv' w hw := by
    have hw : 0 < w.1.1 0 + c 0 := hw
    refine Subtype.ext (Prod.ext (funext fun k => ?_) rfl)
    fin_cases k <;> simp [hw.le]
  open_source := isOpen_lt continuous_const (continuous_halfSpace_coord 0)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (Continuous.prodMk (continuous_pi
      fun k => ?_) (continuous_halfSpace_coord 3)) _)
    fin_cases k
    exacts [(continuous_halfSpace_coord 0).sub continuous_const,
      (continuous_halfSpace_coord 1).sub continuous_const,
      (continuous_halfSpace_coord 2).sub continuous_const]
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => ?_)) _)
    fin_cases k
    · exact continuous_const.max (by fun_prop)
    · exact (by fun_prop : Continuous fun w : (univ : Set ((Fin 3 → ℝ) × ℝ)) => w.1.1 1 + c 1)
    · exact (by fun_prop : Continuous fun w : (univ : Set ((Fin 3 → ℝ) × ℝ)) => w.1.1 2 + c 2)
    · exact (by fun_prop : Continuous fun w : (univ : Set ((Fin 3 → ℝ) × ℝ)) => w.1.2)

/-- A chart of the half-space at its boundary. -/
def sideChart (c : ℝ) : EuclideanHalfSpace 4 ≃ₜ {x : (Fin 3 → ℝ) × ℝ | 0 ≤ x.1 1} where
  toFun y := ⟨(![y.1 1 - c, y.1 0, y.1 2], y.1 3), y.2⟩
  invFun w := ⟨WithLp.toLp 2 ![w.1.1 1, w.1.1 0 + c, w.1.1 2, w.1.2], w.2⟩
  left_inv y := Subtype.ext (PiLp.ext fun k => by fin_cases k <;> simp)
  right_inv w := Subtype.ext (Prod.ext (funext fun k => by fin_cases k <;> simp) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun k => ?_)
      (continuous_halfSpace_coord 3)) _
    fin_cases k
    exacts [(continuous_halfSpace_coord 1).sub continuous_const, continuous_halfSpace_coord 0,
      continuous_halfSpace_coord 2]
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact (by fun_prop : Continuous fun w : {x : (Fin 3 → ℝ) × ℝ | 0 ≤ x.1 1} => w.1.1 1)
    · exact (by fun_prop : Continuous fun w : {x : (Fin 3 → ℝ) × ℝ | 0 ≤ x.1 1} => w.1.1 0 + c)
    · exact (by fun_prop : Continuous fun w : {x : (Fin 3 → ℝ) × ℝ | 0 ≤ x.1 1} => w.1.1 2)
    · exact (by fun_prop : Continuous fun w : {x : (Fin 3 → ℝ) × ℝ | 0 ≤ x.1 1} => w.1.2)

/-- The exchange of two fins. -/
def swapFins (a b : ℝ → ℝ → ℝ) (ha : Continuous fun p : ℝ × ℝ => a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ => b p.1 p.2) (haa : ∀ x y, a (a x y) (b x y) = x)
    (hbb : ∀ x y, b (a x y) (b x y) = y) : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 :=
  let f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4 := fun y =>
    ⟨WithLp.toLp 2 ![y.1 0, a (y.1 1) (y.1 2), b (y.1 1) (y.1 2), y.1 3], y.2⟩
  have h : Function.Involutive f := fun y => Subtype.ext (PiLp.ext fun k => by
    fin_cases k <;> simp [f, haa, hbb])
  have hf : Continuous f := by
    have h12 : Continuous fun y : EuclideanHalfSpace 4 => (y.1 1, y.1 2) :=
      (continuous_halfSpace_coord 1).prodMk (continuous_halfSpace_coord 2)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    exacts [continuous_halfSpace_coord 0, ha.comp h12, hb.comp h12, continuous_halfSpace_coord 3]
  { toFun := f, invFun := f, left_inv := h, right_inv := h, continuous_toFun := hf,
    continuous_invFun := hf }

/-- The model of a plane. -/
theorem mem_plane {x : Fin 3 → ℝ} : x ∈ LocalModel.plane.carrier ↔ x 2 = 0 := by
  constructor
  · rintro (⟨t, -, s, -, rfl⟩ | ⟨t, -, s, -, rfl⟩) <;> simp [wing]
  · intro h
    rcases le_total 0 (x 1) with h1 | h1
    · exact .inl ⟨x 0, trivial, x 1, h1, funext fun k => by fin_cases k <;> simp [wing, h]⟩
    · exact .inr ⟨x 0, trivial, -x 1, neg_nonneg.2 h1, funext fun k => by
        fin_cases k <;> simp [wing, h]⟩

/-- The model of a half-plane. -/
theorem mem_boundaryPlane {x : Fin 3 → ℝ} :
    x ∈ LocalModel.boundaryPlane.carrier ↔ x 2 = 0 ∧ 0 ≤ x 1 := by
  constructor
  · rintro ⟨t, -, s, hs, rfl⟩
    simpa [wing] using hs
  · rintro ⟨h, h1⟩
    exact ⟨x 0, trivial, x 1, h1, funext fun k => by fin_cases k <;> simp [wing, h]⟩

/-- The model of a triple line. -/
theorem mem_edge {x : Fin 3 → ℝ} : x ∈ LocalModel.edge.carrier ↔
    x 2 = 0 ∧ 0 ≤ x 1 ∨ x 1 = 0 ∧ 0 ≤ x 2 ∨ x 1 = x 2 ∧ x 1 ≤ 0 := by
  refine mem_iUnion.trans ⟨?_, ?_⟩
  · rintro ⟨k, t, -, s, hs, rfl⟩
    fin_cases k <;> simp [wing, hs]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨0, x 0, trivial, x 1, h', funext fun k => by fin_cases k <;> simp [wing, h]⟩
    · exact ⟨1, x 0, trivial, x 2, h', funext fun k => by fin_cases k <;> simp [wing, h]⟩
    · exact ⟨2, x 0, trivial, -x 1, neg_nonneg.2 h', funext fun k => by
        fin_cases k <;> simp [wing, h]⟩

/-- The fins are locally flat at the point `y`. -/
def IsFlatAt (y : EuclideanHalfSpace 4) : Prop :=
  ∃ (m : LocalModel) (c : ℝ)
    (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)),
    y ∈ e.source ∧ ((e y).1 0 = c ∧ (e y).1 1 = 0 ∧ (e y).1 2 = 0 ∧ (e y).1 3 = 0) ∧
      ∀ z ∈ e.source, e z ∈ m.flatCarrier c ↔ z ∈ fins

/-- The first fin off the line is a flat plane or, in the boundary, a flat half-plane. -/
theorem isFlatAt_of_pos {y : EuclideanHalfSpace 4} (h3 : y.1 3 = 0) (h2 : y.1 2 = 0)
    (h1 : 0 < y.1 1) : IsFlatAt y := by
  have ho : IsOpen {z : EuclideanHalfSpace 4 | 0 < z.1 1} :=
    isOpen_lt continuous_const (continuous_halfSpace_coord 1)
  have hz {z : EuclideanHalfSpace 4} (hz : 0 < z.1 1) : z ∈ fins ↔ z.1 3 = 0 ∧ z.1 2 = 0 := by
    rw [mem_fins]
    refine and_congr_right fun _ => ⟨?_, fun h => .inl ⟨h, hz.le⟩⟩
    rintro (h | h | h) <;> linarith [h.1, h.2]
  let φ : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 :=
    swapFins (fun x _ => y.1 1 - x) (fun _ x => x) (by fun_prop) continuous_snd
      (fun _ _ => sub_sub_cancel _ _) fun _ _ => rfl
  refine ⟨.plane, (φ y).1 0, φ.toOpenPartialHomeomorph.restrOpen _ ho, ⟨trivial, h1⟩,
    ⟨rfl, sub_self (y.1 1), h2, h3⟩, fun z h => Iff.trans ?_ (hz h.2).symm⟩
  have h' : ![(φ z).1 0 - (φ y).1 0, (φ z).1 1, (φ z).1 2] ∈ LocalModel.plane.carrier ↔
      z.1 2 = 0 := mem_plane
  exact (and_congr_left' h').trans and_comm

/-- On the line inside the half-space the fins are a flat triple line. -/
theorem isFlatAt_edge {y : EuclideanHalfSpace 4} (h3 : y.1 3 = 0) (h2 : y.1 2 = 0)
    (h1 : y.1 1 = 0) : IsFlatAt y := by
  refine ⟨.edge, y.1 0, OpenPartialHomeomorph.refl _, trivial, ⟨rfl, h1, h2, h3⟩, fun z _ => ?_⟩
  have h : ![z.1 0 - y.1 0, z.1 1, z.1 2] ∈ LocalModel.edge.carrier ↔
      z.1 2 = 0 ∧ 0 ≤ z.1 1 ∨ z.1 1 = 0 ∧ 0 ≤ z.1 2 ∨ z.1 1 = z.1 2 ∧ z.1 1 ≤ 0 :=
    mem_edge.trans (by simp)
  change ![z.1 0 - y.1 0, z.1 1, z.1 2] ∈ LocalModel.edge.carrier ∧ z.1 3 = 0 ↔ z ∈ fins
  exact (and_congr_left' h).trans (and_comm.trans mem_fins.symm)

/-- Local flatness at the image under a homeomorphism that keeps the fins. -/
theorem IsFlatAt.of_homeomorph {y : EuclideanHalfSpace 4}
    (φ : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4) (hφ : ∀ z, φ z ∈ fins ↔ z ∈ fins)
    (h : IsFlatAt (φ y)) : IsFlatAt y := by
  obtain ⟨m, c, e, he, h0, h⟩ := h
  exact ⟨m, c, φ.toOpenPartialHomeomorph.trans e, ⟨trivial, he⟩, h0,
    fun z hz => (h _ hz.2).trans (hφ z)⟩

/-- The fins are locally flat but at the end of the line in the boundary. -/
theorem exists_flat_chart_fins {y : EuclideanHalfSpace 4} (hy : y ∈ fins) :
    ∃ (m : LocalModel) (c : ℝ)
      (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)),
      y ∈ e.source ∧ ((e y).1 0 = c ∧ (e y).1 1 = 0 ∧ (e y).1 2 = 0 ∧ (e y).1 3 = 0) ∧
        ∀ z ∈ e.source, e z ∈ m.flatCarrier c ↔ z ∈ fins := by
  change IsFlatAt y
  obtain ⟨h3, h'⟩ := mem_fins.1 hy
  by_cases h12 : y.1 1 = 0 ∧ y.1 2 = 0
  · exact isFlatAt_edge h3 h12.2 h12.1
  rcases h' with ⟨h2, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact isFlatAt_of_pos h3 h2 (lt_of_le_of_ne h1 fun h => h12 ⟨h.symm, h2⟩)
  · refine .of_homeomorph (swapFins (fun _ y => y) (fun x _ => x) continuous_snd continuous_fst
      (fun _ _ => rfl) fun _ _ => rfl) (fun z => ?_) (isFlatAt_of_pos h3 h1
        (lt_of_le_of_ne h2 fun h => h12 ⟨h1, h.symm⟩))
    refine mem_fins.trans (Iff.trans ?_ (mem_fins (y := z)).symm)
    show z.1 3 = 0 ∧ (z.1 1 = 0 ∧ 0 ≤ z.1 2 ∨ z.1 2 = 0 ∧ 0 ≤ z.1 1 ∨ z.1 2 = z.1 1 ∧ z.1 2 ≤ 0) ↔ _
    grind
  · refine .of_homeomorph (swapFins (fun x _ => -x) (fun x y => y - x) (by fun_prop) (by fun_prop)
      (fun _ _ => neg_neg _) fun x y => by ring) (fun z => ?_) (isFlatAt_of_pos h3
        (sub_eq_zero.2 h1.symm) (neg_pos.2 (lt_of_le_of_ne h2 fun h => h12 ⟨h, h1 ▸ h⟩)))
    refine mem_fins.trans (Iff.trans ?_ (mem_fins (y := z)).symm)
    show z.1 3 = 0 ∧ (z.1 2 - z.1 1 = 0 ∧ 0 ≤ -z.1 1 ∨ -z.1 1 = 0 ∧ 0 ≤ z.1 2 - z.1 1 ∨
      -z.1 1 = z.1 2 - z.1 1 ∧ -z.1 1 ≤ 0) ↔ _
    grind

end FundamentalShadowLink
