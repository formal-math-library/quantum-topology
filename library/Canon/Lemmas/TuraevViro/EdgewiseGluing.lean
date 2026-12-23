/-
Glued tetrahedra whose gluings keep the numbers of the vertices, and a two-sided example.
-/
import Canon.Lemmas.FundamentalGroup.CircleDisplacementClass
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Mathlib.Data.Set.Card

/-!
# Gluings that keep the numbers of the vertices

When every gluing map is the identity, the barycentric coordinates of a point do not depend on
the tetrahedron carrying it; hence every tetrahedron is embedded. The doubled tetrahedron is one
example. Another is `TuraevViro.eightTetrahedra`: eight tetrahedra with four vertices, which has a
map to the circle that is not null-homotopic.

## Main definitions

* `TuraevViro.GluedTetrahedra.pointOf`: the point of a tetrahedron.
* `TuraevViro.GluedTetrahedra.cyclicEdges`: the edges `01`, `12`, `23`, `30` of one tetrahedron.
* `TuraevViro.eightTetrahedra`, `TuraevViro.eightAngle`: the example and its map to the circle.
-/

noncomputable section

namespace TuraevViro

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The point of a space with the barycentric coordinates `x` in the tetrahedron `t`. -/
abbrev pointOf (t : T.Tet) (x : truncatedTetrahedron (T.ideal t)) : M :=
  T.homeo (Quot.mk _ ⟨t, x⟩)

/-- The sides of the square `0 1 2 3`. -/
def cyclicSides : Set TetEdge :=
  {s | s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}}

/-- The edges `01`, `12`, `23`, `30` of the tetrahedron `t`. -/
def cyclicEdges (t : T.Tet) : Set T.Edge :=
  T.edge t '' cyclicSides

variable {T} (hT : ∀ f, T.perm f = 1)

include hT

/-- Glued points have the same coordinates. -/
theorem coords_eq_of_pointOf_eq {t u : T.Tet} {x : truncatedTetrahedron (T.ideal t)}
    {y : truncatedTetrahedron (T.ideal u)} (h : T.pointOf t x = T.pointOf u y) :
    (x : Fin 4 → ℝ) = y :=
  QuotInvariant.apply_eq_of_mk_eq (r := GlueStep T.side T.perm T.ideal)
    (f := fun p => (p.2 : Fin 4 → ℝ))
    (fun p q ⟨f, _, _, _, h⟩ => by rw [h, hT f]; rfl) (T.homeo.injective h)

/-- Every tetrahedron is embedded. -/
theorem injective_pointOf (t : T.Tet) : Function.Injective (T.pointOf t) :=
  fun _ _ h => Subtype.ext (coords_eq_of_pointOf_eq hT h)

/-- Glued edges have the same numbers. -/
theorem tetEdge_eq_of_edge_eq {t u : T.Tet} {s r : TetEdge} (h : T.edge t s = T.edge u r) :
    s = r :=
  QuotInvariant.apply_eq_of_mk_eq (r := T.EdgeStep) (f := fun p => p.2)
    (fun p q ⟨f, _, _, _, h⟩ => Subtype.ext (by rw [h, hT f]; exact Finset.image_id.symm)) h

/-- When the vertices with one number are all glued together, every vertex lies on exactly two
edges of the square `0 1 2 3` of a tetrahedron `t₀`. -/
theorem ncard_cyclicEdges (t₀ : T.Tet)
    (hv : ∀ t a (x : truncatedTetrahedron (T.ideal t)) (x₀ : truncatedTetrahedron (T.ideal t₀)),
      (x : Fin 4 → ℝ) = Pi.single a 1 → (x₀ : Fin 4 → ℝ) = Pi.single a 1 →
        T.pointOf t x = T.pointOf t₀ x₀)
    (hI : ∀ t a, ¬T.ideal t a) (t : T.Tet) (a : Fin 4) (x : truncatedTetrahedron (T.ideal t))
    (hx : (x : Fin 4 → ℝ) = Pi.single a 1) :
    {e ∈ T.cyclicEdges t₀ | T.pointOf t x ∈ {p | ∃ (u : T.Tet) (s : TetEdge)
      (y : truncatedTetrahedron (T.ideal u)), T.edge u s = e ∧
        (∀ b ∉ s.1, (y : Fin 4 → ℝ) b = 0) ∧ T.pointOf u y = p}}.ncard = 2 := by
  have hset : {e ∈ T.cyclicEdges t₀ | T.pointOf t x ∈ {p | ∃ (u : T.Tet) (s : TetEdge)
      (y : truncatedTetrahedron (T.ideal u)), T.edge u s = e ∧
        (∀ b ∉ s.1, (y : Fin 4 → ℝ) b = 0) ∧ T.pointOf u y = p}} =
      T.edge t₀ '' {s | s ∈ cyclicSides ∧ a ∈ s.1} := by
    ext e
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, u, r, y, he, hy, hp⟩
      obtain rfl := tetEdge_eq_of_edge_eq hT he
      refine ⟨r, ⟨hs, ?_⟩, rfl⟩
      by_contra ha
      have := hy a ha
      rw [coords_eq_of_pointOf_eq hT hp, hx, Pi.single_eq_same] at this
      exact one_ne_zero this
    · rintro ⟨s, ⟨hs, ha⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, ?_⟩
      let x₀ : truncatedTetrahedron (T.ideal t₀) :=
        ⟨Pi.single a 1, hx ▸ x.2.1, fun b hb => absurd hb (hI t₀ b)⟩
      refine ⟨t₀, s, x₀, rfl, fun b hb => Pi.single_eq_of_ne (fun hba => ?_) _, ?_⟩
      · exact hb (hba ▸ ha)
      · exact (hv t a x x₀ hx rfl).symm
  have hinj : Function.Injective (T.edge t₀) := fun _ _ h => tetEdge_eq_of_edge_eq hT h
  have hF : {s : TetEdge | s ∈ cyclicSides ∧ a ∈ s.1} = ↑((Finset.univ : Finset TetEdge).filter
      fun s => (s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}) ∧ a ∈ s.1) := by
    ext s
    simp [cyclicSides]
  rw [hset, Set.ncard_image_of_injective _ hinj, hF, Set.ncard_coe_finset]
  fin_cases a <;> decide

end GluedTetrahedra

/-- The partner of a tetrahedron across its side opposite to a vertex. -/
def eightPartner : Fin 4 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6], ![1, 0, 4, 6, 2, 7, 3, 5], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![5, 7, 3, 2, 6, 0, 4, 1]]

/-- The four tetrahedra at which the faces of one colour begin. -/
def eightStart : Fin 4 → Fin 4 → Fin 8 :=
  ![![0, 2, 4, 6], ![0, 2, 3, 5], ![0, 1, 4, 5], ![0, 1, 2, 4]]

/-- The two sides of a face of the eight tetrahedra. -/
def eightEnd (p : (Fin 4 × Fin 4) × Bool) : Fin 8 :=
  if p.2 then eightPartner p.1.1 (eightStart p.1.1 p.1.2) else eightStart p.1.1 p.1.2

/-- The sides of the eight tetrahedra. -/
def eightSide : (Fin 4 × Fin 4) × Bool ≃ Fin 8 × Fin 4 :=
  Equiv.ofBijective (fun p => (eightEnd p, p.1.1)) (by decide)

/-- The space glued from eight tetrahedra with four vertices. -/
abbrev EightSpace : Type :=
  GluedSpace eightSide (fun _ => 1) fun (_ : Fin 8) (_ : Fin 4) => False

/-- Eight tetrahedra glued by maps that keep the numbers of the vertices. -/
@[reducible] def eightTetrahedra : GluedTetrahedra EightSpace where
  Tet := Fin 8
  Face := Fin 4 × Fin 4
  side := eightSide
  perm _ := 1
  perm_apex _ := rfl
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The two copies of a vertex on the two sides of a face are glued. -/
theorem eight_vertex_step (t : Fin 8) (i a : Fin 4) (hia : i ≠ a)
    (x : truncatedTetrahedron fun _ : Fin 4 => False) (hx : (x : Fin 4 → ℝ) = Pi.single a 1) :
    eightTetrahedra.pointOf t x = eightTetrahedra.pointOf (eightPartner i t) x := by
  have hk : ∀ i t, ∃ k, (eightStart i k = t ∧ eightEnd ((i, k), true) = eightPartner i t) ∨
      (eightStart i k = eightPartner i t ∧ eightEnd ((i, k), true) = t) := by decide
  have hx0 : (x : Fin 4 → ℝ) i = 0 := by rw [hx, Pi.single_eq_of_ne hia]
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hk i t
  · exact congrArg _ (Quot.sound ⟨(i, k), h1.symm, hx0, h2.symm, rfl⟩)
  · exact (congrArg _ (Quot.sound ⟨(i, k), h1.symm, hx0, h2.symm, rfl⟩)).symm

/-- A walk to the tetrahedron `0` through sides that contain a vertex. -/
def eightWalk : Fin 4 → Fin 8 → List (Fin 4) :=
  ![![[], [1], [2], [2, 1], [1, 2], [3], [1, 2, 1], [3, 1]],
    ![[], [0], [2], [2, 0], [0, 3], [3], [0, 3, 0], [3, 0]],
    ![[], [0], [1, 0, 3], [1, 0, 3, 0], [0, 3], [3], [0, 3, 0], [3, 0]],
    ![[], [0], [2], [2, 0], [1, 2], [0, 1, 2], [1, 2, 0], [0, 1, 2, 0]]]

/-- All vertices with one number are glued together. -/
theorem eight_vertex_eq (t : Fin 8) (a : Fin 4) (x x₀ : truncatedTetrahedron fun _ : Fin 4 => False)
    (hx : (x : Fin 4 → ℝ) = Pi.single a 1) (hx₀ : (x₀ : Fin 4 → ℝ) = Pi.single a 1) :
    eightTetrahedra.pointOf t x = eightTetrahedra.pointOf (0 : Fin 8) x₀ := by
  obtain rfl : x = x₀ := Subtype.ext (hx.trans hx₀.symm)
  have hw : ∀ a t, (eightWalk a t).foldl (fun u i => eightPartner i u) t = 0 ∧
      ∀ i ∈ eightWalk a t, i ≠ a := by decide
  have key : ∀ (l : List (Fin 4)) (u : Fin 8), (∀ i ∈ l, i ≠ a) →
      eightTetrahedra.pointOf u x =
        eightTetrahedra.pointOf (l.foldl (fun v i => eightPartner i v) u) x := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      intro u h
      rw [eight_vertex_step u i a (h i List.mem_cons_self) x hx, List.foldl_cons]
      exact ih _ fun j hj => h j (List.mem_cons_of_mem _ hj)
  rw [key _ t (hw a t).2, (hw a t).1]

/-- Heights of the vertices, which differ by a constant across every face. -/
def eightHeight : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![0, 0, 0, -1],
    ![0, 1, 1, 0], ![0, 0, 0, -1]]

/-- Across a face the heights differ by a constant. -/
theorem eightHeight_sub (f : Fin 4 × Fin 4) (a : Fin 4) (ha : a ≠ f.1) :
    eightHeight (eightEnd (f, true)) a - eightHeight (eightEnd (f, false)) a =
      eightHeight (eightEnd (f, true)) (f.1 + 1) - eightHeight (eightEnd (f, false)) (f.1 + 1) := by
  revert f a
  decide

/-- A turn for each unit of height. -/
def eightTurns (p : Σ _ : Fin 8, truncatedTetrahedron fun _ : Fin 4 => False) : ℝ :=
  2 * Real.pi * ∑ a, (p.2 : Fin 4 → ℝ) a * eightHeight p.1 a

/-- The map of the eight tetrahedra to the circle, affine on each tetrahedron. -/
def eightAngle : C(EightSpace, Circle) :=
  ⟨Quot.lift (fun p => Circle.exp (eightTurns p)) (by
      rintro ⟨t, x⟩ ⟨u, y⟩ ⟨f, ht, hx, hu, hy⟩
      have hy' : (y : Fin 4 → ℝ) = (x : Fin 4 → ℝ) := hy.trans (by rfl)
      change t = eightEnd (f, false) at ht
      change u = eightEnd (f, true) at hu
      change (x : Fin 4 → ℝ) f.1 = 0 at hx
      subst ht hu
      generalize hc : eightHeight (eightEnd (f, true)) (f.1 + 1) -
        eightHeight (eightEnd (f, false)) (f.1 + 1) = c
      have h : ∀ a, (x : Fin 4 → ℝ) a * (eightHeight (eightEnd (f, true)) a : ℝ) =
          (x : Fin 4 → ℝ) a * eightHeight (eightEnd (f, false)) a +
            (x : Fin 4 → ℝ) a * (c : ℝ) := by
        intro a
        by_cases ha : a = f.1
        · simp [ha, hx]
        · rw [← hc, ← eightHeight_sub f a ha]
          push_cast
          ring
      have hs : ∑ a, (x : Fin 4 → ℝ) a = 1 := x.2.1.2
      simp only [eightTurns, hy', Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib,
        ← Finset.sum_mul, hs, one_mul, mul_add, Circle.exp_add]
      rw [mul_comm (2 * Real.pi) (c : ℝ), Circle.exp_int_mul_two_pi, mul_one]),
    continuous_quot_lift _ (continuous_sigma fun t => Circle.exp.continuous.comp (by
      change Continuous fun x : truncatedTetrahedron (fun _ : Fin 4 => False) =>
        2 * Real.pi * ∑ a, (x : Fin 4 → ℝ) a * (eightHeight t a : ℝ)
      refine continuous_const.mul (continuous_finsetSum _ fun a _ => ?_)
      exact ((continuous_apply a).comp continuous_subtype_val).mul continuous_const))⟩

/-- Along the straight path between two vertices the map turns by the difference of their
heights. -/
theorem displacement_eightAngle {t : Fin 8} {a b : Fin 4} {x y : EightSpace} (γ : Path x y)
    (h : ∀ s : unitInterval, ∃ p : truncatedTetrahedron (eightTetrahedra.ideal t),
      (p : Fin 4 → ℝ) = (1 - (s : ℝ)) • Pi.single a 1 + (s : ℝ) • Pi.single b 1 ∧
        eightTetrahedra.pointOf t p = γ s) :
    Circle.displacement eightAngle γ = eightHeight t b - eightHeight t a := by
  rw [Circle.displacement_eq eightAngle γ ⟨fun s => 2 * Real.pi *
      ((1 - (s : ℝ)) * eightHeight t a + (s : ℝ) * eightHeight t b), by fun_prop⟩ fun s => ?_]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    field_simp
    ring
  · obtain ⟨p, hp, hγ⟩ := h s
    rw [← hγ]
    change _ = Circle.exp (eightTurns ⟨t, p⟩)
    rw [ContinuousMap.coe_mk, eightTurns]
    simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    simp [Pi.single_apply]

/-- The straight path from the vertex `0` to the vertex `1` of one of the eight tetrahedra. -/
theorem exists_eight_edgePath (t : Fin 8) :
    ∃ γ : Path (eightTetrahedra.pointOf (0 : Fin 8)
        ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩)
      (eightTetrahedra.pointOf (0 : Fin 8)
        ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1, fun _ h => h.elim⟩),
      ∀ s : unitInterval, ∃ p : truncatedTetrahedron (eightTetrahedra.ideal t),
        (p : Fin 4 → ℝ) = (1 - (s : ℝ)) • Pi.single 0 1 + (s : ℝ) • Pi.single 1 1 ∧
          eightTetrahedra.pointOf t p = γ s := by
  let P : C(unitInterval, truncatedTetrahedron fun _ : Fin 4 => False) :=
    ⟨fun s => ⟨(1 - (s : ℝ)) • Pi.single 0 1 + (s : ℝ) • Pi.single 1 1,
      convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ 0) (single_mem_stdSimplex ℝ 1)
        (by linarith [s.2.2]) s.2.1 (by ring), fun _ h => h.elim⟩, by fun_prop⟩
  refine ⟨⟨⟨fun s => eightTetrahedra.pointOf t (P s),
    (eightTetrahedra.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk
      (i := t)))).comp P.continuous⟩, ?_, ?_⟩, fun s => ⟨P s, rfl, rfl⟩⟩
  · exact eight_vertex_eq t 0 _ _ (by simp [P]) rfl
  · exact eight_vertex_eq t 1 _ _ (by simp [P]) rfl

end TuraevViro
