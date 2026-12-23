/-
Attaching balls to a space along maps of their boundary spheres.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# Spaces with attached balls

Closed unit balls of a normed space are attached to a space `A` along continuous maps of their
boundary spheres to `A`.  A radial push moves the outer halves of the balls to `A`.

## Main definitions

* `AttachedBalls f`: the space, for a family `f` of attaching maps.
* `AttachedBalls.base`, `AttachedBalls.cell`: the maps of `A` and of the balls to this space.
* `AttachedBalls.lift`: a continuous map from its restrictions to `A` and to the balls.
* `AttachedBalls.push`: the radial push, a homotopy of the identity.

## Main results

* `AttachedBalls.isClosedEmbedding_base`: the map of `A` is a closed embedding.
* `AttachedBalls.isOpenEmbedding_openCells`: the map of the open balls is an open embedding.
-/

open Metric Set Topology unitInterval

universe u

variable {E : Type} [NormedAddCommGroup E] {A J : Type u} [TopologicalSpace A]

namespace AttachedBalls

/-- The inclusion of the boundary sphere in the closed unit ball. -/
abbrev sphereToBall : sphere (0 : E) 1 → closedBall (0 : E) 1 :=
  inclusion sphere_subset_closedBall

/-- The relation that identifies each boundary point of the `j`-th ball with its image in `A`. -/
inductive Glue (f : J → C(sphere (0 : E) 1, A)) :
    A ⊕ (Σ _ : J, closedBall (0 : E) 1) → A ⊕ (Σ _ : J, closedBall (0 : E) 1) → Prop
  /-- A boundary point and its image are identified. -/
  | glue (j : J) (z : sphere (0 : E) 1) : Glue f (.inr ⟨j, sphereToBall z⟩) (.inl (f j z))

end AttachedBalls

/-- The space obtained from `A` by attaching a closed unit ball of `E` along each of the maps `f j`
of the boundary sphere. -/
def AttachedBalls (f : J → C(sphere (0 : E) 1, A)) : Type u :=
  Quot (AttachedBalls.Glue f)

namespace AttachedBalls

instance (f : J → C(sphere (0 : E) 1, A)) : TopologicalSpace (AttachedBalls f) :=
  inferInstanceAs (TopologicalSpace (Quot (Glue f)))

variable (f : J → C(sphere (0 : E) 1, A))

/-- The map of `A` to the space with the balls. -/
def base : C(A, AttachedBalls f) where
  toFun a := Quot.mk _ (.inl a)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

/-- The map of the `j`-th closed ball to the space with the balls. -/
def cell (j : J) : C(closedBall (0 : E) 1, AttachedBalls f) where
  toFun b := Quot.mk _ (.inr ⟨j, b⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

variable {f}

/-- The boundary of a ball is attached to `A`. -/
theorem cell_sphereToBall (j : J) (z : sphere (0 : E) 1) :
    cell f j (sphereToBall z) = base f (f j z) :=
  Quot.sound (.glue j z)

/-- Every point lies in `A` or in a ball. -/
theorem cases {P : AttachedBalls f → Prop} (hA : ∀ a, P (base f a)) (hB : ∀ j b, P (cell f j b))
    (x : AttachedBalls f) : P x := by
  obtain ⟨a | ⟨j, b⟩⟩ := x
  exacts [hA a, hB j b]

section lift

variable {Z : Type*} [TopologicalSpace Z] (g : C(A, Z)) (h : J → C(closedBall (0 : E) 1, Z))
  (hgh : ∀ j z, h j (sphereToBall z) = g (f j z))

/-- The continuous map given by a map on `A` and maps on the balls that agree on the boundary. -/
def lift : C(AttachedBalls f, Z) where
  toFun := Quot.lift (Sum.elim g fun x => h x.1 x.2) (by rintro _ _ ⟨j, z⟩; exact hgh j z)
  continuous_toFun := continuous_quot_lift _
    (g.continuous.sumElim (continuous_sigma fun j => (h j).continuous))

end lift

open Classical in
/-- The point of `A` at a point of `A`, and the point of the ball at an interior point of a
ball. -/
noncomputable def normalForm : AttachedBalls f → A ⊕ (Σ _ : J, closedBall (0 : E) 1) :=
  Quot.lift (Sum.elim .inl fun x =>
    if h : (x.2 : E) ∈ sphere (0 : E) 1 then .inl (f x.1 ⟨x.2, h⟩) else .inr x) (by
      rintro _ _ ⟨j, z⟩
      exact dif_pos z.2)

/-- The normal form of an interior point of a ball. -/
theorem normalForm_cell {j : J} {b : closedBall (0 : E) 1} (h : ‖(b : E)‖ < 1) :
    normalForm (cell f j b) = .inr ⟨j, b⟩ :=
  dif_neg fun h' => h.ne (mem_sphere_zero_iff_norm.1 h')

/-- The map of `A` is injective. -/
theorem base_injective : Function.Injective (base f) := fun _ _ h =>
  Sum.inl_injective (congrArg normalForm h)

variable (f) in
/-- The map of the open balls to the space with the balls. -/
def openCells (x : Σ _ : J, ball (0 : E) 1) : AttachedBalls f :=
  cell f x.1 (inclusion ball_subset_closedBall x.2)

/-- A subset is open if its preimages in `A` and in the balls are open. -/
theorem isOpen_iff {W : Set (AttachedBalls f)} :
    IsOpen W ↔ IsOpen (base f ⁻¹' W) ∧ ∀ j, IsOpen (cell f j ⁻¹' W) :=
  isQuotientMap_quot_mk.isOpen_preimage.symm.trans
    (isOpen_sum_iff.trans (and_congr Iff.rfl isOpen_sigma_iff))

/-- A subset is closed if its preimages in `A` and in the balls are closed. -/
theorem isClosed_iff {W : Set (AttachedBalls f)} :
    IsClosed W ↔ IsClosed (base f ⁻¹' W) ∧ ∀ j, IsClosed (cell f j ⁻¹' W) :=
  isQuotientMap_quot_mk.isClosed_preimage.symm.trans
    (isClosed_sum_iff.trans (and_congr Iff.rfl isClosed_sigma_iff))

/-- The map of `A` is a closed embedding. -/
theorem isClosedEmbedding_base : IsClosedEmbedding (base f) := by
  refine .of_continuous_injective_isClosedMap (base f).continuous base_injective
    fun C hC => isClosed_iff.2 ⟨by rwa [base_injective.preimage_image], fun j => ?_⟩
  convert (IsClosedEmbedding.inclusion (sphere_subset_closedBall (x := (0 : E)) (ε := 1))
    (isClosed_sphere.preimage continuous_subtype_val)).isClosedMap _
      (hC.preimage (f j).continuous) using 1
  ext b
  refine ⟨fun ⟨a, ha, hab⟩ => ?_, fun ⟨z, hz, hzb⟩ => ⟨_, hz, ?_⟩⟩
  · rcases (mem_closedBall_zero_iff.1 b.2).lt_or_eq with hb | hb
    · exact absurd ((congrArg normalForm hab).trans (normalForm_cell hb)) Sum.inl_ne_inr
    · have hb' := cell_sphereToBall (f := f) j ⟨b, mem_sphere_zero_iff_norm.2 hb⟩
      exact ⟨_, (base_injective (hab.trans hb') ▸ ha :), rfl⟩
  · exact hzb ▸ (cell_sphereToBall j z).symm

/-- The map of the open balls is an open embedding. -/
theorem isOpenEmbedding_openCells : IsOpenEmbedding (openCells f) := by
  have hn (x : Σ _ : J, ball (0 : E) 1) : normalForm (openCells f x) =
      .inr ⟨x.1, inclusion ball_subset_closedBall x.2⟩ :=
    normalForm_cell (mem_ball_zero_iff.1 x.2.2)
  have hinj : Function.Injective (openCells f) := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h' := Sum.inr_injective ((hn _).symm.trans ((congrArg normalForm h).trans (hn _)))
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    rw [inclusion_injective _ (eq_of_heq h')]
  refine .of_continuous_injective_isOpenMap (continuous_sigma fun j =>
    (cell f j).continuous.comp (continuous_inclusion _)) hinj
    fun O hO => isOpen_iff.2 ⟨?_, fun j => ?_⟩
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun a ⟨x, _, hx⟩ => ?_
    exact Sum.inr_ne_inl ((hn x).symm.trans (congrArg normalForm hx))
  · convert (IsOpenEmbedding.inclusion (ball_subset_closedBall (x := (0 : E)) (ε := 1))
      (isOpen_ball.preimage continuous_subtype_val)).isOpenMap _
        (hO.preimage continuous_sigmaMk) using 1
    ext b
    refine ⟨fun ⟨⟨j', b'⟩, hx, hxb⟩ => ?_, fun ⟨b', hb', h⟩ => ⟨⟨j, b'⟩, hb', h ▸ rfl⟩⟩
    have h := (hn _).symm.trans (congrArg normalForm hxb)
    rcases (mem_closedBall_zero_iff.1 b.2).lt_or_eq with hb | hb
    · have h' := Sum.inr_injective (h.trans (normalForm_cell hb))
      simp only [Sigma.mk.injEq] at h'
      obtain ⟨rfl, h'⟩ := h'
      exact ⟨b', hx, eq_of_heq h'⟩
    · exact absurd (h.trans (dif_pos (mem_sphere_zero_iff_norm.2 hb))) Sum.inr_ne_inl

/-- A map with values in the image of `A` comes from a map to `A`. -/
theorem exists_base_comp {Y : Type*} [TopologicalSpace Y] (γ : C(Y, AttachedBalls f))
    (h : ∀ y, γ y ∈ range (base f)) : ∃ p : C(Y, A), ∀ y, base f (p y) = γ y := by
  let e := isClosedEmbedding_base (f := f).isEmbedding.toHomeomorph
  exact ⟨⟨_, e.symm.continuous.comp (γ.continuous.subtype_mk h)⟩, fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨γ y, h y⟩)⟩

variable (f) in
/-- The distance from the centre: the norm on the balls and `1` on `A`. -/
def radius : C(AttachedBalls f, ℝ) :=
  lift (.const A 1) (fun _ => ⟨fun b => ‖(b : E)‖, by fun_prop⟩) fun _ z =>
    mem_sphere_zero_iff_norm.1 z.2

/-- A map of a connected space to the open balls is a map to one of them. -/
theorem exists_cell_comp {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (γ : C(Y, AttachedBalls f)) (h : ∀ y, radius f (γ y) < 1) :
    ∃ (j : J) (p : C(Y, closedBall (0 : E) 1)), ∀ y, cell f j (p y) = γ y := by
  have hx (x : AttachedBalls f) (hx : radius f x < 1) : x ∈ range (openCells f) := by
    induction x using cases with
    | hA a => exact absurd hx (lt_irrefl 1)
    | hB j b => exact ⟨⟨j, b, mem_ball_zero_iff.2 hx⟩, rfl⟩
  have hr (y : Y) : γ y ∈ range (openCells f) := hx _ (h y)
  let e := isOpenEmbedding_openCells (f := f).isEmbedding.toHomeomorph
  obtain ⟨j, g, hg, he⟩ := (e.symm.continuous.comp (γ.continuous.subtype_mk hr)).exists_lift_sigma
  refine ⟨j, ⟨_, (continuous_inclusion ball_subset_closedBall).comp hg⟩, fun y => ?_⟩
  refine Eq.trans ?_ (congrArg Subtype.val (e.apply_symm_apply ⟨γ y, hr y⟩))
  exact congrArg (openCells f) (congrFun he y).symm

section push

variable [NormedSpace ℝ E]

/-- The radial map of the closed ball which enlarges every vector by the factor `1 + t` and cuts it
off at the boundary. -/
noncomputable def grow : C(closedBall (0 : E) 1 × I, closedBall (0 : E) 1) where
  toFun p := ⟨((1 + p.2 : ℝ) / max 1 ((1 + p.2) * ‖(p.1 : E)‖)) • (p.1 : E), by
    have h1 : (0 : ℝ) ≤ 1 + p.2 := by linarith [p.2.2.1]
    have h2 : (0 : ℝ) < max 1 ((1 + p.2) * ‖(p.1 : E)‖) := by positivity
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_one h2]
    exact le_max_right _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.div (by fun_prop) (by fun_prop)
      fun p => ?_) (by fun_prop)) _
    positivity

/-- At time `0` the balls are not enlarged. -/
theorem grow_zero (b : closedBall (0 : E) 1) : grow (b, 0) = b := by
  have h : max 1 ‖(b : E)‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 b.2)
  exact Subtype.ext (by simp [grow, h])

/-- The boundary is fixed. -/
theorem grow_sphereToBall (z : sphere (0 : E) 1) (t : I) :
    grow (sphereToBall z, t) = sphereToBall z := by
  have h0 : (1 : ℝ) ≤ 1 + t := by linarith [t.2.1]
  have h : max 1 (1 + (t : ℝ)) = 1 + t := max_eq_right h0
  exact Subtype.ext (by simp [grow, h, div_self (zero_lt_one.trans_le h0).ne'])

/-- In the outer half of the ball the map reaches the boundary. -/
theorem norm_grow_one {b : closedBall (0 : E) 1} (h : 1 / 2 ≤ ‖(b : E)‖) :
    ‖(grow (b, 1) : E)‖ = 1 := by
  have h2 : max 1 (2 * ‖(b : E)‖) = 2 * ‖(b : E)‖ := max_eq_right (by linarith)
  have h3 : ‖(b : E)‖ ≠ 0 := by
    intro h0
    norm_num [h0] at h
  simp only [grow, ContinuousMap.coe_mk, norm_smul, Icc.coe_one]
  norm_num [h2]
  field_simp

variable (f) in
/-- The map that fixes `A` and enlarges the balls until their outer halves are mapped to `A`. -/
noncomputable def enlarge : C(AttachedBalls f, AttachedBalls f) :=
  lift (base f) (fun j => (cell f j).comp (grow.comp (.prodMk (.id _) (.const _ 1)))) fun j z =>
    (congrArg (cell f j) (grow_sphereToBall z 1)).trans (cell_sphereToBall j z)

/-- The outer halves of the balls are mapped to `A`. -/
theorem enlarge_mem_range {x : AttachedBalls f} (h : 1 / 2 ≤ radius f x) :
    enlarge f x ∈ range (base f) := by
  induction x using cases with
  | hA a => exact ⟨a, rfl⟩
  | hB j b =>
    exact ⟨_, (cell_sphereToBall j ⟨_, mem_sphere_zero_iff_norm.2 (norm_grow_one h)⟩).symm⟩

variable (f) in
/-- The **radial push**: a homotopy from the identity to `enlarge f` that fixes `A` and keeps each
ball in itself. -/
noncomputable def push : (ContinuousMap.id (AttachedBalls f)).Homotopy (enlarge f) where
  toContinuousMap := (lift (ContinuousMap.const'.comp (base f))
    (fun j => ((cell f j).comp grow).curry) fun j z => ContinuousMap.ext fun t =>
      (congrArg (cell f j) (grow_sphereToBall z t)).trans (cell_sphereToBall j z)).uncurry.comp
        ⟨Prod.swap, continuous_swap⟩
  map_zero_left x := by
    induction x using cases with
    | hA a => rfl
    | hB j b => exact congrArg (cell f j) (grow_zero b)
  map_one_left x := by
    induction x using cases with
    | hA a => rfl
    | hB j b => rfl

end push

end AttachedBalls
