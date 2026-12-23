import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.Homotopy.Contractible

universe u

open CategoryTheory Limits TopCat HomotopicalAlgebra

noncomputable section

namespace Models.TranslationLine

/-- `ULift (Fin n)` is order isomorphic to `Fin n`. -/
def finULift (n : ℕ) : ULift.{u} (Fin n) ≃o Fin n :=
  { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }

/-- The successor order on `ULift (Fin n)`, transported from `Fin n`. -/
@[instance_reducible] def succOrderULift (n : ℕ) : SuccOrder (ULift.{u} (Fin n)) :=
  SuccOrder.ofOrderIso (finULift n).symm

attribute [local instance] succOrderULift

/-- The disk `D⁰` has at most one point. -/
local instance : Subsingleton (TopCat.disk.{u} 0) := ⟨by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩
  obtain rfl : a = b := PiLp.ext fun i => i.elim0
  rfl⟩

/-- The centre of the disk `D⁰`. -/
local instance : Inhabited (TopCat.disk.{u} 0) := ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩⟩

/-- The boundary `∂D⁰` is empty. -/
local instance : IsEmpty (TopCat.diskBoundary.{u} 0) := ⟨by
  rintro ⟨⟨p, hp⟩⟩
  simp [EuclideanSpace.norm_eq] at hp⟩

/-- A disjoint union of copies of `∂D⁰` is empty. -/
local instance (S : Type u) : IsEmpty (Σ _ : S, TopCat.diskBoundary.{u} 0) :=
  isEmpty_sigma.2 fun _ => inferInstance

section Copower

variable {G : Type} [Monoid G]

/-- The copower `S ⊗ X = ∐_{s ∈ S} X` of a space by a `G`-set, `g` sending the copy `s` to the
copy `g • s`. -/
def copower (S : Type) [MulAction G S] (X : TopCat.{0}) [HasCoproduct fun _ : S => X] :
    Action TopCat.{0} G where
  V := ∐ fun _ : S => X
  ρ :=
    { toFun g := Sigma.desc fun s => Sigma.ι (fun _ : S => X) (g • s)
      map_one' := Sigma.hom_ext _ _ fun s => by simp [End.one_def]
      map_mul' g h := Sigma.hom_ext _ _ fun s => by simp [End.mul_def, mul_smul] }

/-- The map `S ⊗ X ⟶ S ⊗ Y` induced by `f : X ⟶ Y`, copy by copy. -/
def copowerMap (S : Type) [MulAction G S] {X Y : TopCat.{0}} (f : X ⟶ Y)
    [HasCoproduct fun _ : S => X] [HasCoproduct fun _ : S => Y] :
    copower (G := G) S X ⟶ copower S Y where
  hom := Limits.Sigma.map fun _ => f
  comm g := Sigma.hom_ext _ _ fun s => by
    change Sigma.ι _ s ≫ Limits.Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) ≫
      Limits.Sigma.map (fun _ => f) = Sigma.ι _ s ≫ Limits.Sigma.map (fun _ => f) ≫
      Limits.Sigma.desc (fun t => Sigma.ι (fun _ : S => Y) (g • t))
    simp

/-- The points of a copower `S ⊗ X` are the pairs `(s, x)`. -/
def copowerEquiv (S : Type) [MulAction G S] (X : TopCat.{0}) :
    (copower (G := G) S X).V ≃ Σ _ : S, X :=
  (TopCat.homeoOfIso (TopCat.sigmaIsoSigma fun _ : S => X)).toEquiv

/-- A `G`-space with empty underlying space is initial. -/
def isInitialOfIsEmpty (Y : Action TopCat.{0} G) [IsEmpty Y.V] : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun Z => Action.Hom.mk (M := Y) (N := Z)
      (TopCat.ofHom ⟨fun y => isEmptyElim y, continuous_def.2 fun s _ => by
        convert isOpen_empty (X := Y.V)
        exact Set.ext fun y => isEmptyElim y⟩)
      (fun _ => TopCat.ext fun y => isEmptyElim y))
    (fun _ _ => Action.hom_ext _ _ (TopCat.ext fun y => isEmptyElim y))

/-- The `(coproducts ofHoms g).pushouts`-membership of `⊥ ⟶ B i` when `A i` is empty. -/
theorem mem_initial_to {α : Type*} {A B : α → Action TopCat.{0} G}
    (g : (i : α) → A i ⟶ B i) (i : α) [IsEmpty (A i).V] :
    (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms g)).pushouts
      (initial.to (B i)) :=
  (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
    ((isInitialOfIsEmpty (A i)).uniqueUpToIso initialIsInitial) (Iso.refl _)
    ((isInitialOfIsEmpty (A i)).hom_ext _ _))).1
    (MorphismProperty.le_pushouts _ _ (MorphismProperty.le_coproducts _ _
      (MorphismProperty.ofHoms.mk i)))

end Copower

/-- The integers, written multiplicatively. -/
abbrev Z := Multiplicative ℤ

/-- The coordinate of a point of `D¹`. -/
def coord (x : TopCat.disk.{0} 1) : ℝ := x.down.1 0

/-- The coordinate of a point of `D¹` lies in `[-1, 1]`. -/
lemma abs_coord_le (x : TopCat.disk.{0} 1) : |coord x| ≤ 1 := by
  have h : ‖x.down.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.down.2
  rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm,
    Real.norm_eq_abs] at h

/-- Points of `D¹` with equal coordinates are equal. -/
lemma disk_ext {x y : TopCat.disk.{0} 1} (h : coord x = coord y) : x = y := by
  obtain ⟨⟨a, ha⟩⟩ := x
  obtain ⟨⟨b, hb⟩⟩ := y
  have : a = b := PiLp.ext fun i => by fin_cases i; exact h
  subst this
  rfl

/-- A point of `∂D¹` has coordinate `1` or `-1`. -/
lemma bdry_cases (x : TopCat.diskBoundary.{0} 1) : x.down.1 0 = 1 ∨ x.down.1 0 = -1 := by
  have h : ‖x.down.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.down.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm,
    Real.norm_eq_abs] at h
  exact abs_eq (zero_le_one) |>.1 h

/-- The boundary `∂D¹` is finite. -/
local instance : Finite (TopCat.diskBoundary.{0} 1) :=
  Finite.of_injective (fun x => decide (0 < x.down.1 0)) fun x y hxy => by
    obtain ⟨⟨a, ha⟩⟩ := x
    obtain ⟨⟨b, hb⟩⟩ := y
    have key : a 0 = b 0 := by
      rcases bdry_cases ⟨⟨a, ha⟩⟩ with h1 | h1 <;> rcases bdry_cases ⟨⟨b, hb⟩⟩ with h2 | h2 <;>
        simp_all <;> linarith
    have : a = b := PiLp.ext fun i => by fin_cases i; exact key
    subst this
    rfl

/-- Points of `∂D¹` are closed. -/
local instance : T1Space (TopCat.diskBoundary.{0} 1) :=
  (inferInstance : T1Space (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))

/-- The boundary `∂D¹` is discrete. -/
local instance : DiscreteTopology (TopCat.diskBoundary.{0} 1) := Finite.instDiscreteTopology

/-- The boundary `∂D¹`, unfolded, is discrete. -/
local instance : DiscreteTopology (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
  (inferInstance : DiscreteTopology (TopCat.diskBoundary.{0} 1))

/-- A map out of a copower `S ⊗ X`, from an equivariant family of maps out of `X`. -/
def copowerDesc {G : Type} [Monoid G] {S : Type} [MulAction G S] {X : TopCat.{0}}
    {Y : Action TopCat.{0} G} (φ : S → (X ⟶ Y.V)) (hφ : ∀ g s, φ (g • s) = φ s ≫ Y.ρ g) :
    copower (G := G) S X ⟶ Y where
  hom := Sigma.desc φ
  comm g := Sigma.hom_ext _ _ fun s => by
    change Sigma.ι _ s ≫ Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) ≫
      Sigma.desc φ = Sigma.ι _ s ≫ Sigma.desc φ ≫ Y.ρ g
    simp [hφ]

/-- A map out of a coproduct of spaces, at a point of the copy `s`. -/
lemma sigmaDesc_apply {S : Type} {X Y : TopCat.{0}} (φ : S → (X ⟶ Y)) (s : S) (x : X) :
    Sigma.desc φ (Sigma.ι (fun _ : S => X) s x) = φ s x :=
  ConcreteCategory.congr_hom (Sigma.ι_desc φ s) x

/-- `g` sends the point `x` of the copy `s` of `S ⊗ X` to `x` in the copy `g • s`. -/
lemma copower_ρ_apply {G : Type} [Monoid G] {S : Type} [MulAction G S] (X : TopCat.{0})
    (g : G) (s : S) (x : X) :
    TopCat.Hom.hom ((copower (G := G) S X).ρ g) (Sigma.ι (fun _ : S => X) s x) =
      Sigma.ι (fun _ : S => X) (g • s) x :=
  sigmaDesc_apply _ s x

/-- `S ⊗ f` sends the point `x` of the copy `s` to `f x` in the copy `s`. -/
lemma copowerMap_apply {G : Type} [Monoid G] {S : Type} [MulAction G S] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (s : S) (x : X) :
    (copowerMap (G := G) S f).hom (Sigma.ι (fun _ : S => X) s x) =
      Sigma.ι (fun _ : S => Y) s (f x) :=
  ConcreteCategory.congr_hom (Limits.Sigma.ι_map (fun _ : S => f) s) x

/-- `ℤ` acting on `ℝ` by translations. -/
def realLine : Action TopCat.{0} Z where
  V := TopCat.of ℝ
  ρ := { toFun g := TopCat.ofHom ⟨fun t => ((Multiplicative.toAdd g : ℤ) : ℝ) + t,
           by fun_prop⟩
         map_one' := TopCat.ext fun t => by simp
         map_mul' g h := TopCat.ext fun t => by
           change (((g * h).toAdd : ℤ) : ℝ) + t = ((g.toAdd : ℤ) : ℝ) + (((h.toAdd : ℤ) : ℝ) + t)
           push_cast [toAdd_mul]; ring }

/-- `n ∈ ℤ` acts on `ℝ` by `t ↦ n + t`. -/
lemma realLine_ρ_apply (g : Z) (t : ℝ) :
    TopCat.Hom.hom (realLine.ρ g) t = ((Multiplicative.toAdd g : ℤ) : ℝ) + t := rfl

/-- The `0`-skeleton `ℤ × D⁰`: one free orbit of vertices. -/
abbrev vertices : Action TopCat.{0} Z := copower (G := Z) Z (TopCat.disk.{0} 0)

/-- The free `1`-cell `ℤ × ∂D¹ ⟶ ℤ × D¹`. -/
abbrev edgeCell : copower (G := Z) Z (TopCat.diskBoundary.{0} 1) ⟶
    copower (G := Z) Z (TopCat.disk.{0} 1) :=
  copowerMap Z (diskBoundaryInclusion.{0} 1)

/-- `0` for the endpoint `-1` of `D¹`, `1` for the endpoint `1`. -/
def endpt (x : TopCat.diskBoundary.{0} 1) : ℤ := if 0 < x.down.1 0 then 1 else 0

/-- The attaching map `ℤ × ∂D¹ ⟶ ℤ × D⁰`, `(n, -1) ↦ n`, `(n, 1) ↦ n + 1`. -/
def attach : copower (G := Z) Z (TopCat.diskBoundary.{0} 1) ⟶ vertices :=
  copowerDesc (fun n => TopCat.ofHom ⟨fun x => Sigma.ι (fun _ : Z => TopCat.disk.{0} 0)
      (n * Multiplicative.ofAdd (endpt x)) default, continuous_of_discreteTopology⟩)
    fun g n => TopCat.ext fun x => by
      change Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) (g • n * Multiplicative.ofAdd (endpt x))
        default = TopCat.Hom.hom (vertices.ρ g)
          (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) (n * Multiplicative.ofAdd (endpt x)) default)
      rw [copower_ρ_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The `1`-skeleton: `ℤ × D¹` glued to the vertices. -/
abbrev line : Action TopCat.{0} Z := pushout attach edgeCell

/-- The free cells `ℤ × ∂Dⁿ ⟶ ℤ × Dⁿ`. -/
abbrev freeCell (n : ℕ) := copowerMap (G := Z) Z (diskBoundaryInclusion.{0} n)

/-- Attaching the vertices `ℤ × D⁰` to `∅` is an attachment of free cells. -/
theorem mem_vertices : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms freeCell)).pushouts
    (initial.to vertices) :=
  have : IsEmpty (copower (G := Z) Z (TopCat.diskBoundary.{0} 0)).V := (copowerEquiv _ _).isEmpty
  mem_initial_to freeCell 0

/-- Attaching the edges `ℤ × D¹` to the vertices is an attachment of free cells. -/
theorem mem_edge : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms freeCell)).pushouts
    (pushout.inl attach edgeCell) :=
  ⟨_, _, edgeCell, attach, pushout.inr _ _,
    MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk 1), IsPushout.of_hasPushout _ _⟩

/-- The free `ℤ`-cell structure on the line: vertices `ℤ × D⁰`, then edges `ℤ × D¹`, written
as the `cells` field of a free `ℤ`-cell complex on the line. -/
def cells : RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 3)) (n : ℕ) =>
    copowerMap (G := Z) Z (diskBoundaryInclusion.{0} n)) (initial.to line) :=
  let t := (MorphismProperty.TransfiniteCompositionOfShape.ofComp _ _ mem_vertices
    mem_edge).ofOrderIso (finULift.{0} 3)
  let c : RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 3)) => freeCell)
      (initial.to vertices ≫ pushout.inl attach edgeCell) :=
    { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
      attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }
  (initial.hom_ext (initial.to vertices ≫ pushout.inl attach edgeCell) (initial.to line)) ▸ c

/-- The coordinate of `D¹` is continuous. -/
lemma continuous_coord : Continuous coord :=
  (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_uliftDown)

/-- Vertex `n` goes to `n ∈ ℝ`. -/
def verticesToReal : vertices ⟶ realLine :=
  copowerDesc (fun n => TopCat.ofHom (ContinuousMap.const _ ((n.toAdd : ℤ) : ℝ)))
    fun g n => TopCat.ext fun _ => by
      change (((g * n).toAdd : ℤ) : ℝ) = ((g.toAdd : ℤ) : ℝ) + ((n.toAdd : ℤ) : ℝ)
      push_cast [toAdd_mul]; ring

/-- Edge `n` goes to `[n, n + 1]`, by `x ↦ n + (x + 1)/2`. -/
def edgesToReal : copower (G := Z) Z (TopCat.disk.{0} 1) ⟶ realLine :=
  copowerDesc (fun n => TopCat.ofHom ⟨fun x => ((n.toAdd : ℤ) : ℝ) + (coord x + 1) / 2,
      continuous_const.add ((continuous_coord.add continuous_const).div_const 2)⟩)
    fun g n => TopCat.ext fun x => by
      change (((g * n).toAdd : ℤ) : ℝ) + (coord x + 1) / 2 =
        ((g.toAdd : ℤ) : ℝ) + (((n.toAdd : ℤ) : ℝ) + (coord x + 1) / 2)
      push_cast [toAdd_mul]; ring

/-- The attaching map sends the endpoint `x` of the edge `n` to a vertex `n` or `n + 1`. -/
lemma attach_apply (n : Z) (x : TopCat.diskBoundary.{0} 1) :
    attach.hom (Sigma.ι (fun _ : Z => TopCat.diskBoundary.{0} 1) n x) =
      Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) (n * Multiplicative.ofAdd (endpt x)) default :=
  sigmaDesc_apply _ n x

/-- The vertex `n` goes to `n ∈ ℝ`. -/
lemma verticesToReal_apply (n : Z) (x : TopCat.disk.{0} 0) :
    verticesToReal.hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) n x) = ((n.toAdd : ℤ) : ℝ) :=
  sigmaDesc_apply _ n x

/-- The point `x` of the edge `n` goes to `n + (x + 1)/2 ∈ ℝ`. -/
lemma edgesToReal_apply (n : Z) (x : TopCat.disk.{0} 1) :
    edgesToReal.hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n x) =
      ((n.toAdd : ℤ) : ℝ) + (coord x + 1) / 2 :=
  sigmaDesc_apply _ n x

/-- The coordinate of a boundary point of `D¹`. -/
lemma coord_bdry (x : TopCat.diskBoundary.{0} 1) :
    coord (diskBoundaryInclusion.{0} 1 x) = x.down.1 0 := rfl

/-- The maps of the vertices and of the edges to `ℝ` agree on the endpoints. -/
lemma attach_comm : attach ≫ verticesToReal = edgeCell ≫ edgesToReal :=
  Action.hom_ext _ _ <| Sigma.hom_ext _ _ fun n => TopCat.ext fun x => by
    change verticesToReal.hom (attach.hom (Sigma.ι (fun _ : Z => TopCat.diskBoundary.{0} 1) n x)) =
      edgesToReal.hom (edgeCell.hom (Sigma.ι (fun _ : Z => TopCat.diskBoundary.{0} 1) n x))
    rw [attach_apply, copowerMap_apply, verticesToReal_apply, edgesToReal_apply, coord_bdry]
    rcases bdry_cases x with h | h <;> simp [endpt, h] <;> norm_num <;> rfl

/-- The map from the line to `ℝ`. -/
def lineToReal : line ⟶ realLine := pushout.desc verticesToReal edgesToReal attach_comm

/-- Clamping to `[-1, 1]`. -/
def clamp (r : ℝ) : ℝ := max (-1) (min 1 r)

/-- Clamping does not move a point of `[-1, 1]`. -/
lemma clamp_of_mem {r : ℝ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) : clamp r = r := by
  simp [clamp, h₁, h₂]

/-- Clamping lands in `[-1, 1]`. -/
lemma abs_clamp_le (r : ℝ) : |clamp r| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- A point of `ℝ¹` with coordinate in `[-1, 1]` has norm at most `1`. -/
lemma norm_toLp_le (c : ℝ) (h : |c| ≤ 1) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm,
    Real.norm_eq_abs]
  exact h

/-- The point of `D¹` with coordinate `clamp r`. -/
def diskPt (r : ℝ) : TopCat.disk.{0} 1 :=
  ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => clamp r), mem_closedBall_zero_iff.2
    (norm_toLp_le _ (abs_clamp_le r))⟩⟩

/-- The coordinate of `diskPt r` is `clamp r`. -/
lemma coord_diskPt (r : ℝ) : coord (diskPt r) = clamp r := rfl

/-- Clamping is continuous. -/
lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- `diskPt` is continuous. -/
lemma continuous_diskPt : Continuous diskPt :=
  continuous_uliftUp.comp (((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_clamp)).subtype_mk _)

/-- The endpoint of `∂D¹` with coordinate `ε = ±1`. -/
def bdryPt (ε : ℝ) (h : |ε| = 1) : TopCat.diskBoundary.{0} 1 :=
  ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => ε), mem_sphere_zero_iff_norm.2 (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm,
      Real.norm_eq_abs]
    exact h)⟩⟩

/-- The point `r` of the edge `n` of the line. -/
def edgePt (n : Z) (r : ℝ) : line.V :=
  (pushout.inr attach edgeCell).hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n (diskPt r))

/-- The vertex `n` of the line. -/
def vertexPt (n : Z) : line.V :=
  (pushout.inl attach edgeCell).hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) n default)

/-- The edge `n` of the line is a continuous path. -/
lemma continuous_edgePt (n : Z) : Continuous (edgePt n) := by
  unfold edgePt
  exact (TopCat.Hom.hom (pushout.inr attach edgeCell).hom).continuous.comp
    ((TopCat.Hom.hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n)).continuous.comp
      continuous_diskPt)

/-- In the line, an endpoint of an edge is glued to its vertex. -/
lemma pushout_apply (n : Z) (b : TopCat.diskBoundary.{0} 1) :
    (pushout.inl attach edgeCell).hom
        (attach.hom (Sigma.ι (fun _ : Z => TopCat.diskBoundary.{0} 1) n b)) =
      (pushout.inr attach edgeCell).hom (edgeCell.hom
        (Sigma.ι (fun _ : Z => TopCat.diskBoundary.{0} 1) n b)) :=
  ConcreteCategory.congr_hom (congrArg Action.Hom.hom (pushout.condition (f := attach)
    (g := edgeCell))) _

/-- The start of the edge `n` is the vertex `n`. -/
lemma edgePt_neg_one (n : Z) : edgePt n (-1) = vertexPt n := by
  have h := pushout_apply n (bdryPt (-1) (by norm_num))
  rw [attach_apply, copowerMap_apply] at h
  have e : endpt (bdryPt (-1) (by norm_num)) = 0 := by
    simp [endpt, bdryPt]
  rw [e] at h
  simp only [ofAdd_zero, mul_one] at h
  rw [vertexPt, h, edgePt]
  congr 2
  exact disk_ext (by rw [coord_diskPt, coord_bdry]; simp [bdryPt, clamp])

/-- The end of the edge `n` is the vertex `n + 1`. -/
lemma edgePt_one (n : Z) : edgePt n 1 = vertexPt (n * Multiplicative.ofAdd 1) := by
  have h := pushout_apply n (bdryPt 1 (by norm_num))
  rw [attach_apply, copowerMap_apply] at h
  have e : endpt (bdryPt 1 (by norm_num)) = 1 := by
    simp [endpt, bdryPt]
  rw [e] at h
  rw [vertexPt, h, edgePt]
  congr 2
  exact disk_ext (by rw [coord_diskPt, coord_bdry]; simp [bdryPt, clamp])

/-- The inverse `ℝ → line`: `t ↦` the point `2 fract t - 1` of the edge `⌊t⌋`. -/
def realToLineFun (t : ℝ) : line.V :=
  edgePt (Multiplicative.ofAdd ⌊t⌋) (2 * Int.fract t - 1)

/-- `realToLineFun` sends `n + (r + 1)/2` to the point `r` of the edge `n`. -/
lemma realToLineFun_edge (n : Z) {r : ℝ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    realToLineFun (((n.toAdd : ℤ) : ℝ) + (r + 1) / 2) = edgePt n r := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · have hf : ⌊((n.toAdd : ℤ) : ℝ) + (r + 1) / 2⌋ = n.toAdd :=
      Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    have hr : 2 * Int.fract (((n.toAdd : ℤ) : ℝ) + (r + 1) / 2) - 1 = r := by
      rw [Int.fract, hf]; ring
    rw [realToLineFun, hf, hr]
    rfl
  · have e : ((n.toAdd : ℤ) : ℝ) + (1 + 1) / 2 = ((n.toAdd + 1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [realToLineFun, e, Int.floor_intCast, Int.fract_intCast, edgePt_one]
    norm_num [edgePt_neg_one]

/-- `realToLineFun` sends `n` to the vertex `n`. -/
lemma realToLineFun_vertex (n : Z) : realToLineFun ((n.toAdd : ℤ) : ℝ) = vertexPt n := by
  have := realToLineFun_edge n (le_refl (-1)) (by norm_num)
  norm_num at this
  rw [this, edgePt_neg_one]

/-- `realToLineFun` is continuous, being continuous on each `[n, n + 1]`. -/
lemma continuous_realToLineFun : Continuous realToLineFun := by
  refine LocallyFinite.continuous (f := fun k : ℤ => Set.Icc (k : ℝ) (k + 1))
    (locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id)))
    (Set.eq_univ_of_forall fun t => Set.mem_iUnion.2
      ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩)
    (fun _ => isClosed_Icc) fun k => ?_
  have hc : Continuous fun t : ℝ => edgePt (Multiplicative.ofAdd k) (2 * (t - k) - 1) :=
    (continuous_edgePt _).comp (by fun_prop)
  refine hc.continuousOn.congr fun t ht => ?_
  have := realToLineFun_edge (Multiplicative.ofAdd k) (r := 2 * (t - k) - 1)
    (by linarith [ht.1]) (by linarith [ht.2])
  simp only [toAdd_ofAdd] at this
  rw [show (k : ℝ) + (2 * (t - k) - 1 + 1) / 2 = t by ring] at this
  exact this

/-- The map of the line to `ℝ` on the vertices. -/
lemma lineToReal_inl (y : vertices.V) :
    lineToReal.hom ((pushout.inl attach edgeCell).hom y) = verticesToReal.hom y :=
  ConcreteCategory.congr_hom (congrArg Action.Hom.hom
    (pushout.inl_desc verticesToReal edgesToReal attach_comm)) y

/-- The map of the line to `ℝ` on the edges. -/
lemma lineToReal_inr (y : (copower (G := Z) Z (TopCat.disk.{0} 1)).V) :
    lineToReal.hom ((pushout.inr attach edgeCell).hom y) = edgesToReal.hom y :=
  ConcreteCategory.congr_hom (congrArg Action.Hom.hom
    (pushout.inr_desc verticesToReal edgesToReal attach_comm)) y

/-- The map of the line to `ℝ` sends the vertex `n` to `n`. -/
lemma lineToReal_inl_ι (n : Z) (x : TopCat.disk.{0} 0) :
    lineToReal.hom ((pushout.inl attach edgeCell).hom
      (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) n x)) = ((n.toAdd : ℤ) : ℝ) :=
  (lineToReal_inl _).trans (verticesToReal_apply n x)

/-- The map of the line to `ℝ` sends the point `x` of the edge `n` to `n + (x + 1)/2`. -/
lemma lineToReal_inr_ι (n : Z) (x : TopCat.disk.{0} 1) :
    lineToReal.hom ((pushout.inr attach edgeCell).hom
      (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n x)) = ((n.toAdd : ℤ) : ℝ) + (coord x + 1) / 2 :=
  (lineToReal_inr _).trans (edgesToReal_apply n x)

/-- The map of the line to `ℝ` at `edgePt n r`. -/
lemma lineToReal_edgePt (n : Z) (r : ℝ) :
    lineToReal.hom (edgePt n r) = ((n.toAdd : ℤ) : ℝ) + (clamp r + 1) / 2 := by
  rw [edgePt, lineToReal_inr_ι, coord_diskPt]

/-- `realToLineFun` is a right inverse of the map of the line to `ℝ`. -/
lemma lineToReal_realToLineFun (t : ℝ) : lineToReal.hom (realToLineFun t) = t := by
  rw [realToLineFun, lineToReal_edgePt, toAdd_ofAdd,
    clamp_of_mem (by linarith [Int.fract_nonneg t]) (by linarith [Int.fract_lt_one t])]
  have := Int.floor_add_fract t
  linear_combination this

/-- `realToLineFun` as a morphism of spaces. -/
def realToLine : realLine.V ⟶ line.V := TopCat.ofHom ⟨realToLineFun, continuous_realToLineFun⟩

/-- The space of the line is the pushout of the underlying spaces. -/
lemma line_isPushout :
    IsPushout ((Action.forget TopCat Z).map attach) ((Action.forget TopCat Z).map edgeCell)
      ((Action.forget TopCat Z).map (pushout.inl attach edgeCell))
      ((Action.forget TopCat Z).map (pushout.inr attach edgeCell)) :=
  (IsPushout.of_hasPushout attach edgeCell).map (Action.forget TopCat Z)

/-- `realToLineFun` is a left inverse of the map of the line to `ℝ`. -/
lemma lineToReal_comp_realToLine : lineToReal.hom ≫ realToLine = 𝟙 line.V := by
  refine line_isPushout.hom_ext (Sigma.hom_ext _ _ fun n => TopCat.ext fun x => ?_)
    (Sigma.hom_ext _ _ fun n => TopCat.ext fun x => ?_)
  · change realToLineFun (lineToReal.hom ((pushout.inl attach edgeCell).hom
      (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) n x))) =
      (pushout.inl attach edgeCell).hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 0) n x)
    have hx : x = default := Subsingleton.elim _ _
    subst hx
    rw [lineToReal_inl_ι, realToLineFun_vertex]
    rfl
  · change realToLineFun (lineToReal.hom ((pushout.inr attach edgeCell).hom
      (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n x))) =
      (pushout.inr attach edgeCell).hom (Sigma.ι (fun _ : Z => TopCat.disk.{0} 1) n x)
    have hx : diskPt (coord x) = x := disk_ext (by
      rw [coord_diskPt, clamp_of_mem (abs_le.1 (abs_coord_le x)).1 (abs_le.1 (abs_coord_le x)).2])
    rw [lineToReal_inr_ι, realToLineFun_edge n (abs_le.1 (abs_coord_le x)).1
        (abs_le.1 (abs_coord_le x)).2, edgePt, hx]

/-- The line `ℤ × D⁰ ∪ ℤ × D¹` is homeomorphic to `ℝ`. -/
def lineHomeomorph : line.V ≃ₜ ℝ where
  toFun := lineToReal.hom
  invFun := realToLineFun
  left_inv y := ConcreteCategory.congr_hom lineToReal_comp_realToLine y
  right_inv := lineToReal_realToLineFun
  continuous_toFun := (TopCat.Hom.hom lineToReal.hom).continuous
  continuous_invFun := continuous_realToLineFun

/-- The real line is contractible, by the straight-line homotopy `(t, x) ↦ (1 - t) x`. -/
theorem contractibleSpace_real : ContractibleSpace ℝ :=
  (contractible_iff_id_nullhomotopic ℝ).2 ⟨0, ⟨
    { toFun := fun p => (1 - (p.1 : ℝ)) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }⟩⟩

/-- The line `ℤ × D⁰ ∪ ℤ × D¹` is contractible. -/
theorem contractibleSpace : ContractibleSpace line.V :=
  have := contractibleSpace_real
  lineHomeomorph.contractibleSpace

/-- The homeomorphism `line ≃ₜ ℝ` intertwines the `ℤ`-action with translation. -/
theorem lineHomeomorph_ρ (g : Z) (y : line.V) :
    lineHomeomorph (TopCat.Hom.hom (line.ρ g) y) = ((g.toAdd : ℤ) : ℝ) + lineHomeomorph y :=
  ConcreteCategory.congr_hom (lineToReal.comm g) y

/-- The homeomorphism `line ≃ₜ ℝ` sends the vertex `n` to `n`. -/
theorem lineHomeomorph_vertexPt (n : Z) : lineHomeomorph (vertexPt n) = ((n.toAdd : ℤ) : ℝ) :=
  lineToReal_inl_ι n default

/-- The homeomorphism `line ≃ₜ ℝ` sends the point `r ∈ [-1, 1]` of the edge `n` to
`n + (r + 1)/2 ∈ [n, n + 1]`. -/
theorem lineHomeomorph_edgePt (n : Z) {r : ℝ} (h₁ : -1 ≤ r) (h₂ : r ≤ 1) :
    lineHomeomorph (edgePt n r) = ((n.toAdd : ℤ) : ℝ) + (r + 1) / 2 := by
  change lineToReal.hom (edgePt n r) = _
  rw [lineToReal_edgePt, clamp_of_mem h₁ h₂]

/-- The `ℤ`-action on the line is free. -/
theorem free (g : Z) (y : line.V) (h : TopCat.Hom.hom (line.ρ g) y = y) : g = 1 := by
  have h' := lineHomeomorph_ρ g y
  rw [h] at h'
  have : ((g.toAdd : ℤ) : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- The generator of `ℤ` moves every point of the line. -/
theorem ρ_ofAdd_one_ne (y : line.V) :
    TopCat.Hom.hom (line.ρ (Multiplicative.ofAdd 1)) y ≠ y := fun h =>
  absurd (free _ _ h) (by decide)

/-- The cells `ℤ/H × ∂Dⁿ ⟶ ℤ/H × Dⁿ` of a `ℤ`-cell complex, indexed by `(H, n)`. -/
abbrev orbitCell (p : Subgroup Z × ℕ) :=
  copowerMap (G := Z) (Z ⧸ p.1) (diskBoundaryInclusion.{0} p.2)

/-- The copower by `ℤ/⊥` is the copower by `ℤ`, the copy of `[n]` going to the copy of `n`. -/
def copowerBotIso (X : TopCat.{0}) :
    copower (G := Z) (Z ⧸ (⊥ : Subgroup Z)) X ≅ copower (G := Z) Z X :=
  Action.mkIso (Sigma.whiskerEquiv QuotientGroup.quotientBot.toEquiv fun _ => Iso.refl X)
    fun g => Sigma.hom_ext _ _ fun s => by
      induction s using QuotientGroup.induction_on with | H x => ?_
      change Sigma.ι (fun _ : Z ⧸ (⊥ : Subgroup Z) => X) (x : Z ⧸ (⊥ : Subgroup Z)) ≫
          Sigma.desc (fun t => Sigma.ι (fun _ : Z ⧸ (⊥ : Subgroup Z) => X) (g • t)) ≫
          Sigma.map' QuotientGroup.quotientBot.toEquiv (fun _ => (Iso.refl X).inv) =
        Sigma.ι (fun _ : Z ⧸ (⊥ : Subgroup Z) => X) (x : Z ⧸ (⊥ : Subgroup Z)) ≫
          Sigma.map' QuotientGroup.quotientBot.toEquiv (fun _ => (Iso.refl X).inv) ≫
          Sigma.desc (fun t => Sigma.ι (fun _ : Z => X) (g • t))
      simp only [Sigma.ι_desc_assoc, Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map', Iso.refl_inv,
        Category.id_comp, Sigma.ι_desc]
      rfl

/-- `copowerBotIso` commutes with the maps of copowers induced by a map of spaces. -/
lemma copowerBotIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (copowerBotIso X).hom ≫ copowerMap (G := Z) Z f =
      copowerMap (G := Z) (Z ⧸ (⊥ : Subgroup Z)) f ≫ (copowerBotIso Y).hom :=
  Action.hom_ext _ _ <| Sigma.hom_ext _ _ fun s => by
    change Sigma.ι (fun _ : Z ⧸ (⊥ : Subgroup Z) => X) s ≫
        Sigma.map' QuotientGroup.quotientBot.toEquiv (fun _ => (Iso.refl X).inv) ≫
        Limits.Sigma.map (fun _ => f) =
      Sigma.ι (fun _ : Z ⧸ (⊥ : Subgroup Z) => X) s ≫ Limits.Sigma.map (fun _ => f) ≫
        Sigma.map' QuotientGroup.quotientBot.toEquiv (fun _ => (Iso.refl Y).inv)
    simp [Sigma.ι_comp_map']

/-- Attaching the vertices `ℤ/⊥ × D⁰` to `∅` is an attachment of cells of orbit type `ℤ/⊥`. -/
theorem mem_vertices_orbit :
    (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms orbitCell)).pushouts
      (initial.to vertices) :=
  have : IsEmpty (copower (G := Z) (Z ⧸ (⊥ : Subgroup Z)) (TopCat.diskBoundary.{0} 0)).V :=
    (copowerEquiv _ _).isEmpty
  (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
    (f := Arrow.mk (initial.to (copower (G := Z) (Z ⧸ (⊥ : Subgroup Z)) (TopCat.disk.{0} 0))))
    (g := Arrow.mk (initial.to vertices)) (Iso.refl _) (copowerBotIso _)
    (initial.hom_ext _ _))).1 (mem_initial_to orbitCell (⊥, 0))

/-- Attaching the edges `ℤ/⊥ × D¹` to the vertices is an attachment of cells of orbit type
`ℤ/⊥`. -/
theorem mem_edge_orbit :
    (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms orbitCell)).pushouts
      (pushout.inl attach edgeCell) :=
  ⟨_, _, orbitCell (⊥, 1), (copowerBotIso _).hom ≫ attach,
    (copowerBotIso _).hom ≫ pushout.inr attach edgeCell,
    MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk _),
    (IsPushout.of_hasPushout attach edgeCell).of_iso (copowerBotIso _).symm (Iso.refl _)
      (copowerBotIso _).symm (Iso.refl _) (by simp) (by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
          copowerBotIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (by simp) (by simp)⟩

/-- The line as a `ℤ`-cell complex with cells of orbit type `ℤ/⊥`: vertices `ℤ/⊥ × D⁰`, then
edges `ℤ/⊥ × D¹`, written as the `cells` field of a `ℤ`-cell complex on the line. -/
def orbitCells : RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 3)) (p : Subgroup Z × ℕ) =>
    copowerMap (G := Z) (Z ⧸ p.1) (diskBoundaryInclusion.{0} p.2)) (initial.to line) :=
  let t := (MorphismProperty.TransfiniteCompositionOfShape.ofComp _ _ mem_vertices_orbit
    mem_edge_orbit).ofOrderIso (finULift.{0} 3)
  let c : RelativeCellComplex.{0} (fun (_ : ULift.{0} (Fin 3)) => orbitCell)
      (initial.to vertices ≫ pushout.inl attach edgeCell) :=
    { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
      attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }
  (initial.hom_ext (initial.to vertices ≫ pushout.inl attach edgeCell) (initial.to line)) ▸ c

end Models.TranslationLine
