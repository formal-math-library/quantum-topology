/-
Iterated reduced suspensions of a pointed space, as quotients of cylinders, and the loops that
collapse the boundary of the cube onto the iterated suspensions of the two-point space.
-/
import Canon.Lemmas.StableHomotopy.CollapseLoop
import Mathlib.Topology.CompactOpen

/-!
# Iterated reduced suspensions

The reduced suspension `S¹ ∧ Z` of a pointed space `Z` is built as the quotient of the cylinder
`I × Z` by the points on the two ends and over the base point.  Its iterates `S^k ∧ Z` come with
the quotient maps `I × (S^k ∧ Z) → S^(k+1) ∧ Z`, which are the structure maps of the suspension
spectrum of `Z`.  For the two-point space `S⁰` the spaces `S^k ∧ S⁰` are models of the spheres:
they are compact Hausdorff, and the loop `I^k → S^k ∧ S⁰` obtained by iterating the quotient maps
collapses exactly the boundary of the cube, so that its class in `π_k` is not trivial for `k ≥ 1`.

## Main definitions and results

* `SuspensionTower.PointedSpace`: a pointed space; `PointedSpace.susp`, `PointedSpace.iter`: its
  reduced suspension and its iterated reduced suspensions; `PointedSpace.glue`: the quotient map
  from the cylinder, with `PointedSpace.glue_eq_iff`; `PointedSpace.suspLift`: maps out of the
  reduced suspension.
* `SuspensionTower.t2Space_susp`, `compactSpace_t2Space_iter`: reduced suspensions of compact
  Hausdorff spaces are compact Hausdorff.
* `SuspensionTower.sphereZero`, `SuspensionTower.collapseLoop`: the two-point space and the
  collapse loops of its iterated suspensions; `mk_collapseLoop_ne_const`: their classes are not
  trivial.
-/

universe u

open scoped unitInterval Topology

namespace SuspensionTower

/-- The points of the cylinder `I × Z` that the reduced suspension collapses: those on an end
of the interval or over the base point `z`. -/
def Collapsed {Z : Type u} (z : Z) (p : I × Z) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = z

/-- The equivalence relation on the cylinder `I × Z` that identifies all collapsed points. -/
def setoid {Z : Type u} (z : Z) : Setoid (I × Z) where
  r p q := p = q ∨ (Collapsed z p ∧ Collapsed z q)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) fun ⟨a, b⟩ => Or.inr ⟨b, a⟩,
    fun {p q r} h₁ h₂ => by
      rcases h₁ with rfl | ⟨a, b⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, d⟩
        · exact Or.inr ⟨a, b⟩
        · exact Or.inr ⟨a, d⟩⟩

/-- The quotient of `I × Z` by the collapsed points is Hausdorff when `Z` is compact Hausdorff:
two distinct classes have disjoint closed fibres in `I × Z`, and disjoint open neighbourhoods of
the fibres shrink to open sets that are unions of fibres. -/
theorem t2Space_quotient {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (z : Z) :
    T2Space (Quotient (setoid z)) := by
  let A : Set (I × Z) := {p | Collapsed z p}
  have hA : IsClosed A :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
  -- the largest union of fibres inside an open set is open, and its image is open
  have shrink : ∀ U : Set (I × Z), IsOpen U →
      IsOpen ((Quotient.mk (setoid z)) '' (U ∩ (Aᶜ ∪ {_r | A ⊆ U}))) := by
    intro U hU
    have hsat : (Quotient.mk (setoid z)) ⁻¹'
        ((Quotient.mk (setoid z)) '' (U ∩ (Aᶜ ∪ {_r | A ⊆ U}))) =
          U ∩ (Aᶜ ∪ {_r | A ⊆ U}) := by
      ext r
      constructor
      · rintro ⟨r', ⟨hr'U, hr'⟩, e⟩
        rcases Quotient.exact e with rfl | ⟨h1, h2⟩
        · exact ⟨hr'U, hr'⟩
        · have hAU : A ⊆ U := hr'.resolve_left fun h => h h1
          exact ⟨hAU h2, Or.inr hAU⟩
      · exact fun hr => ⟨r, hr, rfl⟩
    refine isOpen_coinduced.2 ?_
    change IsOpen ((Quotient.mk (setoid z)) ⁻¹'
      ((Quotient.mk (setoid z)) '' (U ∩ (Aᶜ ∪ {_r | A ⊆ U}))))
    rw [hsat]
    exact hU.inter (hA.isOpen_compl.union isOpen_const)
  refine ⟨fun x y hxy => ?_⟩
  induction x using Quotient.inductionOn with
  | _ p =>
  induction y using Quotient.inductionOn with
  | _ q =>
  let F : I × Z → Set (I × Z) := fun p => {p} ∪ (A ∩ {_r | p ∈ A})
  have hF : ∀ p, IsClosed (F p) := fun p => isClosed_singleton.union (hA.inter isClosed_const)
  have hFmem : ∀ p r, r ∈ F p → (setoid z).r r p := by
    rintro p r (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩
  have hdisj : Disjoint (F p) (F q) :=
    Set.disjoint_left.2 fun r hrp hrq => hxy (Quotient.sound ((setoid z).trans
      ((setoid z).symm (hFmem p r hrp)) (hFmem q r hrq)))
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hF p).isCompact (hF q).isCompact hdisj
  have hmem : ∀ (p : I × Z) (W : Set (I × Z)), F p ⊆ W → p ∈ W ∩ (Aᶜ ∪ {_r | A ⊆ W}) := by
    intro p W hW
    refine ⟨hW (Or.inl rfl), ?_⟩
    by_cases hp : p ∈ A
    · exact Or.inr fun r hr => hW (Or.inr ⟨hr, hp⟩)
    · exact Or.inl hp
  refine ⟨_, _, shrink U hU, shrink V hV, ⟨p, hmem p U hpU, rfl⟩, ⟨q, hmem q V hqV, rfl⟩,
    Set.disjoint_left.2 ?_⟩
  rintro _ ⟨a, ⟨haU, ha⟩, rfl⟩ ⟨b, ⟨hbV, hb⟩, e⟩
  rcases Quotient.exact e with rfl | ⟨h1, h2⟩
  · exact Set.disjoint_left.1 hUV haU hbV
  · have hAV : A ⊆ V := hb.resolve_left fun h => h h1
    exact Set.disjoint_left.1 hUV haU (hAV h2)

/-- A pointed space. -/
structure PointedSpace where
  /-- The underlying type. -/
  carrier : Type u
  /-- The topology. -/
  [top : TopologicalSpace carrier]
  /-- The base point. -/
  base : carrier

/-- The topology of the underlying space of a pointed space. -/
instance (Z : PointedSpace.{u}) : TopologicalSpace Z.carrier := Z.top

namespace PointedSpace

/-- The reduced suspension `S¹ ∧ Z` of a pointed space: the quotient of the cylinder `I × Z` by
the collapsed points, pointed by their class. -/
def susp (Z : PointedSpace.{u}) : PointedSpace.{u} where
  carrier := Quotient (setoid Z.base)
  base := ⟦(0, Z.base)⟧

/-- The quotient map `I × Z → S¹ ∧ Z`. -/
def glue (Z : PointedSpace.{u}) : C(I × Z.carrier, Z.susp.carrier) :=
  ⟨Quotient.mk (setoid Z.base), continuous_quotient_mk'⟩

/-- Two points of the cylinder have the same image in the reduced suspension exactly when they
are equal or both collapsed. -/
theorem glue_eq_iff (Z : PointedSpace.{u}) (p q : I × Z.carrier) :
    Z.glue p = Z.glue q ↔ p = q ∨ (Collapsed Z.base p ∧ Collapsed Z.base q) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The image of a point of the cylinder is the base point exactly when the point is collapsed. -/
theorem glue_eq_base_iff (Z : PointedSpace.{u}) (p : I × Z.carrier) :
    Z.glue p = Z.susp.base ↔ Collapsed Z.base p := by
  refine (Z.glue_eq_iff p (0, Z.base)).trans ⟨?_, fun h => Or.inr ⟨h, Or.inl rfl⟩⟩
  rintro (rfl | ⟨h, -⟩)
  · exact Or.inl rfl
  · exact h

/-- The quotient map `I × Z → S¹ ∧ Z` takes the points at the time `0` to the base point. -/
theorem glue_zero (Z : PointedSpace.{u}) (x : Z.carrier) : Z.glue (0, x) = Z.susp.base :=
  (Z.glue_eq_base_iff _).2 (Or.inl rfl)

/-- The quotient map `I × Z → S¹ ∧ Z` takes the points at the time `1` to the base point. -/
theorem glue_one (Z : PointedSpace.{u}) (x : Z.carrier) : Z.glue (1, x) = Z.susp.base :=
  (Z.glue_eq_base_iff _).2 (Or.inr (Or.inl rfl))

/-- The quotient map `I × Z → S¹ ∧ Z` takes the points over the base point of `Z` to the base point.
-/
theorem glue_base (Z : PointedSpace.{u}) (t : I) : Z.glue (t, Z.base) = Z.susp.base :=
  (Z.glue_eq_base_iff _).2 (Or.inr (Or.inr rfl))

/-- Every point of the reduced suspension is the image of a point of the cylinder. -/
theorem glue_surjective (Z : PointedSpace.{u}) : Function.Surjective Z.glue :=
  Quotient.mk_surjective

/-- A continuous map on the cylinder `I × Z` that is constant on the collapsed points descends
to the reduced suspension. -/
def suspLift (Z : PointedSpace.{u}) {Y : Type*} [TopologicalSpace Y] (g : C(I × Z.carrier, Y))
    (hg : ∀ p q, Collapsed Z.base p → Collapsed Z.base q → g p = g q) : C(Z.susp.carrier, Y) :=
  ⟨Quotient.lift g (by
      rintro p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact hg p q hp hq),
    Continuous.quotient_lift g.continuous _⟩

/-- The map on the reduced suspension induced by a map `g` on the cylinder takes the class of a
point `p` of the cylinder to `g p`. -/
@[simp]
theorem suspLift_glue (Z : PointedSpace.{u}) {Y : Type*} [TopologicalSpace Y]
    (g : C(I × Z.carrier, Y)) (hg : ∀ p q, Collapsed Z.base p → Collapsed Z.base q → g p = g q)
    (p : I × Z.carrier) : Z.suspLift g hg (Z.glue p) = g p :=
  rfl

/-- The iterated reduced suspensions `S^k ∧ Z` of a pointed space. -/
def iter (Z : PointedSpace.{u}) : ℕ → PointedSpace.{u}
  | 0 => Z
  | k + 1 => (Z.iter k).susp

end PointedSpace

/-- The reduced suspension of a compact space is compact. -/
theorem compactSpace_susp (Z : PointedSpace.{u}) [CompactSpace Z.carrier] :
    CompactSpace Z.susp.carrier :=
  Quotient.compactSpace

/-- The reduced suspension of a compact Hausdorff space is Hausdorff. -/
theorem t2Space_susp (Z : PointedSpace.{u}) [CompactSpace Z.carrier] [T2Space Z.carrier] :
    T2Space Z.susp.carrier :=
  t2Space_quotient Z.base

/-- The iterated reduced suspensions of a compact Hausdorff pointed space are compact
Hausdorff. -/
theorem compactSpace_t2Space_iter (Z : PointedSpace.{u}) [CompactSpace Z.carrier]
    [T2Space Z.carrier] (k : ℕ) : CompactSpace (Z.iter k).carrier ∧ T2Space (Z.iter k).carrier := by
  induction k with
  | zero => exact ⟨‹CompactSpace Z.carrier›, ‹T2Space Z.carrier›⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    exact ⟨compactSpace_susp (Z.iter k), t2Space_susp (Z.iter k)⟩

/-- The two-point space `S⁰`, pointed by `false`. -/
def sphereZero : PointedSpace.{u} := ⟨ULift.{u} Bool, ⟨false⟩⟩

/-- The spaces `S^k ∧ S⁰` are Hausdorff. -/
theorem t2Space_iter_sphereZero (k : ℕ) : T2Space (sphereZero.{u}.iter k).carrier :=
  haveI : CompactSpace (sphereZero.{u}).carrier := (inferInstance : CompactSpace (ULift.{u} Bool))
  haveI : T2Space (sphereZero.{u}).carrier := (inferInstance : T2Space (ULift.{u} Bool))
  (compactSpace_t2Space_iter sphereZero k).2

/-- The loop `I^k → S^k ∧ S⁰` that collapses the boundary of the cube: the point of `S⁰` other
than the base point for `k = 0`, and then `(t₀, t₁, …, t_k) ↦ [t₀, c_k (t₁, …, t_k)]`. -/
def collapseLoop : ∀ k, GenLoop (Fin k) (sphereZero.{u}.iter k).carrier (sphereZero.iter k).base
  | 0 => ⟨ContinuousMap.const _ (ULift.up true), fun _ ⟨i, _⟩ => i.elim0⟩
  | k + 1 =>
    ⟨(sphereZero.iter k).glue.comp ⟨fun y => (y 0, collapseLoop k fun i => y i.succ),
        (continuous_apply 0).prodMk ((collapseLoop k).1.continuous.comp
          (continuous_pi fun i => continuous_apply i.succ))⟩, by
      rintro y ⟨i, hi⟩
      refine ((sphereZero.iter k).glue_eq_base_iff _).2 ?_
      induction i using Fin.cases with
      | zero => exact hi.elim Or.inl fun h => Or.inr (Or.inl h)
      | succ j => exact Or.inr (Or.inr ((collapseLoop k).2 _ ⟨j, hi⟩))⟩

/-- The value of the next collapse loop. -/
theorem collapseLoop_succ (k : ℕ) (y : Fin (k + 1) → I) :
    collapseLoop.{u} (k + 1) y =
      (sphereZero.iter k).glue (y 0, collapseLoop k fun i => y i.succ) :=
  rfl

/-- A point of the cube whose first coordinate and remaining coordinates give a collapsed point
lies on the boundary, and conversely. -/
theorem collapsed_iff_mem_boundary (k : ℕ)
    (ih : ∀ v : Fin k → I, collapseLoop.{u} k v = (sphereZero.iter k).base ↔
      v ∈ Cube.boundary (Fin k)) (y : Fin (k + 1) → I) :
    Collapsed (sphereZero.{u}.iter k).base (y 0, collapseLoop k fun i => y i.succ) ↔
      y ∈ Cube.boundary (Fin (k + 1)) := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨i, hi⟩ := (ih _).1 h
      exact ⟨i.succ, hi⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact hi.elim Or.inl fun h => Or.inr (Or.inl h)
    | succ j => exact Or.inr (Or.inr ((ih _).2 ⟨j, hi⟩))

/-- A collapse loop takes the base point exactly on the boundary of the cube. -/
theorem collapseLoop_eq_base_iff (k : ℕ) (y : Fin k → I) :
    collapseLoop.{u} k y = (sphereZero.iter k).base ↔ y ∈ Cube.boundary (Fin k) := by
  induction k with
  | zero =>
    constructor
    · intro h
      exact Bool.noConfusion (congrArg ULift.down h)
    · rintro ⟨i, -⟩
      exact i.elim0
  | succ k ih =>
    rw [← collapsed_iff_mem_boundary k ih y, collapseLoop_succ]
    exact (sphereZero.iter k).glue_eq_base_iff _

/-- A collapse loop identifies two points only if both lie on the boundary of the cube. -/
theorem eq_of_collapseLoop_eq (k : ℕ) (y y' : Fin k → I)
    (h : collapseLoop.{u} k y = collapseLoop k y') :
    (y ∈ Cube.boundary (Fin k) ∧ y' ∈ Cube.boundary (Fin k)) ∨ y = y' := by
  induction k with
  | zero => exact Or.inr (funext fun i => i.elim0)
  | succ k ih =>
    rw [collapseLoop_succ, collapseLoop_succ] at h
    rcases ((sphereZero.iter k).glue_eq_iff _ _).1 h with e | ⟨h₁, h₂⟩
    · rcases ih _ _ (congrArg Prod.snd e) with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | e'
      · exact Or.inl ⟨⟨i.succ, hi⟩, ⟨j.succ, hj⟩⟩
      · refine Or.inr (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => exact congrArg Prod.fst e
        | succ j => exact congrFun e' j
    · exact Or.inl ⟨(collapsed_iff_mem_boundary k (collapseLoop_eq_base_iff k) y).1 h₁,
        (collapsed_iff_mem_boundary k (collapseLoop_eq_base_iff k) y').1 h₂⟩

/-- Every point of `S^k ∧ S⁰` other than the base point is a value of the collapse loop. -/
theorem eq_base_or_exists_collapseLoop_eq (k : ℕ) (z : (sphereZero.{u}.iter k).carrier) :
    z = (sphereZero.iter k).base ∨ ∃ y, collapseLoop k y = z := by
  induction k with
  | zero =>
    obtain ⟨b⟩ := z
    cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨fun i => i.elim0, rfl⟩
  | succ k ih =>
    obtain ⟨p, rfl⟩ := (sphereZero.iter k).glue_surjective z
    rcases ih p.2 with h | ⟨y, hy⟩
    · exact Or.inl (((sphereZero.iter k).glue_eq_base_iff p).2 (Or.inr (Or.inr h)))
    · refine Or.inr ⟨Fin.cons p.1 y, ?_⟩
      rw [collapseLoop_succ]
      exact congrArg (fun w => (sphereZero.iter k).glue (p.1, w)) hy

/-- The collapse loop of a cube of positive dimension is onto. -/
theorem collapseLoop_surjective (k : ℕ) (hk : 0 < k) :
    Function.Surjective (collapseLoop.{u} k) := by
  intro z
  rcases eq_base_or_exists_collapseLoop_eq k z with rfl | h
  · exact ⟨fun _ => 0, (collapseLoop_eq_base_iff k _).2 ⟨⟨0, hk⟩, Or.inl rfl⟩⟩
  · exact h

/-- The class of a collapse loop of positive dimension in the homotopy group `π_k (S^k ∧ S⁰)` is
not the class of the constant loop. -/
theorem mk_collapseLoop_ne_const (k : ℕ) (hk : 0 < k) :
    (⟦collapseLoop.{u} k⟧ :
      HomotopyGroup (Fin k) (sphereZero.iter k).carrier (sphereZero.iter k).base) ≠
        ⟦GenLoop.const⟧ :=
  haveI : T2Space (sphereZero.{u}.iter k).carrier := t2Space_iter_sphereZero k
  HomotopyGroup.mk_ne_const_of_collapse hk (collapseLoop k) (collapseLoop_surjective k hk)
    (eq_of_collapseLoop_eq k)

/-- The point of the circle `S¹ ∧ S⁰` at the middle of the interval is not the base point. -/
theorem glue_half_ne_base :
    (sphereZero.{u}.iter 0).glue (⟨1 / 2, by norm_num, by norm_num⟩, ⟨true⟩) ≠
      (sphereZero.iter 1).base := by
  intro h
  rcases ((sphereZero.{u}.iter 0).glue_eq_base_iff _).1 h with h | h | h
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact Bool.noConfusion (congrArg ULift.down h)

end SuspensionTower
