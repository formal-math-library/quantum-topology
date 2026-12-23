import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Path components and loop spaces

Facts on the loop space `Ω X x` of a pointed space and on homotopy equivalences.

* `ContinuousMap.HomotopyEquiv.zerothHomotopyEquiv`: a homotopy equivalence induces a bijection
  between the sets of path components.
* `Path.zerothHomotopyEquivFundamentalGroup`: the path components of the loop space are the
  elements of the fundamental group.
* `Path.eq_refl_of_totallyDisconnected`: the loop space of a totally disconnected space is a
  point.
* `Path.contractibleSpace_zero`: the loop space at the origin of a real topological vector
  space is contractible.
* `ContractibleSpace.constHomotopyEquiv`: two contractible spaces with chosen points are
  homotopy equivalent by the constant maps to these points.
-/

open scoped Topology.Homotopy ContinuousMap unitInterval

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map between the sets of path components that a continuous map induces. -/
def ContinuousMap.zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f fun _ _ h => h.map f.continuous

/-- Homotopic maps induce the same map between the sets of path components. -/
theorem ContinuousMap.Homotopic.zerothHomotopyMap_eq {f g : C(X, Y)} (h : f.Homotopic g) :
    f.zerothHomotopyMap = g.zerothHomotopyMap := by
  obtain ⟨H⟩ := h
  funext c
  induction c using ZerothHomotopy.rec with
  | mk x => exact Quotient.sound ⟨H.evalAt x⟩

/-- A homotopy equivalence induces a bijection between the sets of path components. -/
def ContinuousMap.HomotopyEquiv.zerothHomotopyEquiv (e : X ≃ₕ Y) :
    ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := e.toFun.zerothHomotopyMap
  invFun := e.invFun.zerothHomotopyMap
  left_inv c := by
    have h := congrFun e.left_inv.zerothHomotopyMap_eq c
    induction c using ZerothHomotopy.rec with
    | mk x => exact h
  right_inv c := by
    have h := congrFun e.right_inv.zerothHomotopyMap_eq c
    induction c using ZerothHomotopy.rec with
    | mk x => exact h

/-- Two loops are joined by a path in the loop space exactly when they are homotopic relative
to their endpoints. -/
theorem Path.joined_iff_homotopic {x : X} (p q : Path x x) : Joined p q ↔ p.Homotopic q := by
  constructor
  · rintro ⟨Γ⟩
    refine ⟨{
      toFun := fun st => Γ st.1 st.2
      continuous_toFun := by
        have h : Continuous fun st : I × I => (Γ st.1, st.2) := by fun_prop
        exact (continuous_eval (F := Path x x)).comp h
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun s t ht => by
        rcases ht with rfl | rfl <;> simp }⟩
  · rintro ⟨F⟩
    exact ⟨{
      toFun := fun s => F.eval s
      continuous_toFun := Path.continuous_uncurry_iff.mp F.continuous
      source' := F.eval_zero
      target' := F.eval_one }⟩

/-- The path components of the loop space of a pointed space are the elements of its
fundamental group. -/
def Path.zerothHomotopyEquivFundamentalGroup (x : X) :
    ZerothHomotopy (Ω X x) ≃ FundamentalGroup X x :=
  Quot.congrRight fun p q => Path.joined_iff_homotopic p q

/-- In a totally disconnected space every loop is constant. -/
theorem Path.eq_refl_of_totallyDisconnected [TotallyDisconnectedSpace X] {x : X} (p : Path x x) :
    p = Path.refl x := by
  ext t
  have h : (Set.range p).Subsingleton := (isPreconnected_range p.continuous).subsingleton
  simpa using h ⟨t, rfl⟩ ⟨0, rfl⟩

/-- The loop space of a totally disconnected space has one point. -/
instance Path.instSubsingletonOfTotallyDisconnected [TotallyDisconnectedSpace X] {x : X} :
    Subsingleton (Path x x) :=
  ⟨fun p q => by rw [p.eq_refl_of_totallyDisconnected, q.eq_refl_of_totallyDisconnected]⟩

/-- The loop space at the origin of a real topological vector space is contractible: the loops
`(1 - s) • γ` contract it to the constant loop. -/
theorem Path.contractibleSpace_zero (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] :
    ContractibleSpace (Ω E 0) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨Path.refl 0, ⟨?_⟩⟩
  let Γ : I × Path (0 : E) 0 → Path (0 : E) 0 := fun sγ =>
    { toFun := fun t => (1 - (sγ.1 : ℝ)) • sγ.2 t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hΓ : Continuous Γ := by
    refine Path.continuous_uncurry_iff.mp ?_
    have h : Continuous fun q : (I × Path (0 : E) 0) × I => (1 - (q.1.1 : ℝ)) • q.1.2 q.2 := by
      have h2 : Continuous fun q : (I × Path (0 : E) 0) × I => q.1.2 q.2 :=
        (continuous_eval (F := Path (0 : E) 0)).comp
          (show Continuous fun q : (I × Path (0 : E) 0) × I => (q.1.2, q.2) by fun_prop)
      fun_prop
    exact h
  exact
    { toFun := Γ
      continuous_toFun := hΓ
      map_zero_left := fun γ => by
        ext t
        simp [Γ]
      map_one_left := fun γ => by
        ext t
        simp [Γ] }

/-- In a contractible space every constant map is homotopic to the identity. -/
theorem ContractibleSpace.homotopic_const_id (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (x : X) :
    (ContinuousMap.const X x).Homotopic (ContinuousMap.id X) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  exact (hy.trans ⟨(PathConnectedSpace.somePath y x).toHomotopyConst⟩).symm

/-- Two contractible spaces with chosen points are homotopy equivalent by the constant maps to
the chosen points. -/
def ContractibleSpace.constHomotopyEquiv [ContractibleSpace X] [ContractibleSpace Y] (x : X)
    (y : Y) : X ≃ₕ Y where
  toFun := ContinuousMap.const X y
  invFun := ContinuousMap.const Y x
  left_inv := ContractibleSpace.homotopic_const_id X x
  right_inv := ContractibleSpace.homotopic_const_id Y y

@[simp]
theorem ContractibleSpace.constHomotopyEquiv_apply [ContractibleSpace X] [ContractibleSpace Y]
    (x : X) (y : Y) (a : X) : ContractibleSpace.constHomotopyEquiv x y a = y :=
  rfl
