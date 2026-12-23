/-
Adding a coordinate to the points of a wedge of spheres.
-/
import Canon.Lemmas.BoxMap.Induced
import Canon.Published5.Burnside.Suspension
import Mathlib.Topology.CompactOpen

/-!
# Adding a coordinate to the points of a wedge of spheres

A point of a sphere of dimension `k`, which is a unit box with its boundary collapsed, and an
element `r` of the unit interval give a point of the sphere of dimension `k + 1`. For wedges of
spheres this is compatible with disjoint box maps: the products of the interval with the boxes of a
collection induce the suspension of its disjoint box map.

## Main definitions

* `Published5.liftWedge`: functions on a wedge of spheres from functions on the boxes.
* `Published5.addCoord r`: the map of a wedge of `k`-spheres that adds the coordinate `r`.

## Main results

* `Published5.continuous_addCoord`: adding a coordinate is continuous.
* `Published5.induced_intervalProd`: adding a coordinate commutes with disjoint box maps.
-/

universe w u

open BoxMap

namespace Published5

variable {k : ℕ} {X : Type u} {Z : Type w}

/-- The function on a wedge of spheres with the value `z₀` at the base point and the values `φ x q`
at the points of the boxes. -/
def liftWedge (z₀ : Z) (φ : X → (Fin k → unitInterval) → Z)
    (h : ∀ x q, (∃ j, q j = 0 ∨ q j = 1) → φ x q = z₀) : Wedge X k → Z :=
  have h' : ∀ a : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}, Wedge.Collapsed a →
      Sum.elim (fun q => φ q.1 q.2) (fun _ => z₀) a = z₀ := by
    rintro (⟨x, q⟩ | _) ha
    exacts [h x q ha, rfl]
  Quot.lift (fun a : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
    Sum.elim (fun q => φ q.1 q.2) (fun _ => z₀) a)
    fun a b hab => (h' a hab.1).trans (h' b hab.2).symm

/-- A family of functions on a wedge of spheres is continuous if the functions on the boxes and at
the base point form continuous families, and the space of parameters is locally compact. -/
theorem continuous_uncurry_wedge [TopologicalSpace Z] {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {φ : Wedge X k → T → Z} (hbase : Continuous (φ Wedge.base))
    (h : ∀ x, Continuous fun q : (Fin k → unitInterval) × T => φ (Wedge.mk x q.1) q.2) :
    Continuous fun q : Wedge X k × T => φ q.1 q.2 := by
  have hz : ∀ z : Wedge X k, Continuous (φ z) := by
    intro z
    induction z using Wedge.ind with
    | hbase => exact hbase
    | hmk x q => exact (h x).comp (Continuous.prodMk_right q)
  exact ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun z => ⟨φ z, hz z⟩, isQuotientMap_quot_mk.continuous_iff.2
      (continuous_sum_dom.2 ⟨continuous_sigma fun x =>
        ContinuousMap.continuous_of_continuous_uncurry _ (h x), continuous_of_discreteTopology⟩)⟩

/-- The map of a wedge of `k`-spheres to the wedge of `(k + 1)`-spheres with the same labels that
gives the points of the boxes the further coordinate `r`, in the first place. -/
def addCoord (r : unitInterval) {X : Type u} : Wedge X k → Wedge X (k + 1) :=
  liftWedge Wedge.base (fun x q => Wedge.mk x (Fin.cons r q)) fun x _ ⟨j, hj⟩ =>
    Wedge.mk_eq_base x ⟨j.succ, hj⟩

/-- A point with the further coordinate `0` or `1` is the base point. -/
theorem addCoord_eq_base {r : unitInterval} (hr : r = 0 ∨ r = 1) {X : Type u} (z : Wedge X k) :
    addCoord r z = Wedge.base := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x q => exact Wedge.mk_eq_base x ⟨0, hr⟩

/-- The point with a further coordinate is continuous in the point and in the coordinate. -/
theorem continuous_addCoord {X : Type u} :
    Continuous fun z : Wedge X k × unitInterval => addCoord z.2 z.1 :=
  continuous_uncurry_wedge (φ := fun z r => addCoord r z) continuous_const fun x =>
    (Wedge.continuous_mk x).comp (Continuous.finCons continuous_snd continuous_fst)

/-- Adding a coordinate commutes with the maps of wedges induced by a collection of little boxes and
by the products of the interval with them. -/
theorem induced_intervalProd {A : Type*} [Finite A] {X : Type u} {Y : Type w} (s : A → X)
    (t : A → Y) (e : Config k s) (r : unitInterval) (z : Wedge X k) :
    induced s t (Burnside.intervalProd s e) (addCoord r z) = addCoord r (induced s t e z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x q =>
    by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < q j ∧ (q j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hq⟩ := h
      rw [induced_mk_of_mem s t e a q hq]
      refine (induced_mk_of_mem_Icc s t (Burnside.intervalProd s e) a (Fin.cons r q)
        (Fin.forall_fin_succ.2 ⟨r.2, fun j => ⟨(hq j).1.le, (hq j).2.le⟩⟩)).trans
        (congrArg (Wedge.mk (t a)) (funext (Fin.forall_fin_succ.2 ⟨?_, fun _ => rfl⟩)))
      simp [Burnside.intervalProd, Config.ofCoord, rescale]
    · rw [induced_mk_of_forall_not s t e x q fun a ha hq => h ⟨a, ha, hq⟩]
      exact induced_mk_of_forall_not s t (Burnside.intervalProd s e) x (Fin.cons r q)
        fun a ha hq => h ⟨a, ha, fun j => hq j.succ⟩

end Published5
