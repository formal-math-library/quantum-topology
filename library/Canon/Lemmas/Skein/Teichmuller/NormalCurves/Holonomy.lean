import Mathlib.Tactic.Group
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Holonomy of a locally constant cocycle

Let a space be covered by open sets `V i`, with a function `c i` to a group on each of them such
that the quotients `(c j)⁻¹ * c i` are locally constant.  A map from a simply connected space to it
has a holonomy: a function `u` to the group such that `(c i)⁻¹ * u` is locally constant wherever the
map takes values in `V i`.  Two holonomies of one map differ by a constant on the right.

## Main definitions

* `NormalCurves.Cocycle`: the open sets and the functions.
* `NormalCurves.Cocycle.IsHolonomy`: holonomy along a map.

## Main statements

* `NormalCurves.Cocycle.exists_isHolonomy`: existence.
* `NormalCurves.Cocycle.IsHolonomy.exists_mul_right`: uniqueness up to a constant.
-/

open Set Topology Filter

namespace NormalCurves

variable {X A B G : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [Group G]

/-- An open cover with functions to a group whose quotients are locally constant. -/
structure Cocycle (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] where
  /-- The index set of the cover. -/
  Index : Type
  /-- The open sets. -/
  set : Index → Set X
  isOpen_set : ∀ i, IsOpen (set i)
  exists_mem : ∀ x, ∃ i, x ∈ set i
  /-- The functions. -/
  val : Index → X → G
  eventually_eq : ∀ i j, ∀ x ∈ set i ∩ set j,
    ∀ᶠ y in 𝓝 x, (val j y)⁻¹ * val i y = (val j x)⁻¹ * val i x

namespace Cocycle

variable (c : Cocycle X G)

/-- A function `u` to the group is a holonomy along a map `H` if the quotient of `u` by each
function of the cocycle is locally constant. -/
def IsHolonomy (H : A → X) (u : A → G) : Prop :=
  ∀ i s, H s ∈ c.set i → ∀ᶠ s' in 𝓝 s,
    (c.val i (H s'))⁻¹ * u s' = (c.val i (H s))⁻¹ * u s

variable {c}

/-- Holonomies restrict along continuous maps. -/
theorem IsHolonomy.comp {H : A → X} {u : A → G} (h : c.IsHolonomy H u) {f : B → A}
    (hf : Continuous f) : c.IsHolonomy (H ∘ f) (u ∘ f) :=
  fun i s hs => hf.continuousAt.eventually (h i (f s) hs)

/-- Two holonomies of a map from a connected space differ by a constant on the right. -/
theorem IsHolonomy.exists_mul_right [PreconnectedSpace A] [Nonempty A] {H : A → X} {u u' : A → G}
    (h : c.IsHolonomy H u) (h' : c.IsHolonomy H u') : ∃ g, ∀ s, u' s = u s * g := by
  have hl : IsLocallyConstant fun s => (u s)⁻¹ * u' s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨i, hi⟩ := c.exists_mem (H s)
    filter_upwards [h i s hi, h' i s hi] with s' h₁ h₂
    have := congrArg₂ (fun a b => a⁻¹ * b) h₁ h₂
    simpa [mul_assoc] using this
  obtain ⟨s₀⟩ := ‹Nonempty A›
  exact ⟨(u s₀)⁻¹ * u' s₀, fun s => by
    rw [← hl.apply_eq_of_preconnectedSpace s s₀, mul_inv_cancel_left]⟩

variable (c)

/-- **A map from a simply connected space has a holonomy.** -/
theorem exists_isHolonomy [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (H : C(A, X)) :
    ∃ u : A → G, c.IsHolonomy H u := by
  classical
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose i hi using c.exists_mem
  let Z : FiberBundleCore c.Index X G :=
    { baseSet := c.set
      isOpen_baseSet := c.isOpen_set
      indexAt := i
      mem_baseSet_at := hi
      coordChange := fun i j x v => (c.val j x)⁻¹ * c.val i x * v
      coordChange_self := fun i x _ v => by simp
      continuousOn_coordChange := fun i j => by
        rintro ⟨x, v⟩ ⟨hx, -⟩
        refine ((continuousAt_const (y := (c.val j x)⁻¹ * c.val i x * v)).congr
          ?_).continuousWithinAt
        have h₁ := (continuous_fst.continuousAt (x := (x, v))).eventually (c.eventually_eq i j x hx)
        have h₂ : ∀ᶠ p : X × G in 𝓝 (x, v), p.2 = v :=
          (continuous_snd.continuousAt (x := (x, v))).eventually
            ((isOpen_discrete {v}).mem_nhds rfl)
        filter_upwards [h₁, h₂] with p hp hv
        rw [hp, hv]
      coordChange_comp := fun i j k x _ v => by group }
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨s₀⟩ : Nonempty A := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts H s₀ ⟨H s₀, (1 : G)⟩ rfl
  have hL' : ∀ s, (L s).1 = H s := congrFun hL
  let v : A → G := fun s => (L s).2
  refine ⟨fun s => c.val (i (H s)) (H s) * v s, fun j s hs => ?_⟩
  have hj : ∀ s, (Z.localTriv j (L s)).2 =
      (c.val j (H s))⁻¹ * (c.val (i (H s)) (H s) * v s) := fun s => by
    rw [Z.localTriv_apply, ← hL' s]
    exact mul_assoc _ _ _
  have hc : ContinuousAt (fun s => (Z.localTriv j (L s)).2) s :=
    continuous_snd.continuousAt.comp (((Z.localTriv j).continuousAt
      ((Z.mem_localTriv_source j (L s)).2 ((hL' s).symm ▸ hs))).comp L.continuous.continuousAt)
  filter_upwards [hc.eventually ((isOpen_discrete {(Z.localTriv j (L s)).2}).mem_nhds rfl)]
    with s' hs'
  rw [← hj, ← hj]
  exact hs'

end Cocycle

end NormalCurves
