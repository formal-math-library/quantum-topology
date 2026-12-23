/-
The classes dual to the tori of an excision on the models of three-tori.
-/
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample

/-!
# The dual classes of the tori of the example

On the two three-tori the third angle winds once along a circle that crosses the tori once: its
winding modulo two is dual to them.  The winding of the first angle is not: a circle off the tori
has the value one.

## Main results

* `FarTopology.Excision.TorusModel.exists_mem_dualClasses_tori`: the group is not zero.
* `FarTopology.Excision.TorusModel.exists_notMem_dualClasses_tori`: it is not everything.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff
open Set
open CircleModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- The winding modulo two of a map to the circle along loops. -/
def windingClass {Y : Type*} [TopologicalSpace Y] (f : C(Y, Circle)) : signClasses Y :=
  ⟨fun _ γ => (winding (γ.map f.continuous) : ZMod 2),
    fun x γ δ h => winding_parity.1 _ _ _ (h.map f),
    fun x γ δ => by
      show (winding ((γ.trans δ).map f.continuous) : ZMod 2) = _
      rw [Path.map_trans]
      exact winding_parity.2.1 _ _ _,
    fun x y p γ => by
      show (winding (((p.trans γ).trans p.symm).map f.continuous) : ZMod 2) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact winding_parity.2.2 _ _ _ _⟩

/-- Loops with the same points wind alike. -/
theorem winding_congr {x y : Circle} (γ : Path x x) (δ : Path y y) (h : ∀ t, γ t = δ t) :
    winding γ = winding δ := by
  obtain ⟨a, b, Γ, hΓ, e⟩ := hasWinding_winding δ
  exact winding_eq ⟨a, b, Γ, fun t => (hΓ t).trans (h t).symm, e⟩

/-- The third angle on the two three-tori. -/
def pairHeight : C(Pair, Circle) :=
  ⟨fun y => (pairAngles y).2.2, continuous_snd.comp (continuous_snd.comp
    (contMDiff_angles.continuous.sumElim contMDiff_angles.continuous))⟩

/-- The first angle on the two three-tori. -/
def pairFirst : C(Pair, Circle) :=
  ⟨fun y => (pairAngles y).1, continuous_fst.comp
    (contMDiff_angles.continuous.sumElim contMDiff_angles.continuous)⟩

/-- The circle through the third angle. -/
def crossingLoop : Path (copy 0 (mk 1 1 1)) (copy 0 (mk 1 1 1)) :=
  onceAround.map (f := fun u => copy 0 (mk 1 1 u))
    ((isOpenEmbedding_copy 0).continuous.comp
      (continuous_iff_continuousAt.2 fun u : Circle => (contMDiff_mk (I := 𝓡 1) (f := fun _ => 1)
        (g := fun _ => 1) (h := fun v => v) (x := u) contMDiffAt_const contMDiffAt_const
          contMDiffAt_id).continuousAt))

/-- The circle through the first angle at the third angle a half turn. -/
def awayLoop : Path (copy 0 (mk 1 1 (Circle.exp Real.pi))) (copy 0 (mk 1 1 (Circle.exp Real.pi))) :=
  onceAround.map (f := fun u => copy 0 (mk u 1 (Circle.exp Real.pi)))
    ((isOpenEmbedding_copy 0).continuous.comp
      (continuous_iff_continuousAt.2 fun u : Circle => (contMDiff_mk (I := 𝓡 1) (f := fun v => v)
        (g := fun _ => 1) (h := fun _ => Circle.exp Real.pi) (x := u) contMDiffAt_id
          contMDiffAt_const contMDiffAt_const).continuousAt))

/-- **The group of classes of the example is not zero**: a dual class of the tori is one on the
circle that crosses them once. -/
theorem exists_mem_dualClasses_tori : ∃ s ∈ dualClasses torusExample.tori,
    s.1 _ crossingLoop = 1 := by
  refine ⟨windingClass pairHeight, fun x γ hγ => ?_, ?_⟩
  · show (winding _ : ZMod 2) = 0
    rw [winding_eq_zero _ (a := 0), Int.cast_zero]
    rintro ⟨t, ht⟩
    obtain ⟨k, p, hp⟩ := exists_copy (γ t)
    refine hγ ⟨t, rfl⟩ ?_
    rw [← hp]
    refine (mem_coreTori_collar_iff k p).2 ?_
    rw [← pairAngles_copy k p, hp]
    exact ht.trans Circle.exp_zero
  · show (winding _ : ZMod 2) = 1
    rw [winding_congr _ onceAround fun t => by
      show (pairAngles (copy 0 (mk 1 1 (onceAround t)))).2.2 = _
      rw [pairAngles_copy, angles_mk]]
    exact winding_onceAround

/-- **It is not everything**: the first angle winds once along a circle off the tori. -/
theorem exists_notMem_dualClasses_tori :
    ∃ s : signClasses Pair, s ∉ dualClasses torusExample.tori := by
  refine ⟨windingClass pairFirst, fun h => ?_⟩
  have h0 : (winding (awayLoop.map pairFirst.continuous) : ZMod 2) = 0 :=
    h _ awayLoop (by
      rintro _ ⟨t, rfl⟩ hT
      have h1 := (mem_coreTori_collar_iff 0 (mk (onceAround t) 1 (Circle.exp Real.pi))).1 hT
      rw [angles_mk] at h1
      exact exp_ne_one (t := Real.pi) (by positivity) (by
        rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) h1)
  have h1 : (winding (awayLoop.map pairFirst.continuous) : ZMod 2) = 1 := by
    rw [winding_congr _ onceAround fun t => by
      show (pairAngles (copy 0 (mk (onceAround t) 1 (Circle.exp Real.pi)))).1 = _
      rw [pairAngles_copy, angles_mk]]
    exact winding_onceAround
  exact zero_ne_one (α := ZMod 2) (h0.symm.trans h1)

end FarTopology.Excision.TorusModel

end
