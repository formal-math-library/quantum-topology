/-
The change along homotopic paths of functions which are determined up to a period.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.LinePath
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Functions with periods along homotopic paths

Let the values of a function modulo a period depend continuously on the point.  Then the total
change of the function along a path only depends on the homotopy class of the path.

## Main result

* `Supplements.sub_eq_sub_of_homotopic_linePath`: the change along curves on the real line.
-/

open Filter Topology unitInterval

namespace Supplements

variable {X : Type*} [TopologicalSpace X] {x y : X} {T : ℝ} (θ : C(X, AddCircle T))

/-- The change of a function along homotopic paths is the same. -/
private theorem sub_eq_sub_of_homotopic {p p' : Path x y} (h : p.Homotopic p') {L L' : C(I, ℝ)}
    (hL : ∀ s, (L s : AddCircle T) = θ (p s)) (hL' : ∀ s, (L' s : AddCircle T) = θ (p' s)) :
    L 1 - L 0 = L' 1 - L' 0 := by
  have hc := AddCircle.isCoveringMap_coe T
  let M : C(I, ℝ) := ⟨fun s => L' s + (L 0 - L' 0), by fun_prop⟩
  have h0 : ((L 0 - L' 0 : ℝ) : AddCircle T) = 0 := by
    rw [AddCircle.coe_sub, hL, hL', p.source, p'.source, sub_self]
  have hM (s : I) : (M s : AddCircle T) = θ (p' s) := by
    rw [← hL', ← add_zero (L' s : AddCircle T), ← h0]
    rfl
  have h1 : M 0 = L 0 := add_sub_cancel _ _
  have h2 := hc.liftPath_apply_one_eq_of_homotopicRel
    (ContinuousMap.HomotopicRel.comp_continuousMap h θ) (L 0) (hL 0).symm
    ((hM 0).symm.trans (congrArg _ h1))
  have h3 : L = hc.liftPath (θ.comp p.toContinuousMap) (L 0) (hL 0).symm :=
    (hc.eq_liftPath_iff' _).2 ⟨funext hL, rfl⟩
  have h4 : M = hc.liftPath (θ.comp p'.toContinuousMap) (L 0) ((hM 0).symm.trans (congrArg _ h1)) :=
    (hc.eq_liftPath_iff' _).2 ⟨funext hM, h1⟩
  have h5 : L 1 = L' 1 + (L 0 - L' 0) :=
    (congrArg (· 1) h3).trans (h2.trans (congrArg (· 1) h4).symm)
  linarith

/-- The values modulo the period along a path through a curve. -/
private theorem coe_linePath {f : ℝ → X} (hf : Continuous f) (hx : Tendsto f atBot (𝓝 x))
    (hy : Tendsto f atTop (𝓝 y)) {L : ℝ → ℝ} {s t : ℝ} (hL : Continuous L)
    (hs : Tendsto L atBot (𝓝 s)) (ht : Tendsto L atTop (𝓝 t))
    (h : ∀ r, (L r : AddCircle T) = θ (f r)) (r : I) :
    (linePath hL hs ht r : AddCircle T) = θ (linePath hf hx hy r) := by
  have h1 {l : Filter ℝ} [l.NeBot] {x : X} {s : ℝ} (hx : Tendsto f l (𝓝 x))
      (hs : Tendsto L l (𝓝 s)) : (s : AddCircle T) = θ x :=
    tendsto_nhds_unique (((AddCircle.isCoveringMap_coe T).continuous.tendsto s).comp hs)
      ((((map_continuous θ).tendsto x).comp hx).congr fun r => (h r).symm)
  obtain rfl | rfl | ⟨r, rfl⟩ := eq_or_eq_or_exists_sigmoid r
  · rw [Path.source, Path.source, h1 hx hs]
  · rw [Path.target, Path.target, h1 hy ht]
  · rw [linePath_sigmoid, linePath_sigmoid, h]

/-- **The change of a function** along curves on the real line is the same if they run through
homotopic paths and the values modulo a period are a function of the point. -/
theorem sub_eq_sub_of_homotopic_linePath {f f' : ℝ → X} {hf : Continuous f}
    {hx : Tendsto f atBot (𝓝 x)} {hy : Tendsto f atTop (𝓝 y)} {hf' : Continuous f'}
    {hx' : Tendsto f' atBot (𝓝 x)} {hy' : Tendsto f' atTop (𝓝 y)}
    (h : (linePath hf hx hy).Homotopic (linePath hf' hx' hy')) {L L' : ℝ → ℝ} {s t s' t' : ℝ}
    (hL : Continuous L) (hs : Tendsto L atBot (𝓝 s)) (ht : Tendsto L atTop (𝓝 t))
    (hL' : Continuous L') (hs' : Tendsto L' atBot (𝓝 s')) (ht' : Tendsto L' atTop (𝓝 t'))
    (h1 : ∀ r, (L r : AddCircle T) = θ (f r)) (h1' : ∀ r, (L' r : AddCircle T) = θ (f' r)) :
    t - s = t' - s' := by
  simpa using sub_eq_sub_of_homotopic θ h (L := linePath hL hs ht) (L' := linePath hL' hs' ht')
    (coe_linePath θ hf hx hy hL hs ht h1) (coe_linePath θ hf' hx' hy' hL' hs' ht' h1')

end Supplements
