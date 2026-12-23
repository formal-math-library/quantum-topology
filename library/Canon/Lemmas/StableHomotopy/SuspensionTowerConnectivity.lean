/-
The iterated suspensions of the two-point space are highly connected.
-/
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Lemmas.StableHomotopy.SuspensionTower

/-!
# Connectivity of the iterated suspensions of the two-point space

A Hausdorff space onto which a cube `I^k`, `k ≥ 1`, maps by a loop that identifies only points of
the boundary is homeomorphic to the round `k`-sphere, so its homotopy groups `π_a` vanish for
`0 < a < k`.  This applies to the spaces `S^k ∧ S⁰` of the suspension spectrum of the two-point
space, with their collapse loops.

## Main results

* `GenLoop.nonempty_homeomorph_sphere_of_collapse`: the homeomorphism with the round sphere.
* `HomotopyGroup.subsingleton_of_collapse`: the vanishing of `π_a` for `0 < a < k`.
* `SuspensionTower.subsingleton_homotopyGroup_iter_sphereZero`: `π_a (S^b ∧ S⁰)` is trivial for
  `0 < a < b`.
-/

universe u

open Set Metric
open scoped unitInterval Topology Topology.Homotopy

open SphereCollapse in
/-- A Hausdorff space `Z` with a generalized loop `q : I^k → Z`, `k ≥ 1`, that is onto and
identifies two points only when both lie on the boundary of the cube is homeomorphic to the round
`k`-sphere: `q` factors through the collapse loop of the sphere by a continuous bijection of a
compact space onto a Hausdorff space. -/
theorem GenLoop.nonempty_homeomorph_sphere_of_collapse {k : ℕ} (hk : 0 < k) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {z : Z} (q : Ω^ (Fin k) Z z) (hsurj : Function.Surjective q)
    (hinj : ∀ u u', q u = q u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ Z) := by
  have hc : Continuous (collapse k) := (collapse k).1.continuous
  have hcs : Function.Surjective (collapse k) := collapse_surjective hk
  have hcq : Topology.IsQuotientMap (collapse k) := hc.isClosedMap.isQuotientMap hc hcs
  have hfac : Function.FactorsThrough q.1 (collapse k) := by
    intro u u' hu
    rcases eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (q.2 u hb).trans (q.2 u' hb').symm
    · rfl
  let φ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Z) := hcq.lift q.1 hfac
  have hφ : ∀ u, φ (collapse k u) = q u := fun u =>
    congrArg (fun f : C(Fin k → I, Z) => f u) (hcq.lift_comp q.1 hfac)
  have hφinj : Function.Injective φ := by
    intro y y' hy
    obtain ⟨u, rfl⟩ := hcs y
    obtain ⟨u', rfl⟩ := hcs y'
    rw [hφ, hφ] at hy
    rcases hinj u u' hy with ⟨hb, hb'⟩ | rfl
    · exact ((collapse k).2 u hb).trans ((collapse k).2 u' hb').symm
    · rfl
  have hφsurj : Function.Surjective φ := fun y => by
    obtain ⟨u, rfl⟩ := hsurj y
    exact ⟨collapse k u, hφ u⟩
  exact ⟨φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)⟩

/-- A Hausdorff space `Z` with a generalized loop `I^k → Z` that is onto and identifies two
points only when both lie on the boundary of the cube has trivial homotopy groups `π_a` for
`0 < a < k`, as the `k`-sphere has. -/
theorem HomotopyGroup.subsingleton_of_collapse {a k : ℕ} (ha : 0 < a) (hak : a < k) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {z : Z} (q : Ω^ (Fin k) Z z) (hsurj : Function.Surjective q)
    (hinj : ∀ u u', q u = q u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    Subsingleton (HomotopyGroup (Fin a) Z z) := by
  obtain ⟨e⟩ := GenLoop.nonempty_homeomorph_sphere_of_collapse (ha.trans hak) q hsurj hinj
  have h := HomotopyGroup.subsingleton_of_homeomorph e (N := Fin a)
    (EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt ha hak (e.symm z))
  rwa [e.apply_symm_apply] at h

namespace SuspensionTower

/-- The homotopy group `π_a (S^b ∧ S⁰)` of an iterated suspension of the two-point space is
trivial for `0 < a < b`. -/
theorem subsingleton_homotopyGroup_iter_sphereZero {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Subsingleton
      (HomotopyGroup (Fin a) (sphereZero.{u}.iter b).carrier (sphereZero.iter b).base) :=
  haveI : T2Space (sphereZero.{u}.iter b).carrier := t2Space_iter_sphereZero b
  HomotopyGroup.subsingleton_of_collapse ha hab (collapseLoop b)
    (collapseLoop_surjective b (ha.trans hab)) (eq_of_collapseLoop_eq b)

end SuspensionTower
