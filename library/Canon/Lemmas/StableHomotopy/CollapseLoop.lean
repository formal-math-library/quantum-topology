/-
A generalized loop that collapses exactly the boundary of the cube is not null-homotopic.
-/
import Canon.Lemmas.HomotopyGroup.Sphere

/-!
# Loops that collapse the boundary of the cube

A generalized loop `q : I^k → Z`, `k ≥ 1`, into a Hausdorff space that is onto and identifies two
points only when both lie on the boundary of the cube exhibits `Z` as a `k`-sphere, and `q` is then
not homotopic to the constant loop relative to the boundary.  This is the form in which the
non-triviality of `π_k (S^k)` is used for models of the sphere other than the round one (quotients
of cubes, iterated smash products of circles, one-point compactifications).

## Main results

* `SphereCollapse.nullhomotopic_of_homotopic_const`: if the image of the collapse loop under a map
  `g` of the round sphere is homotopic to the constant loop, then `g` is null-homotopic.
* `GenLoop.not_homotopic_const_of_collapse`: a generalized loop onto a Hausdorff space that is
  injective away from the boundary of the cube is not homotopic to the constant loop.
* `HomotopyGroup.mk_ne_const_of_collapse`: its class in the homotopy group is not the class of the
  constant loop.
-/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy

namespace SphereCollapse

/-- If the image under `g` of the collapse loop of the round `k`-sphere, `k ≥ 1`, is homotopic
to the constant loop relative to the boundary of the cube, then `g` is null-homotopic: the
homotopy descends along the collapse map. -/
theorem nullhomotopic_of_homotopic_const {k : ℕ} (hk : 0 < k) {X : Type*} [TopologicalSpace X]
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X))
    (h : GenLoop.Homotopic (GenLoop.map g (collapse k)) GenLoop.const) : g.Nullhomotopic := by
  obtain ⟨H⟩ := h
  let Q : C(I × (Fin k → I), I × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun p => (p.1, collapse k p.2),
      continuous_fst.prodMk ((collapse k).1.continuous.comp continuous_snd)⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨t, y⟩
    obtain ⟨u, hu⟩ := collapse_surjective hk y
    exact ⟨(t, u), Prod.ext rfl hu⟩
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ hp
    have ht : t = t' := congrArg Prod.fst hp
    have hu : collapse k u = collapse k u' := congrArg Prod.snd hp
    subst ht
    rcases eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (H.eq_fst t hb).trans ((congrArg g hu).trans (H.eq_fst t hb').symm)
    · rfl
  have hK : ∀ t u, hQ.lift H.toContinuousMap hfac (t, collapse k u) = H (t, u) := fun t u =>
    congrArg (fun f : C(I × (Fin k → I), X) => f (t, u)) (hQ.lift_comp H.toContinuousMap hfac)
  refine ⟨g (northPole k), ⟨⟨hQ.lift H.toContinuousMap hfac, fun y => ?_, fun y => ?_⟩⟩⟩
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 0 u).trans (H.apply_zero u)
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 1 u).trans (H.apply_one u)

end SphereCollapse

open SphereCollapse in
/-- A generalized loop `q : I^k → Z`, `k ≥ 1`, into a Hausdorff space that is onto and identifies
two points only when both lie on the boundary of the cube is not homotopic to the constant loop
relative to the boundary: `q` factors as a homeomorphism of the round sphere onto `Z` after the
collapse loop, and a null-homotopy of `q` would make the identity of the sphere null-homotopic. -/
theorem GenLoop.not_homotopic_const_of_collapse {k : ℕ} (hk : 0 < k) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {z : Z} (q : Ω^ (Fin k) Z z) (hsurj : Function.Surjective q)
    (hinj : ∀ u u', q u = q u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    ¬ GenLoop.Homotopic q GenLoop.const := by
  intro h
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
  let e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ Z :=
    φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)
  have hz : φ (northPole k) = z := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h0 := hφ (fun _ => 0)
    have h1 : collapse k (fun _ => 0) = northPole k := (collapse k).2 _ Cube.zero_mem_boundary
    have h2 : q (fun _ => 0) = z := q.2 _ Cube.zero_mem_boundary
    rw [h1, h2] at h0
    exact h0
  have hnull : φ.Nullhomotopic := by
    apply nullhomotopic_of_homotopic_const hk φ
    obtain ⟨H⟩ := h
    refine ⟨⟨⟨H.toContinuousMap, fun u => ?_, fun u => ?_⟩, fun t u hu => ?_⟩⟩
    · exact (H.apply_zero u).trans (hφ u).symm
    · exact (H.apply_one u).trans hz.symm
    · exact (H.eq_fst t hu).trans (hφ u).symm
  obtain ⟨c, ⟨K⟩⟩ := hnull
  apply Brouwer.not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin (k + 1)))
  refine ⟨e.symm c, ⟨⟨(e.symm : C(Z, _)).comp K.toContinuousMap, fun y => ?_, fun y => ?_⟩⟩⟩
  · show e.symm (K (0, y)) = y
    rw [K.apply_zero]
    exact e.symm_apply_apply y
  · show e.symm (K (1, y)) = e.symm c
    rw [K.apply_one]
    rfl

/-- The class in `π_k (Z)` of a generalized loop that collapses exactly the boundary of the cube
onto a Hausdorff space `Z`, `k ≥ 1`, is not the class of the constant loop. -/
theorem HomotopyGroup.mk_ne_const_of_collapse {k : ℕ} (hk : 0 < k) {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {z : Z} (q : Ω^ (Fin k) Z z) (hsurj : Function.Surjective q)
    (hinj : ∀ u u', q u = q u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u') :
    (Quotient.mk (GenLoop.Homotopic.setoid (Fin k) z) q : HomotopyGroup (Fin k) Z z) ≠
      Quotient.mk (GenLoop.Homotopic.setoid (Fin k) z) GenLoop.const := fun h =>
  GenLoop.not_homotopic_const_of_collapse hk q hsurj hinj (Quotient.exact h)
