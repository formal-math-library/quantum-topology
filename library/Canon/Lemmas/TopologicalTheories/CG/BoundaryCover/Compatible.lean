/-
The lift of the boundary and the lift of the complement of the knot agree up to homotopy.
-/
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.Degree
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CyclicDeck
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces

/-!
# The boundary of the trace and the complement of the knot

In the complement of the sphere in the trace, the surgery composed with the identification of
the complement of the knot with that of the new core is homotopic to the complement of the knot.
In a covering with a transitive deck transformation, two lifts of homotopic maps of a connected
space are therefore homotopic after a deck transformation.

## Main results

* `FarTopology.CG.exists_zpow_comp_homotopic`: lifts of homotopic maps.
* `FarTopology.CG.inlMap_notMem_traceSphere`: the knot complement misses the sphere.
* `FarTopology.CG.homotopic_comp_of_eq_exterior`: maps agreeing on the exterior.
* `FarTopology.CG.exists_boundaryLift_homotopic`: the adjusted lift of the boundary.
-/

open Set Metric Function Topology TopManifold TopManifold.SolidTorusGluing
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

section Lift

variable {Z E B : Type*} [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace B]

/-- **Lifts of homotopic maps.**  If the powers of a deck transformation are transitive on the
fibres, a power carries a lift of a map of a connected space to a map homotopic to any lift of a
homotopic map. -/
theorem exists_zpow_comp_homotopic [PreconnectedSpace Z] [Nonempty Z] {q : E → B}
    (hq : IsCoveringMap q) {S : E ≃ₜ E} (hS : ∀ a, q (S a) = q a)
    (htrans : ∀ a b, q a = q b → ∃ k : ℤ, (S ^ k) a = b) {u v : C(Z, E)} {g h : C(Z, B)}
    (hu : ∀ z, q (u z) = g z) (hv : ∀ z, q (v z) = h z) (hgh : g.Homotopic h) :
    ∃ k : ℤ, (((S ^ k : E ≃ₜ E) : C(E, E)).comp u).Homotopic v := by
  obtain ⟨F⟩ := hgh.symm
  have h0 : ∀ z, F (0, z) = q (v z) := fun z => (F.apply_zero z).trans (hv z).symm
  let L := hq.liftHomotopy F.toContinuousMap v h0
  let v' : C(Z, E) := L.comp ((ContinuousMap.const Z 1).prodMk (ContinuousMap.id Z))
  have hv' : ∀ z, q (v' z) = g z := fun z =>
    (congr_fun (hq.liftHomotopy_lifts F.toContinuousMap v h0) (1, z)).trans (F.apply_one z)
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  obtain ⟨k, hk⟩ := htrans (u z₀) (v' z₀) ((hu z₀).trans (hv' z₀).symm)
  have heq : ((S ^ k : E ≃ₜ E) : C(E, E)).comp u = v' := ContinuousMap.ext fun z =>
    congr_fun (hq.eq_of_comp_eq ((S ^ k).continuous.comp u.continuous) v'.continuous
      (funext fun y => (apply_zpow_of_comp_eq hS k (u y)).trans ((hu y).trans (hv' y).symm))
      z₀ hk) z
  refine ⟨k, heq ▸ ContinuousMap.Homotopic.symm ⟨⟨L, fun z => ?_, fun z => rfl⟩⟩⟩
  exact hq.liftHomotopy_zero F.toContinuousMap v h0 z

end Lift

variable {K : Link (𝓡 3) Sphere₃ 1} {T : Tube K}

section Sphere

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {e : C(Sphere₃, Q)} {D : Set Q}
  {k : Fin 1 × Circle → Sphere₃}

omit [CompactSpace Q] in
/-- **The complement of the knot misses the surface.** -/
theorem inlMap_notMem_traceSphere (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = K i t) {x : Sphere₃} (hx : x ∉ K.carrier) :
    inlMap (e ∘ T.circleTubeMap) handleTorus (e x) ∉ traceSphere T e D := by
  have hkK : range k = K.carrier := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨i, u⟩, rfl⟩
      rw [← Circle.exp_arg u, hk]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
    · intro y hy
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(i, Circle.exp t), hk i t⟩
  rw [hkK] at hD
  rw [inlMap_mem_traceSphere_iff he heb hD, mem_disc_iff he heb hD]
  exact hx

end Sphere

/-- **Maps agreeing on the exterior.**  A map of the surgery which agrees on the exterior with a
map of the complement of the knot is homotopic to it after the identification of the complement
of the knot with that of the new core. -/
theorem homotopic_comp_of_eq_exterior (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace))
    (hΘ : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x)
    {Y : Type*} [TopologicalSpace Y] (i : C(T.ZeroSurgerySpace, Y)) (l : C(↥(K.carrier)ᶜ, Y))
    (hil : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), i (T.toSurgery x) = l ⟨x, h⟩) :
    (i.comp Θ).Homotopic l := by
  obtain ⟨R, hR, hΘR⟩ := exists_homotopic_toSurgery_comp T Θ hΘ
  refine ((ContinuousMap.Homotopic.refl i).comp hΘR).trans ?_
  convert (ContinuousMap.Homotopic.refl l).comp hR using 1
  exacts [ContinuousMap.ext fun y => hil (R y) _, l.comp_id.symm]

/-- **The lift of the boundary through the complement of the knot.**  In a covering with a
transitive deck transformation, a lift of the covering surgery is adjusted by a power of it so
that on the complement of the lifted knot it becomes homotopic to a given lift. -/
theorem exists_boundaryLift_homotopic (Θ : C(↥(K.carrier)ᶜ, T.ZeroSurgerySpace))
    (hΘ : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), Θ ⟨x, h⟩ = T.toSurgery x)
    {Y E N Z : Type*} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace N]
    [TopologicalSpace Z] [PreconnectedSpace Z] [Nonempty Z] {i : C(T.ZeroSurgerySpace, Y)}
    {l : C(↥(K.carrier)ᶜ, Y)}
    (hil : ∀ (x : T.exterior) (h : (x : Sphere₃) ∈ K.carrierᶜ), i (T.toSurgery x) = l ⟨x, h⟩)
    {π : C(N, T.ZeroSurgerySpace)} {f : C(Z, N)} {c : C(Z, ↥(K.carrier)ᶜ)}
    (hπ : (π.comp f).Homotopic (Θ.comp c)) {q : E → Y} (hq : IsCoveringMap q) {S : E ≃ₜ E}
    (hS : ∀ a, q (S a) = q a) (htrans : ∀ a b, q a = q b → ∃ k : ℤ, (S ^ k) a = b)
    {ι : C(N, E)} (hι : ∀ a, q (ι a) = i (π a)) {v : C(Z, E)} (hv : ∀ z, q (v z) = l (c z)) :
    ∃ k : ℤ, (∀ a, q ((S ^ k) (ι a)) = i (π a)) ∧
      ((((S ^ k : E ≃ₜ E) : C(E, E)).comp ι).comp f).Homotopic v := by
  obtain ⟨k, hk⟩ := exists_zpow_comp_homotopic hq hS htrans (u := ι.comp f) (g := i.comp (π.comp f))
    (h := l.comp c) (fun z => hι (f z)) hv
    (((ContinuousMap.Homotopic.refl i).comp hπ).trans
      ((homotopic_comp_of_eq_exterior Θ hΘ i l hil).comp (ContinuousMap.Homotopic.refl c)))
  exact ⟨k, fun a => (apply_zpow_of_comp_eq hS k (ι a)).trans (hι a),
    hk⟩

end FarTopology.CG
