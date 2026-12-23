/-
Framed zero-spheres are carried to one another by an isotopy that fixes finitely many points.
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.FramedSphere

/-!
# Framed zero-spheres up to isotopy

In a connected oriented manifold of dimension at least two without boundary, finitely many framed
zero-spheres are carried, after shrinking their discs, to as many others, sphere to sphere and
pole to pole, by the end of an isotopy with compact support away from a given finite set.  A
one-handle therefore does not depend on the place of its attaching sphere.

## Main results

* `Manifold.FramedSphere.exists_isPush_zeroSpheres`: the push.
* `Manifold.FramedSphere.exists_isotopy_zeroSpheres`: the isotopy, which fixes a neighbourhood of
  the finite set.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FramedSphere

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
  {o : Orientation (𝓡 m) M}

private theorem finite_sphere_zero :
    Finite ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := by
  refine Finite.of_injective
    (fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) => decide (0 < u.1 0))
    fun u v h => ?_
  have hn : ∀ u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1),
      u.1 0 = 1 ∨ u.1 0 = -1 := fun u => by
    have := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [sq_eq_one_iff] using this
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim (α := Fin 1) i 0]
  rcases hn u with hu | hu <;> rcases hn v with hv | hv <;> simp_all <;> norm_num at h

/-- The disc of the framed zero-sphere at the pole `u` extends to a smooth map of the space whose
orientation at the centre depends on the pole alone. -/
theorem exists_disc (u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) :
    ∃ oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))),
    ∀ S : Embedding o 0 m, ∃ f : EuclideanSpace ℝ (Fin m) → M, ContMDiff (𝓡 m) (𝓡 m) ∞ f ∧
      (Orientation.ofModel (𝓡 m) oE).PreservesAt o f 0 ∧
      ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, f v = S.toFun (u, v) := by
  let j : EuclideanSpace ℝ (Fin m) →
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) × EuclideanSpace ℝ (Fin m) :=
    fun v => (u, v)
  have hj : ContMDiff (𝓡 m) ((𝓡 0).prod (𝓡 m)) ∞ j := contMDiff_const.prodMk contMDiff_id
  have hbij : Bijective (mfderiv (𝓡 m) ((𝓡 0).prod (𝓡 m)) j 0) := by
    rw [mfderiv_prod_right]
    refine ⟨fun a b h => congrArg Prod.snd h, fun p => ⟨p.2, ?_⟩⟩
    exact Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) rfl
  let w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) := (finBasis ℝ _).orientation
  have hor : ∃ oE, (Orientation.ofModel (𝓡 m) oE).PreservesAt
      ((sphereOrientation 0).prod (Orientation.euclidean m)) j 0 := by
    rcases Orientation.preservesAt_or_neg (Orientation.ofModel (𝓡 m) w)
      ((sphereOrientation 0).prod (Orientation.euclidean m)) hbij with h | h
    · exact ⟨w, h⟩
    · refine ⟨-w, ?_⟩
      rw [← Orientation.neg_ofModel]
      exact Orientation.preservesAt_neg_left_iff.2 h
  obtain ⟨oE, hoE⟩ := hor
  refine ⟨-oE, fun S => ?_⟩
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  refine ⟨F ∘ j, hF.comp hj, ?_, fun v => hFS (u, v)⟩
  rw [← Orientation.neg_ofModel]
  exact Orientation.preservesAt_neg_left_iff.2
    ((hFo (u, ⟨0, mem_closedBall_self zero_le_one⟩)).comp hoE
      (hF.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)))

/-- **Zero-spheres are carried to zero-spheres.**  In a connected open set less a finite set, two
families of framed zero-spheres with distinct centres correspond, after shrinking the discs,
under a push supported there. -/
theorem exists_isPush_zeroSpheres (hm : 1 < m) {W : Set M} (hWo : IsOpen W)
    (hW : IsPreconnected W) {P : Set M} (hP : P.Finite) {ι : Type*} [Finite ι]
    (S T : ι → Embedding o 0 m)
    (hS : Injective fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
      (S a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩))
    (hT : Injective fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
      (T a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩))
    (hSW : ∀ i u, (S i).toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W \ P)
    (hTW : ∀ i u, (T i).toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W \ P) :
    ∃ Φ : M ≃ₘ⟮𝓡 m, 𝓡 m⟯ M, IsPush o (W \ P) Φ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i u (v : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1), ‖(v : EuclideanSpace ℝ (Fin m))‖ ≤ ε
        →
        Φ ((S i).toFun (u, v)) = (T i).toFun (u, v) := by
  have := finite_sphere_zero
  choose oE hoE using fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
    exists_disc (o := o) u
  choose f hf hfo hfS using fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
    hoE a.2 (S a.1)
  choose g hg hgo hgT using fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
    hoE a.2 (T a.1)
  have e : ∀ a, f a 0 = (S a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩) := fun a =>
    hfS a ⟨0, mem_closedBall_self zero_le_one⟩
  have e' : ∀ a, g a 0 = (T a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩) := fun a =>
    hgT a ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_isPush_forall_comp_eventuallyEq
    (by rwa [finrank_euclideanSpace_fin]) hWo hW hP hf hg hfo hgo (by simpa only [e] using hS)
    (by simpa only [e'] using hT) (fun a => (e a).symm ▸ hSW a.1 a.2)
    (fun a => (e' a).symm ▸ hTW a.1 a.2)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 hΦe)
  exact ⟨Φ, hΦ, ε, hε, fun i u v hv => by
    rw [← hfS (i, u) v, ← hgT (i, u) v]
    exact hball (mem_closedBall_zero_iff.2 hv) (i, u)⟩

/-- **Zero-spheres are isotopic.**  In a connected manifold two families of framed zero-spheres
with distinct centres off a finite set correspond, after shrinking the discs, under the end of a
compactly supported isotopy which keeps the orientation and fixes a neighbourhood of the set. -/
theorem exists_isotopy_zeroSpheres (hm : 1 < m) [PreconnectedSpace M] {P : Set M} (hP : P.Finite)
    {ι : Type*} [Finite ι] (S T : ι → Embedding o 0 m)
    (hS : Injective fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
      (S a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩))
    (hT : Injective fun a : ι × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) =>
      (T a.1).toFun (a.2, ⟨0, mem_closedBall_self zero_le_one⟩))
    (hSP : ∀ i u, (S i).toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ P)
    (hTP : ∀ i u, (T i).toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ P) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 m, 𝓡 m⟯ M, IsCompactlySupportedIsotopy (𝓡 m) ψ ∧
      (∀ t, o.Preserves o (ψ t)) ∧ (∃ U, IsOpen U ∧ P ⊆ U ∧ ∀ t, EqOn (ψ t) id U) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ i u (v : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1),
        ‖(v : EuclideanSpace ℝ (Fin m))‖ ≤ ε
        → ψ 1 ((S i).toFun (u, v)) = (T i).toFun (u, v) := by
  obtain ⟨Φ, ⟨ψ, hs, -, ho, h0, h1, C, hC, hCP, hid⟩, ε, hε, he⟩ := exists_isPush_zeroSpheres hm
    isOpen_univ isPreconnected_univ hP S T hS hT (fun i u => ⟨mem_univ _, hSP i u⟩)
    (fun i u => ⟨mem_univ _, hTP i u⟩)
  exact ⟨ψ, ⟨hs, Diffeomorph.ext h0, C, hC, hid⟩, ho,
    ⟨Cᶜ, hC.isClosed.isOpen_compl, fun p hp h => (hCP h).2 hp, fun t p hp => hid t p hp⟩,
    ε, hε, fun i u v hv => (h1 _).trans (he i u v hv)⟩

end Manifold.FramedSphere

end
