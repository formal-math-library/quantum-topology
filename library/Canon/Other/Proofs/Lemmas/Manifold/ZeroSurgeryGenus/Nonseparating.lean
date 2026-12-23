import Canon.Other.Proofs.Lemmas.Knot.GenusZero
import Canon.Other.Proofs.Lemmas.Knot.Genus.Isotopic
import Canon.Other.Proofs.Lemmas.Knot.SmoothIntegerSurgery
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.BallComplement
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition

/-!
# Non-separating surfaces in zero surgery on a knotted knot

Zero surgery on a knot of positive genus is irreducible and not a ball, so none of its two-sided
spheres has connected complement.

## Main results

* `Canon.IsSurfaceOfType.nonempty_homeomorph_sphere_of_genus_zero`
* `Canon.IsZeroSurgery.isIrreducible_of_hasSeifertGenus`
* `Canon.IsZeroSurgery.one_le_genus_of_nonseparating`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A closed surface of genus zero is a sphere. -/
theorem IsSurfaceOfType.nonempty_homeomorph_sphere_of_genus_zero {S : Type*} [TopologicalSpace S]
    (h : IsSurfaceOfType 0 0 S) : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := h.compactSpace
  have := h.connectedSpace
  have := h.orientable.1.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  obtain ⟨e⟩ := h.boundaryComponents
  obtain ⟨a⟩ := h.firstHomology x
  have : IsEmpty (Fin (2 * 0 + (0 - 1))) := inferInstanceAs (IsEmpty (Fin 0))
  have : Subsingleton (AbelianizedFundamentalGroup S x) := a.toEquiv.subsingleton
  refine nonempty_homeomorph_sphere_of_homTwoCard_eq_one h.orientable.1
    (eq_empty_of_forall_notMem fun y hy => (e (ConnectedComponents.mk ⟨y, hy⟩)).elim0) ?_
  rw [homTwoCard_eq x, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun φ ψ => MonoidHom.ext fun p => ?_⟩, ⟨1⟩⟩
  have hp : Abelianization.of p = 1 :=
    Additive.ofMul.injective (Subsingleton.elim (α := AbelianizedFundamentalGroup S x) _ _)
  rw [← Abelianization.lift_apply_of φ p, ← Abelianization.lift_apply_of ψ p, hp, map_one, map_one]

/-- A knot of positive genus is not unknotted in the sphere. -/
theorem Knot.not_isUnknotInSphere_of_hasSeifertGenus {K : Knot} {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (h1 : 1 ≤ h) : ¬ IsUnknotInSphere K.1.sphereImage := fun hu => by
  have h0 : Knot.unknot.1.HasSeifertGenus 0 :=
    (Knot.hasSeifertGenus_zero_iff _).2 Knot.isUnknot_unknot
  have := hh.unique (Knot.hasSeifertGenus_of_areAmbientIsotopic
    (by rw [Knot.sphereImage_unknot]; exact hu) h0)
  omega

/-- Zero surgery on a knot of positive genus is irreducible. -/
theorem IsZeroSurgery.isIrreducible_of_hasSeifertGenus {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) {h : ℕ} (hh : K.1.HasSeifertGenus h) (h1 : 1 ≤ h) :
    IsIrreducible N :=
  hN.isIrreducible_of_not_isUnknotInSphere (Link.IsKnot.isTameKnot_sphereImage K.2)
    (Knot.not_isUnknotInSphere_of_hasSeifertGenus hh h1)

/-- In zero surgery on a knot of positive genus a two-sided surface with connected complement has
positive genus. -/
theorem IsZeroSurgery.one_le_genus_of_nonseparating {K : Knot} {N : Type} [TopologicalSpace N]
    (hN : IsZeroSurgery K.1.sphereImage N) (hM : IsClosedTopologicalManifold 3 N) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (h1 : 1 ≤ h) {g : ℕ} {Q : Set N} (hQ : IsSurfaceOfType g 0 Q)
    (h2 : IsTwoSided Q) (hns : IsConnected Qᶜ) : 1 ≤ g := by
  by_contra! hg
  obtain rfl : g = 0 := by omega
  have hirr := hN.isIrreducible_of_hasSeifertGenus hh h1
  have := hM.t2Space
  have : LocallyPathConnectedSpace N := hirr.1.locallyPathConnectedSpace
  obtain ⟨e⟩ := (hirr.2 Q hQ.nonempty_homeomorph_sphere_of_genus_zero h2)
    |>.nonempty_homeomorph_closedBall hM.interior_eq_univ hns
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace N := e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨a⟩ := IsRationalSurgery.nonempty_abelianization_mulEquiv (K := K) (p := 0) (q := 1)
    isCoprime_one_right (N := N) (by simpa [IsZeroSurgery] using hN)
    (e ⟨0, mem_closedBall_self zero_le_one⟩)
  have : Subsingleton (Multiplicative (ZMod (0 : ℤ).natAbs)) :=
    (a.surjective.comp (QuotientGroup.mk'_surjective _)).subsingleton
  exact not_subsingleton (Multiplicative ℤ) this

end Canon

end
