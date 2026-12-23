/-
Tests for integral homology 3-spheres among the closed oriented 3-manifolds.
-/
import Canon.Manifold3.IntegralHomologySphere
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.Manifold.Orientation.Sphere

/-!
# Tests for integral homology 3-spheres

* Examples: the 3-sphere with any orientation; the surgery with coefficient `1` on the trefoil,
  a closed oriented 3-manifold with the homology of the 3-sphere that is not simply connected;
  every surgery with coefficient `1/n` along a zero-framed tube of a knot of the 3-sphere.
* The form degree by degree: `H_0 ≅ ℤ`, `H_1 = H_2 = 0`, `H_3 ≅ ℤ`, and the higher groups
  vanish.
* Properties: an integral homology 3-sphere is path-connected and its fundamental group is
  perfect; the notion depends only on the underlying space, up to homotopy equivalence, so it
  does not depend on the orientation.
* Link with `Manifold3.IsIntegralHomologySphere`, the predicate that asks for a closed connected
  3-manifold with trivial first homology: it follows from the notion of this file, and for the
  manifolds obtained by surgery on a knot of the 3-sphere the two agree.
* Non-examples: real projective 3-space with any orientation, whose first homology group has
  two elements; the disjoint union of two 3-spheres; the empty 3-manifold.
-/

namespace BordismB.ClosedOrientedManifold.HomologySphereSanity

open scoped Manifold ContDiff

open AlgebraicTopology

/-! ### Examples -/

/-- Example. The 3-sphere, with any orientation, is an integral homology 3-sphere. -/
theorem isIntegralHomologySphere_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsIntegralHomologySphere
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } :=
  hasHomologyOfSphere_sphere ℤ 3

/-- Example: an integral homology 3-sphere that is not a sphere.  The surgery with coefficient
`1` on the trefoil `T(2, 3)` of the 3-sphere, measured in the zero-framed tube of the knot, is a
closed oriented 3-manifold with the integral homology of the 3-sphere in every degree.  It is
not simply connected, so it is not homotopy equivalent to the 3-sphere. -/
theorem exists_isIntegralHomologySphere_not_simplyConnectedSpace (h : Int.gcd 2 3 = 1) :
    ∃ N : ClosedOrientedManifold 3,
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
          (Knot.TorusKnotTube.tube 2 3 h (-6)) (fun _ => 1) (fun _ => 1) N.orientation ∧
        N.IsIntegralHomologySphere ∧ ¬ SimplyConnectedSpace N.carrier ∧
          IsEmpty (ContinuousMap.HomotopyEquiv N.carrier
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨N, _, _, _, _, oN, hs, hc, -, hH, hns, hne⟩ :=
    exists_hasHomologyOfSphere_three_not_simplyConnectedSpace h
  exact ⟨@ClosedOrientedManifold.mk 3 N _ _ hc _ _ oN, hs, hH, hns, hne⟩

/-! ### Degree by degree -/

/-- The form degree by degree: a closed oriented 3-manifold `M` is an integral homology 3-sphere
exactly when `H_0(M; ℤ) ≅ ℤ`, `H_1(M; ℤ) = H_2(M; ℤ) = 0`, `H_3(M; ℤ) ≅ ℤ` and all higher
groups vanish. -/
theorem isIntegralHomologySphere_iff (M : ClosedOrientedManifold 3) :
    M.IsIntegralHomologySphere ↔
      Nonempty (singularHomology ℤ 0 M.carrier ≃ₗ[ℤ] ℤ) ∧
        Subsingleton (singularHomology ℤ 1 M.carrier) ∧
        Subsingleton (singularHomology ℤ 2 M.carrier) ∧
        Nonempty (singularHomology ℤ 3 M.carrier ≃ₗ[ℤ] ℤ) ∧
          ∀ n : ℕ, 4 ≤ n → Subsingleton (singularHomology ℤ n M.carrier) :=
  hasHomologyOfSphere_int_three_iff M.carrier

/-! ### Properties -/

/-- An integral homology 3-sphere is path-connected. -/
theorem IsIntegralHomologySphere.pathConnectedSpace {M : ClosedOrientedManifold 3}
    (h : M.IsIntegralHomologySphere) : PathConnectedSpace M.carrier :=
  HasHomologyOfSphere.pathConnectedSpace ℤ (by norm_num) h

/-- The fundamental group of an integral homology 3-sphere is perfect: its abelianisation is
trivial. -/
theorem IsIntegralHomologySphere.subsingleton_abelianization {M : ClosedOrientedManifold 3}
    (h : M.IsIntegralHomologySphere) (x : M.carrier) :
    Subsingleton (Abelianization (FundamentalGroup M.carrier x)) :=
  HasHomologyOfSphere.subsingleton_abelianization (by norm_num) h x

/-- The notion depends only on the homotopy type of the underlying space: a closed oriented
3-manifold that is homotopy equivalent to an integral homology 3-sphere is one.  In particular
it does not depend on the orientation. -/
theorem IsIntegralHomologySphere.of_homotopyEquiv {M N : ClosedOrientedManifold 3}
    (e : ContinuousMap.HomotopyEquiv M.carrier N.carrier) (h : M.IsIntegralHomologySphere) :
    N.IsIntegralHomologySphere :=
  HasHomologyOfSphere.of_homotopyEquiv ℤ e h

/-! ### Link with the predicate on manifolds without orientation -/

/-- Link with `Manifold3.IsIntegralHomologySphere`: an integral homology 3-sphere is a closed
connected 3-manifold with trivial first homology group. -/
theorem IsIntegralHomologySphere.manifold3 {M : ClosedOrientedManifold 3}
    (h : M.IsIntegralHomologySphere) : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier :=
  HasHomologyOfSphere.isIntegralHomologySphere (𝓡 3) (by simp) h

/-- Link with `Manifold3.IsIntegralHomologySphere`, both ways for surgeries: a closed oriented
3-manifold obtained by oriented Dehn surgery on a knot of the 3-sphere has the integral
homology of the 3-sphere in every degree exactly when it is connected with trivial first
homology group. -/
theorem isIntegralHomologySphere_iff_of_isOrientedDehnSurgery {N : ClosedOrientedManifold 3}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q N.orientation) :
    N.IsIntegralHomologySphere ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  ⟨IsIntegralHomologySphere.manifold3,
    hasHomologyOfSphere_of_isIntegralHomologySphere_of_isOrientedDehnSurgery hs⟩

/-- Examples: every closed oriented 3-manifold obtained from the 3-sphere by oriented Dehn
surgery with coefficient `1/n` along a zero-framed tube of a knot is an integral homology
3-sphere. -/
theorem isIntegralHomologySphere_of_isOrientedDehnSurgery {N : ClosedOrientedManifold 3}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (n : ℤ)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => n) N.orientation) : N.IsIntegralHomologySphere :=
  (isIntegralHomologySphere_iff_of_isOrientedDehnSurgery hs).2
    (hs.isIntegralHomologySphere_of_isIntegralHomologySphere
      Manifold3.isIntegralHomologySphere_sphere hT (Or.inl rfl))

/-! ### Non-examples -/

/-- Non-example. Real projective 3-space, the orbit space of the unit quaternions under
`{1, -1}`, is a closed orientable 3-manifold, and with no orientation is it an integral homology
3-sphere: its first homology group has two elements. -/
theorem not_isIntegralHomologySphere_projectiveSpace :
    Nonempty (Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) ∧
      ∀ o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup),
        ¬ IsIntegralHomologySphere
          { carrier := Manifold3.SphereQuotient Quaternion.signSubgroup, orientation := o } :=
  ⟨⟨Manifold3.projectiveOrientation⟩, fun _ h =>
    Manifold3.not_isIntegralHomologySphere_projectiveSpace (IsIntegralHomologySphere.manifold3 h)⟩

/-- Non-example. The disjoint union of two closed oriented 3-manifolds that are not empty is not
an integral homology 3-sphere; for instance two 3-spheres. -/
theorem not_isIntegralHomologySphere_sum (M N : ClosedOrientedManifold 3) [Nonempty M.carrier]
    [Nonempty N.carrier] : ¬ (M.sum N).IsIntegralHomologySphere := fun h => by
  have hc : PathConnectedSpace (M.carrier ⊕ N.carrier) :=
    IsIntegralHomologySphere.pathConnectedSpace h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  have hpre : IsPreconnected (Set.univ : Set (M.carrier ⊕ N.carrier)) := isPreconnected_univ
  have hx : (Sum.inl x : M.carrier ⊕ N.carrier) ∈ Set.range Sum.inl := ⟨x, rfl⟩
  have hsub := hpre.subset_isClopen (isClopen_range_inl (X := M.carrier) (Y := N.carrier))
    ⟨Sum.inl x, Set.mem_univ _, hx⟩
  obtain ⟨z, hz⟩ := hsub (Set.mem_univ (Sum.inr y))
  exact Sum.inl_ne_inr hz

/-- Non-example. The empty 3-manifold is not an integral homology 3-sphere. -/
theorem not_isIntegralHomologySphere_empty : ¬ (empty 3).IsIntegralHomologySphere :=
  not_hasHomologyOfSphere_empty ℤ 3

end BordismB.ClosedOrientedManifold.HomologySphereSanity
