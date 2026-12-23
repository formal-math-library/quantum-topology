/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Clasper.HomologySphere
import Canon.Lemmas.Checks.Manifold3.HomologySphere
import Canon.Lemmas.Clasper.HomologySphere
import Canon.Manifold3.FiniteType
import Canon.Manifold3.HomologySphere.Sanity

/-!
# Two sets of classes of homology spheres

`Manifold3.HomologySphereClass` is the set of closed oriented 3-manifolds which are connected and
have no first homology, up to orientation-preserving diffeomorphism.
`Clasper.HomologySphereYClass n` is the set of closed oriented 3-manifolds with the homology of the
3-sphere, up to `Y_n`-equivalence.  The manifolds are the same, and the second set is the quotient
of the first by `Y_n`-equivalence; for `n = 0` the two sets agree.

## Main results

* `SharedLemmasB.isIntegralHomologySphere_iff_hasHomologyOfSphere`: the manifolds are the same.
* `SharedLemmasB.exists_surjective_homologySphereYClass`: the map from the first set onto the second,
  which identifies two classes exactly when their manifolds are `Y_n`-equivalent.
* `SharedLemmasB.exists_equiv_homologySphereYClass_zero`: the bijection for `n = 0`.
-/

open scoped Manifold

namespace SharedLemmasB

/-- A closed oriented 3-manifold is connected without first homology exactly when it has the
homology of the 3-sphere in every degree. -/
theorem isIntegralHomologySphere_iff_hasHomologyOfSphere (M : BordismB.ClosedOrientedManifold 3) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 M.carrier :=
  ⟨Checks.HomologySphere.hasHomologyOfSphere,
    Manifold3.isIntegralHomologySphere_of_hasHomologyOfSphere (by simp)⟩

/-- **`Y_n`-classes are classes of diffeomorphism classes**: sending the class of a homology sphere
up to orientation-preserving diffeomorphism to its class up to `Y_n`-equivalence is a well-defined
surjection, and it identifies two classes exactly when their manifolds are `Y_n`-equivalent. -/
theorem exists_surjective_homologySphereYClass (n : ℕ) :
    ∃ f : Manifold3.HomologySphereClass → Clasper.HomologySphereYClass n,
      Function.Surjective f ∧
      (∀ M h h', f (.mk M h) = .mk n M h') ∧
      ∀ M N hM hN, f (.mk M hM) = f (.mk N hN) ↔ Clasper.YEquivalent n M N := by
  refine ⟨Quot.lift (fun M => .mk n M.1 ((isIntegralHomologySphere_iff_hasHomologyOfSphere _).1
    M.2)) fun M N h => Clasper.HomologySphereYClass.mk_eq_mk_iff.2 (.of_diffeomorphic n h),
    fun c => ?_, fun M h h' => rfl, fun M N hM hN => Clasper.HomologySphereYClass.mk_eq_mk_iff⟩
  obtain ⟨M, h, rfl⟩ := c.exists_eq_mk
  exact ⟨.mk M ((isIntegralHomologySphere_iff_hasHomologyOfSphere M).2 h), rfl⟩

/-- **For `n = 0` the two sets agree**: the classes up to `Y_0`-equivalence are the classes up to
orientation-preserving diffeomorphism. -/
theorem exists_equiv_homologySphereYClass_zero :
    ∃ e : Manifold3.HomologySphereClass ≃ Clasper.HomologySphereYClass 0,
      ∀ M h h', e (.mk M h) = .mk 0 M h' := by
  obtain ⟨f, hf, hfm, hfi⟩ := exists_surjective_homologySphereYClass 0
  refine ⟨.ofBijective f ⟨fun c d h => ?_, hf⟩, hfm⟩
  induction c using Quot.ind with | _ M
  induction d using Quot.ind with | _ N
  exact Quot.sound (Clasper.yEquivalent_zero_iff.1 ((hfi M.1 N.1 M.2 N.2).1 h))

end SharedLemmasB
