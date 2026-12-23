import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans

/-!
# `Y_n`-classes of homology spheres

The classes of oriented homology spheres up to `Y_n`-equivalence, with the product of two classes
given by a connected sum of representatives. When connected sum respects the equivalence and is
commutative and associative up to it the classes form a commutative monoid, and a commutative
group when moreover every homology sphere has a sum with some other one that is equivalent to the
unit.

## Main definitions

* `Canon.SphereYClass`: the classes.
* `Canon.SphereYClass.ofClass`: the class of a homology sphere up to homeomorphism.

## Main results

* `Canon.SphereYClass.exists_commMonoid`: the monoid.
* `Canon.SphereYClass.exists_commGroup`: the group.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The classes of oriented homology spheres up to `Y_n`-equivalence. -/
def SphereYClass (n : ℕ) : Type 1 :=
  Quot fun M N : OrientedHomologySphere =>
    IsYEquivalent n M.toClosedOrientedManifold N.toClosedOrientedManifold

namespace SphereYClass

variable {n : ℕ} {M N : OrientedHomologySphere}

/-- The class of an oriented homology sphere. -/
def mk (n : ℕ) (M : OrientedHomologySphere) : SphereYClass n :=
  Quot.mk _ M

theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) := Quot.mk_surjective

theorem mk_eq_mk_iff :
    mk n M = mk n N ↔
      IsYEquivalent n M.toClosedOrientedManifold N.toClosedOrientedManifold := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact h
  | refl M => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem mk_eq_mk_of_areOrientedHomeomorphic
    (h : AreOrientedHomeomorphic M.orientation N.orientation) : mk n M = mk n N :=
  Quot.sound (Relation.EqvGen.rel _ _ (Or.inr h))

/-- The `Y_n`-class of a homology sphere given up to oriented homeomorphism. -/
def ofClass (n : ℕ) : HomologySphereClass → SphereYClass n :=
  Quot.lift (mk n) fun _ _ h => mk_eq_mk_of_areOrientedHomeomorphic h

@[simp]
theorem ofClass_toClass (M : OrientedHomologySphere) : ofClass n M.toClass = mk n M := rfl

theorem ofClass_surjective (n : ℕ) : Function.Surjective (ofClass n) := fun a => by
  obtain ⟨M, rfl⟩ := mk_surjective n a
  exact ⟨M.toClass, rfl⟩

/-- Connected sums give a commutative monoid of classes with the class of `S` as one, when they
respect the equivalence, are commutative and associative up to it and have `S` as a unit. -/
theorem exists_commMonoid (S : OrientedHomologySphere)
    (hcongr : ∀ M M' N N' P P' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum M'.orientation N'.orientation P'.orientation →
      mk n M = mk n M' → mk n N = mk n N' → mk n P = mk n P')
    (hcomm : ∀ M N P P' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum N.orientation M.orientation P'.orientation → mk n P = mk n P')
    (hassoc : ∀ M N L P Q R R' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum P.orientation L.orientation R.orientation →
      IsOrientedConnectedSum N.orientation L.orientation Q.orientation →
      IsOrientedConnectedSum M.orientation Q.orientation R'.orientation → mk n R = mk n R')
    (hone : ∀ M P : OrientedHomologySphere,
      IsOrientedConnectedSum S.orientation M.orientation P.orientation → mk n P = mk n M) :
    ∃ _ : CommMonoid (SphereYClass n), (1 : SphereYClass n) = mk n S ∧
      ∀ M N P : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation P.orientation →
          mk n M * mk n N = mk n P := by
  choose s hs using exists_orientedHomologySphere_connectedSum
  let m : SphereYClass n → SphereYClass n → SphereYClass n :=
    Quot.map₂ s
      (fun M _ _ h => mk_eq_mk_iff.1
        (hcongr _ _ _ _ _ _ (hs M _) (hs M _) rfl (mk_eq_mk_iff.2 h)))
      (fun _ _ N h => mk_eq_mk_iff.1
        (hcongr _ _ _ _ _ _ (hs _ N) (hs _ N) (mk_eq_mk_iff.2 h) rfl))
  have hm : ∀ M N, m (mk n M) (mk n N) = mk n (s M N) := fun _ _ => rfl
  have hone' : ∀ a, m (mk n S) a = a := fun a => by
    obtain ⟨M, rfl⟩ := mk_surjective n a
    exact (hm S M).trans (hone _ _ (hs S M))
  have hcomm' : ∀ a b, m a b = m b a := fun a b => by
    obtain ⟨M, rfl⟩ := mk_surjective n a
    obtain ⟨N, rfl⟩ := mk_surjective n b
    exact (hm M N).trans ((hcomm _ _ _ _ (hs M N) (hs N M)).trans (hm N M).symm)
  let inst : CommMonoid (SphereYClass n) :=
    { mul := m
      one := mk n S
      mul_assoc := fun a b c => by
        obtain ⟨M, rfl⟩ := mk_surjective n a
        obtain ⟨N, rfl⟩ := mk_surjective n b
        obtain ⟨L, rfl⟩ := mk_surjective n c
        exact hassoc _ _ _ _ _ _ _ (hs M N) (hs (s M N) L) (hs N L) (hs M (s N L))
      one_mul := hone'
      mul_one := fun a => (hcomm' a _).trans (hone' a)
      mul_comm := hcomm' }
  exact ⟨inst, rfl, fun M N P h => hcongr _ _ _ _ _ _ (hs M N) h rfl rfl⟩

/-- A commutative monoid of classes in which every class is a unit is a commutative group. -/
theorem exists_commGroup [inst : CommMonoid (SphereYClass n)] (h : ∀ a : SphereYClass n, IsUnit a) :
    ∃ G : CommGroup (SphereYClass n), G.toCommMonoid = inst := by
  classical
  exact ⟨commGroupOfIsUnit h, rfl⟩

end SphereYClass

end Canon
