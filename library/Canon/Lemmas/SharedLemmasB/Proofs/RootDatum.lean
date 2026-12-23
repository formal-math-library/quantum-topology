import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Root data of a Cartan matrix

The library has a second notion of root data of a Cartan matrix inside its proofs,
`Canon.GeneralizedRootDatum`. It has no lattice of coweights: the simple coroots are functionals on
the weights. A root datum gives one of the second kind, by the pairing. Every one of the second kind
arises in this way, and the root datum is determined up to a unique isomorphism of the coweights.

## Main definitions

* `SharedLemmasB.toGeneralized`: the root datum of the second kind.

## Main results

* `SharedLemmasB.existsUnique_toGeneralized_eq`: on the dual lattice there is exactly one root datum
  over each of the second kind.
* `SharedLemmasB.toGeneralized_eq_iff`: two root data give the same one exactly when an isomorphism of
  the coweights matches them; it is unique.
-/

namespace SharedLemmasB

variable {I X Y Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Y'] {C : Matrix I I ℤ}

/-- The two notions of a Cartan matrix agree. -/
theorem isGeneralizedCartan_iff : C.IsGeneralizedCartan ↔ KacMoody.IsCartanMatrix C :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The root datum of the second kind of a root datum: the coweights are forgotten, and the simple
coroots become functionals on the weights. -/
@[simps]
def toGeneralized (hC : KacMoody.IsCartanMatrix C) (D : C.RootDatum X Y) :
    Canon.GeneralizedRootDatum hC.toOther X where
  root := D.simpleRoot
  coroot i := D.pairing (D.simpleCoroot i)
  coroot_root := D.pairing_simpleCoroot_simpleRoot
  free := D.free_X
  finite := D.finite_X

/-- On the dual lattice, with evaluation as the pairing, there is exactly one root datum over each
root datum of the second kind. -/
theorem existsUnique_toGeneralized_eq (hC : KacMoody.IsCartanMatrix C)
    (R : Canon.GeneralizedRootDatum hC.toOther X) :
    ∃! D : C.RootDatum X (Module.Dual ℤ X), D.pairing = .id ∧ toGeneralized hC D = R := by
  have := R.free
  have := R.finite
  have h : ∀ i j, C i i = C i j ∨ C i i = C j i → i = j := fun i j h => by
    by_contra hij
    have h1 := hC.diag i
    have h2 := hC.nonpos i j hij
    have h3 := hC.nonpos j i (Ne.symm hij)
    omega
  refine ⟨{
    isGeneralizedCartan := isGeneralizedCartan_iff.2 hC
    free_X := R.free
    finite_X := R.finite
    free_Y := inferInstance
    finite_Y := inferInstance
    pairing := .id
    isPerfPair := inferInstance
    simpleRoot := R.root
    simpleCoroot := R.coroot
    injective_simpleRoot := fun i j hij => h i j (.inl ((R.coroot_root i i).symm.trans
      ((congrArg (R.coroot i) hij).trans (R.coroot_root i j))))
    injective_simpleCoroot := fun i j hij => h i j (.inr ((R.coroot_root i i).symm.trans
      ((DFunLike.congr_fun hij (R.root i)).trans (R.coroot_root j i))))
    pairing_simpleCoroot_simpleRoot := R.coroot_root }, ⟨rfl, rfl⟩, ?_⟩
  rintro D ⟨hp, rfl⟩
  cases D
  subst hp
  rfl

/-- Two root data on one lattice of weights give the same root datum of the second kind exactly when
an isomorphism of their lattices of coweights matches the pairings and the simple coroots and they
have the same simple roots. -/
theorem toGeneralized_eq_iff (hC : KacMoody.IsCartanMatrix C) (D : C.RootDatum X Y)
    (D' : C.RootDatum X Y') :
    toGeneralized hC D = toGeneralized hC D' ↔ D.simpleRoot = D'.simpleRoot ∧
      ∃! e : Y ≃ₗ[ℤ] Y', (∀ y, D'.pairing (e y) = D.pairing y) ∧
        ∀ i, e (D.simpleCoroot i) = D'.simpleCoroot i := by
  have := D.isPerfPair
  have := D'.isPerfPair
  have inj := (LinearMap.IsPerfPair.bijective_left D'.pairing).1
  let e : Y ≃ₗ[ℤ] Y' := D.pairing.toPerfPair.trans D'.pairing.toPerfPair.symm
  have he : ∀ y, D'.pairing (e y) = D.pairing y := fun y =>
    D'.pairing.apply_symm_toPerfPair_self (D.pairing y)
  refine ⟨fun h => ⟨congrArg (·.root) h, e, ⟨he, fun i => inj ((he _).trans
    (congrFun (congrArg (·.coroot) h) i))⟩, fun e' he' => LinearEquiv.ext fun y =>
      inj ((he'.1 y).trans (he y).symm)⟩, ?_⟩
  rintro ⟨h, e, ⟨h1, h2⟩, -⟩
  have ext {R R' : Canon.GeneralizedRootDatum hC.toOther X} (h : R.root = R'.root)
      (h' : R.coroot = R'.coroot) : R = R' := by
    cases R
    cases R'
    subst h h'
    rfl
  exact ext h (funext fun i => ((h1 _).symm.trans (congrArg _ (h2 i))))

end SharedLemmasB
