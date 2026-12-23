import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.Ribbon
import Canon.Published3.QuantumGroup.StandardPivotal

/-!
# The standard pivotal structure in the proofs and officially

Over `ℤ[T, T⁻¹]` the proofs use the integral representations of a root datum at `T ^ d`. For the
root datum of a connected reductive group `G` the functor `FreeLusztigRep.toRepQFd` takes the
objects of the official category `Rep_q(G)` that are free of finite rank to them. The proofs and
the official notions have the same pivotal structure, given by the element `K_2ρ`, and the same
exponents of its twist.

## Main results

* `twoRhoCharacter_eq`: the values of `K_2ρ`.
* `twoRhoPivotal_apply`: the pivotal structures.
* `standardTwistExponent_eq`: the exponents of the twist.
-/

noncomputable section

open CategoryTheory QuantumGroup
open scoped LaurentPolynomial

namespace Published3.Links.StandardPivotal

open Published3.QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {J X : Type} [AddCommGroup X] (eI : J ≃ I)
  (eX : X ≃+ Λ) {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}

/-- The sums of the positive roots agree. -/
theorem twoRho_otherCartan (j : J) : (G.otherCartan eI).twoRho j = G.cartan.twoRho (eI j) := by
  have := Fintype.ofEquiv I eI.symm
  have h := congrFun (G.isFiniteType.toWeight_injective (a₁ := fun i =>
    (G.otherCartan eI).twoRho (eI.symm i)) (a₂ := G.cartan.twoRho) (funext fun i => ?_)) (eI j)
  · simpa using h
  · rw [G.isFiniteType.toWeight_twoRho_apply, CartanDatum.toWeight_apply, ← eI.sum_comp]
    have h := (G.isReductive_otherRootDatum eI (.refl Λ)).finiteType.coroot_twoRho (eI.symm i)
    simpa [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      using h

/-- They agree as elements of the weight lattice as well. -/
theorem rootHom_twoRho :
    eX ((G.otherRootDatum eI eX).rootHom (G.otherCartan eI).twoRho) = G.twoRho := by
  have := Fintype.ofEquiv I eI.symm
  rw [ReductiveDatum.twoRho, ← eI.sum_comp, Canon.RootDatum.rootHom,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  simp [twoRho_otherCartan eI]

/-- For a braiding form of the root datum of `G` with the denominator `d`, the product of `2ρ` with
a weight is `d (2ρ, x)`. -/
theorem form_twoRho (hb : (G.otherRootDatum eI eX).IsBraidingForm d b) (x : X) :
    b ((G.otherRootDatum eI eX).rootHom (G.otherCartan eI).twoRho) x =
      d * G.twoRhoCoweight (eX x) := by
  have := Fintype.ofEquiv I eI.symm
  rw [hb.rootHom_left, G.twoRhoCoweight_apply, ← eI.sum_comp, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp [twoRho_otherCartan eI]

/-- **The values of `K_2ρ`.** -/
theorem twoRhoCharacter_eq (hb : (G.otherRootDatum eI eX).IsBraidingForm d b) (x : X) :
    Canon.RepQFd.twoRhoCharacter (G.otherRootDatum eI eX) b x =
      twoRhoCharacter G (Canon.rootVariable ^ d) (eX x) := by
  rw [Canon.RepQFd.twoRhoCharacter, form_twoRho eI eX hb, zpow_mul, zpow_natCast]
  rfl

/-- **The exponents of the twist**, for the form of an official ribbon structure. -/
theorem standardTwistExponent_eq {k : Type*} [CommRing k] {q : kˣ} (D : RibbonDatum G k q)
    (hb : ∀ x y, b x y = D.form (eX x) (eX y)) (x : X) :
    Canon.RepQFd.standardTwistExponent (G.otherRootDatum eI eX) b x = twistExponent D (eX x) := by
  rw [Canon.RepQFd.standardTwistExponent, hb, hb, rootHom_twoRho, D.form_symm G.twoRho, ← map_add]
  rfl

section Pivotal

variable {q : ℤ[T;T⁻¹]ˣ} {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} [RingHomInvPair σ σ]

/-- A functional on a module, as a functional on the twisted module. -/
def twistDual {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (f : Module.Dual ℤ[T;T⁻¹] M) :
    Module.Dual ℤ[T;T⁻¹] (Twisted σ M) :=
  (σ.toSemilinearMap ∘ₛₗ f) ∘ₛₗ (toTwisted σ M).symm.toLinearMap

/-- **The pivotal structures.** The functor to the integral representations takes the official
pivotal isomorphism of an object to that of the proofs. -/
theorem twoRhoPivotal_apply (hb : (G.otherRootDatum eI eX).IsBraidingForm d b)
    (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d)
    (V : FreeLusztigRep G ℤ[T;T⁻¹] q) (v : V.obj.V) (f : Module.Dual ℤ[T;T⁻¹] V.obj.V) :
    (show Module.Dual ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] (Twisted σ V.obj.V)) from
      ((Canon.RepQFd.twoRhoPivotal (G.isReductive_otherRootDatum eI eX).finiteType hb).pivotalIso
        ((FreeLusztigRep.toRepQFd hq eI eX).obj V)).hom.hom.toLinearMap
          (toTwisted σ V.obj.V v)) (twistDual f) =
      σ ((show Module.Dual ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.V) from
        ((standardPivotal G ℤ[T;T⁻¹] q).pivotalIso V).hom.hom.1 v) f) := by
  let W := V.toWeightRepresentation hq eI eX
  let g := Canon.RepQFd.twoRhoCharacter (G.otherRootDatum eI eX) b
  have h : (W.characterEquiv g).toLinearMap = twistEnd σ (V.obj.pivot 0) :=
    W.ext_weight fun x w hw => by
      obtain ⟨u, hu, rfl⟩ := id hw
      have hc : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (G.pivotUnit q 0 (eX x)) = g x := by
        refine Eq.trans ?_ (twoRhoCharacter_eq eI eX hb x).symm
        rw [← hq, ReductiveDatum.pivotUnit, weightSign]
        simp [twoRhoCharacter]
      refine (W.characterEquiv_apply _ hw).trans ?_
      rw [← hc]
      exact ((toTwisted σ V.obj.V).map_smulₛₗ _ u).symm.trans
        (congrArg (toTwisted σ V.obj.V) (V.obj.pivot_apply_of_mem 0 hu).symm)
  exact congrArg (twistDual f) (LinearMap.congr_fun h (toTwisted σ V.obj.V v))

end Pivotal

end Published3.Links.StandardPivotal
