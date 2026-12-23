import Canon.Lemmas.StableMappingClass.GroupHomology.BarAugmentation
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Published3.TwistedHomology.Aspherical
import Canon.Published3.TwistedHomology.Zero

/-!
# Homology of the circle with local coefficients

The proofs compute the homology of the circle with coefficients in a representation of its
fundamental group.  The isomorphism with the homology of the infinite cyclic group is the official
one for an aspherical space, and in degree zero that one is the official isomorphism from the
coinvariants; the value `k / (u - 1)` for coefficients of rank one is the module of coinvariants.

## Main results

* `Published3.Links.CircleHomology.asphericalHomologyIso_H0π`: in degree zero the isomorphism for an
  aspherical space is that from the coinvariants.
* `Published3.Links.CircleHomology.circleTwistedHomologyIso_eq`: the homology of the circle.
* `Published3.Links.CircleHomology.quotientSpanEquiv_mk`: the homology of degree zero of the circle
  for coefficients of rank one.
-/

universe u

open CategoryTheory AlgebraicTopology Published3.TwistedHomology Representation Opposite Simplicial

namespace Published3.Links.CircleHomology

section Zero

variable {k : Type u} [CommRing k]

/-- Maps of complexes act on the classes of degree zero through the chains. -/
theorem homologyMap_zeroClass {K L : ChainComplex (ModuleCat.{u} k) ℕ} (φ : K ⟶ L) (x : K.X 0) :
    HomologicalComplex.homologyMap φ 0 (zeroClass K x) = zeroClass L (φ.f 0 x) := by
  have h : (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ HomologicalComplex.homologyMap φ 0 =
      φ.f 0 ≫ L.pOpcycles 0 ≫ L.isoHomologyι₀.inv := by
    rw [← cancel_mono L.isoHomologyι₀.hom]
    simp
  exact ConcreteCategory.congr_hom h x

/-- The homology class of a cycle of degree zero is that of the chain. -/
theorem homologyπ_eq_zeroClass (K : ChainComplex (ModuleCat.{u} k) ℕ) (x : K.cycles 0) :
    K.homologyπ 0 x = zeroClass K (K.iCycles 0 x) := by
  have h : K.homologyπ 0 = K.iCycles 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
    rw [← cancel_mono K.isoHomologyι₀.hom]
    simp
  exact ConcreteCategory.congr_hom h x

/-- The class of an element of the coefficients in the group homology of degree zero. -/
theorem H0π_eq_zeroClass {G : Type u} [Group G] (A : Rep.{u} k G) (a : A.V) (i : Fin 0 → G) :
    groupHomology.H0π A a =
      zeroClass (groupHomology.inhomogeneousChains A) (Finsupp.single i a) := by
  obtain rfl : default = i := Subsingleton.elim _ _
  have h : (groupHomology.chainsIso₀ A).inv a = Finsupp.single default a := by
    simp [groupHomology.chainsIso₀]
  exact (homologyπ_eq_zeroClass _ ((groupHomology.cyclesIso₀ A).inv a)).trans (congrArg _
    ((ConcreteCategory.congr_hom (groupHomology.cyclesIso₀_inv_comp_iCycles A) a).trans h))

variable {X E : Type u} [TopologicalSpace X] {x₀ : X} (A : Rep.{u} k (FundamentalGroup X x₀))

/-- For a chain `c` of degree zero of the universal cover the class of `a ⊗ c` is the class of `a`,
multiplied by the sum of the coefficients of `c`. -/
theorem zeroClass_mk (a : A.V) (c : (universalCoverChains k X x₀).X 0) :
    zeroClass ((universalCoverChains k X x₀).coinvariantsTensorObj A)
        (Rep.coinvariantsTensorMk A _ a c) =
      (universalCoverAugmentation k x₀).hom c •
        coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a) := by
  let f : MonoidAlgebra k (LiftedSimplex X x₀ (op ⦋0⦌)) →ₗ[k]
      (twistedChains A (liftedSimplicesAction X x₀)).homology 0 :=
    (zeroClass (twistedChains A (liftedSimplicesAction X x₀))).comp
      (Rep.coinvariantsTensorMk A ((universalCoverChains k X x₀).X 0) a)
  have h : f = (liftedAugmentation k).smulRight
      (coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a)) := by
    refine MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
    refine (vertexClass_eq A (exists_edge_liftedBasePoint X x₀) w a).trans ?_
    refine (one_smul k _).symm.trans ?_
    exact congrArg (· • coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a))
      (liftedAugmentation_single k w 1).symm
  exact LinearMap.congr_fun h c

variable [TopologicalSpace E] [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) {e₀ : E}
  (he : p e₀ = x₀)

/-- **Degree zero.**  The isomorphism from the homology of the fundamental group of an aspherical
space is in degree zero the isomorphism from the coinvariants. -/
theorem asphericalHomologyIso_H0π (a : A.V) :
    (asphericalHomologyIso cov he A 0).hom (groupHomology.H0π A a) =
      coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a) := by
  classical
  let P := universalCoverResolution cov he k
  let f := ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k (FundamentalGroup X x₀)) P
  have hf : f.f 0 ≫ P.π.f 0 = (Rep.barResolution k (FundamentalGroup X x₀)).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero _ _ _).trans (Category.comp_id _)
  refine (ConcreteCategory.congr_hom (groupHomologyIso_hom_eq A 0 P f hf) _).trans ?_
  rw [H0π_eq_zeroClass A a 1]
  refine (homologyMap_zeroClass _ _).trans ?_
  let x : (Rep.barResolution k (FundamentalGroup X x₀)).complex.X 0 :=
    Finsupp.single 1 (MonoidAlgebra.single 1 1)
  have h1 : (((groupHomology.inhomogeneousChainsIso A).hom ≫
      (((Rep.coinvariantsTensor k _).obj A).mapHomologicalComplex _).map f).f 0)
        (Finsupp.single 1 a) = Rep.coinvariantsTensorMk A _ a ((f.f 0).hom x) :=
    congrArg (((Rep.coinvariantsTensor k _).obj A).map (f.f 0))
      (Rep.finsuppToCoinvariantsTensorFree_single 1 a)
  have h2 : (universalCoverAugmentation k x₀).hom ((f.f 0).hom x) = 1 :=
    (congrArg (fun g => Rep.Hom.hom g x) hf).trans
      (StableMappingClass.barResolution_π_f_zero_single k _ _ 1 1)
  refine (congrArg (zeroClass _) h1).trans ((zeroClass_mk A a _).trans ?_)
  exact (congrArg (· • coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a)) h2).trans
    (one_smul _ _)

end Zero

variable {k : Type} [CommRing k] (z : Circle) (A : Rep.{0} k (FundamentalGroup Circle z))

/-- **The homology of the circle** with local coefficients is identified with the homology of the
infinite cyclic group by the official isomorphism of an aspherical space. -/
theorem circleTwistedHomologyIso_eq (n : ℕ) :
    circleTwistedHomologyIso z A n =
      (asphericalHomologyIso Circle.isCoveringMap_exp (Circle.exp_arg z) A n).symm ≪≫
        groupHomology.mapIso (B := circleRep z A) (Circle.fundamentalGroupEquiv z)
          (LinearEquiv.refl k A.V)
          (fun g => LinearMap.ext fun a => congrArg (A.ρ · a)
            ((Circle.fundamentalGroupEquiv z).symm_apply_apply g).symm) n :=
  rfl

/-- **The homology of degree zero of the circle** for coefficients `A ≃ k`, on which the positive
loop acts as multiplication by `u`: the isomorphism from `k / (u - 1)` is the official isomorphism
from the coinvariants. -/
theorem quotientSpanEquiv_mk (e : A.V ≃ₗ[k] k) (u : k)
    (h : ∀ a : A.V, e (A.ρ (Circle.positiveGenerator z) a) = u * e a) (a : A.V) :
    quotientSpanEquivCircleTwistedHomologyZero z A e u h (Ideal.Quotient.mk _ (e a)) =
      coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a) := by
  have h1 : groupHomology.quotientSpanEquivH0OfInt (circleRep z A) e u h
      (Ideal.Quotient.mk _ (e a)) = groupHomology.H0π (circleRep z A) a :=
    congrArg (groupHomology.H0π (circleRep z A)) (e.symm_apply_apply a)
  have h2 : (circleTwistedHomologyIso z A 0).hom
      (coinvariantsEquivHomologyZero A (Coinvariants.mk A.ρ a)) =
        groupHomology.H0π (circleRep z A) a := by
    rw [← asphericalHomologyIso_H0π A Circle.isCoveringMap_exp (Circle.exp_arg z) a]
    exact (congrArg (groupHomology.map _ _ 0) (Iso.hom_inv_id_apply _ _)).trans
      (groupHomology.H0π_comp_map_apply _ _ a)
  exact (LinearEquiv.symm_apply_eq (circleTwistedHomologyIso z A 0).toLinearEquiv).2
    (h1.trans h2.symm)

end Published3.Links.CircleHomology
