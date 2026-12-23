import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LineSummand
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow

/-!
# The sheaf of a colour at rational chains

Let one Hecke colour with one label act on a module.  The disc of the colour sees the bundles at the
start and at the end of a chain.  So if the colour is the simple perverse sheaf of a cocharacter of
a torus, its sheaf is not zero at the rational chains whose degrees differ by the cocharacter.

## Main results

* `SatakeTheory.Tori.exists_crossChain`: the chain on the disc of the colour.
* `SatakeTheory.Tori.lift_colourNodes`: its bundles are those at the start and at the end.
* `SatakeTheory.Tori.not_vanishesAt_chainSheaf`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap elementsProj)
open DerivedGeometry.Prestack (sheafPullback underlyingPullback)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

variable {s : ℕ} {e : Fin 1 → Fin s}

/-- The first and the last bundle of the colour of an action are the start and the end. -/
theorem lift_toActing
    (h : (FactorisationOperation.colour (ColourOperation.toFactorisation.obj
      (actingColour.{u} s))).isHecke = true) :
    CrossMap.lift (toActing.{u} e) ((ChainPoint.startNode h).around Set.univ) =
        (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e))).1 ∧
      CrossMap.lift (toActing.{u} e) ((ChainPoint.endNode h).around Set.univ) =
        (finish (mapOperation (colourAction.{u + 1} 0 e))).1 := by
  have hb : ∀ a c, ¬ (mapOperation (colourAction.{u + 1} 0 e)).hom.before a c := fun a c h => h
  refine ⟨GlobalNode.ext ?_ (Set.image_empty _), GlobalNode.ext ?_ (Set.image_empty _)⟩
  · exact Set.eq_empty_of_forall_notMem fun a ha => ha.elim (fun h => h.2.elim fun _ h => h.1)
      fun h => h.2.elim fun c hc => hb a c hc.2
  · refine Set.ext fun a => ⟨fun ha => (CrossMap.lift (toActing.{u} e) _).inputs_subset ha,
      fun _ => Or.inl ⟨rfl, a, ⟨rfl, ?_⟩, rfl, ?_⟩⟩ <;>
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- **The disc of the colour sees the start and the end**: the two bundles of a chain over an action
restrict to those of its colour. -/
theorem lift_colourNodes {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (a : (curveFibre X G (mapOperation (colourAction.{u + 1} 0 e))).obj)
    {B : ColourChain.{u, u + 1} X G} (x : CrossChain a.1 B)
    (hB : B.operation = actingColour.{u} s) (hx : HEq x.operation (toActing.{u} e))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true) :
    x.operation.lift (B.node ((ChainPoint.startNode h).around Set.univ)) =
        (cutAt a (GlobalCut.start _)).1 ∧
      x.operation.lift (B.node ((ChainPoint.endNode h).around Set.univ)) =
        (cutAt a (finish _)).1 := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx ⊢
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  exact (lift_toActing h).imp (·.trans (congrArg Subtype.val (Hecke.lift_id _)).symm)
    (·.trans (congrArg Subtype.val (Hecke.lift_id _)).symm)

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- A map from a chain on the curve over an action to one over the identity of its colour is a map
to the disc of the colour. -/
theorem exists_crossChain_of_isMapOver {c₀ c₁ : HeckeChain χ hχ} {m : c₀ ⟶ c₁}
    (hm : IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e) m)
    {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
    (h₀ : c₀ = .left A) (h₁ : c₁ = (colourChainInclusion χ hχ).obj B) :
    B.operation = actingColour.{u} s ∧
      ∃ x : CrossChain A.chain B.colourChain, HEq x.operation (toActing.{u} e) := by
  subst h₀ h₁
  obtain ⟨h, h', _, hm⟩ := hm
  exact ⟨colourOperation_whole_injective h', (m : RootedCrossChain χ A B).chain,
    (heq_of_eq (congrArg Prod.fst hm)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))⟩

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **The colour of a chain over an action is its restriction to the disc of the colour.** -/
theorem exists_crossChain (a : (actionFibre L e).obj) {B : RootedColourChain.{u, u + 1} k H X}
    (hB : ((chainColour hG e).obj a).1 = (colourChainInclusion χ hχ).obj B) :
    B.operation = actingColour.{u} s ∧
      ∃ x : CrossChain a.1.chain B.colourChain, HEq x.operation (toActing.{u} e) :=
  exists_crossChain_of_isMapOver (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hG)
    (toActing.{u} e) ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).obj a)) rfl hB

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The dg algebra of a point of the local space. -/
theorem algebrasOf_toColourSpace
    (y : (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) _⦋0⦌) :
    algebrasOf ((colourSpacePoints k H X 0).app _ ((toColourSpace hG s).app _ y)) =
      (Prestack.dgPoints.algebra _).app _ y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toColourSpace_algebra hG) (op ⦋0⦌)) y

/-- The sheaf of the colour of a cocharacter has cohomology in degree zero at the rational chains
whose degrees differ by it. -/
theorem not_homologyVanishes_colourSheaf (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (hS : ∀ x, IsSimpleOfWeightAt P ⟨_, v₀, hv₀⟩ rfl x l)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (ε : CommAlgCat.of k k ≅ reducedComponents R)
    {z : (Prestack.dgPoints (actionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : (Prestack.dgPoints.algebra _).app _ z = algebraVertex R)
    {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {n d : Fin r → ℤ}
    (hn : ∀ i, P.cocharacterHom l (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (n i) 1)
    (hd : HasDegrees (coordinate f) (d + n) ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj (classicalPointAt z))))
    (hd' : HasDegrees (coordinate f) d ((cutFunctor (finish _)).obj
      ((forgetCurveRoots L _).obj (classicalPointAt z)))) :
    ¬ ∀ i, ((Prestack.valueTuple _ (colourSheaf hG hv₀ s) ((Prestack.dgPointsMap
      (deRhamMap (chainColour hG e))).app _ z)).obj i).toDGModule.HomologyVanishes 0 := by
  let y := (Prestack.dgPointsMap (deRhamMap (chainColour hG e))).app _ z
  let w := (toColourSpace hG s).app _ y
  have hw : algebrasOf ((colourSpacePoints k H X 0).app _ w) = algebraVertex R :=
    (algebrasOf_toColourSpace hG y).trans ((algebra_dgPointsMap _ z).trans hz)
  obtain ⟨B, hB⟩ : ∃ B : RootedColourChain.{u, u + 1} k H X,
      (classicalPointAt y).1 = (colourChainInclusion χ hχ).obj B :=
    ⟨_, (congrArg (fun d : ComposableArrows (HeckeChain χ hχ) 0 => d.obj 0)
      (keptColourChains_toKeptLocal hG y)).symm⟩
  obtain ⟨hB', x, hx⟩ := exists_crossChain hG (classicalPointAt z)
    ((congrArg Subtype.val (classicalPointAt_dgPointsMap _ z)).symm.trans hB)
  have hp := point_eq_colourSpaceChain hG y hB
  have hh : (FactorisationOperation.colour B.point.chain.operation).isHecke = true := by
    rw [B.operation_eq, hB']
    rfl
  obtain ⟨h₀, h₁⟩ := lift_colourNodes ((forgetCurveRoots L _).obj (classicalPointAt z)) x hB' hx hh
  have hal : B.point.chain.algebra = reducedComponents R := by
    have h := congrArg Prod.snd (colourSpaceChain_base w)
    rw [hw, ← hp] at h
    exact h
  let A := (classicalPointAt z).1.chain
  let ε' : k ≃ₐ[k] A.algebra := CommAlgCat.algEquivOfIso
    (ε ≪≫ eqToIso (ClassicalPrestack.obj_classicalPointAt hz).symm)
  have : IsDomain A.algebra := ε'.symm.toMulEquiv.isDomain _
  have : IsReduced (testScheme A.algebra).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of _)))
  have : Subsingleton (testScheme A.algebra).left :=
    (PrimeSpectrum.comapEquiv ε'.toRingEquiv).symm.injective.subsingleton
  rw [← Prestack.tupleOf_sectionMap, sectionMap_colourSheaf_eq]
  change ¬ ∀ i, ((tupleOf (v₀.app _ w)).obj i).toDGModule.HomologyVanishes 0
  exact not_homologyVanishes_of_degrees hH hT hS hR hw hp
    (CommAlgCat.algEquivOfIso (ε ≪≫ eqToIso hal.symm)) hh x h₀.ge h₁.ge f (d := d) hn hd hd'

/-- **The sheaf of the colour of a cocharacter is not zero at a rational chain** whose degrees at
the start and at the end differ by the cocharacter. -/
theorem not_vanishesAt_chainSheaf (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (hS : ∀ x, IsSimpleOfWeightAt P ⟨_, v₀, hv₀⟩ rfl x l)
    {a : (actionFibre L e).obj} (ha : Nonempty ((actionFibre L e).p.obj a ≅ CommAlgCat.of k k))
    {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {n d : Fin r → ℤ}
    (hn : ∀ i, P.cocharacterHom l (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (n i) 1)
    (hd : HasDegrees (coordinate f) (d + n) ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj a)))
    (hd' : HasDegrees (coordinate f) d ((cutFunctor (finish _)).obj
      ((forgetCurveRoots L _).obj a))) :
    ¬VanishesAt (hoObj (chainSheaf hG hv₀)) a := fun h => by
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k k)
  obtain ⟨φ⟩ := ha
  obtain ⟨z, m, -, hz, -⟩ := exists_dgPoint_of_classicalPoint (φ ≪≫ ε)
  obtain ⟨u, rfl, -⟩ := exists_dgPoint_lift (elementsProj (actionFibre L e) (coyoneda.obj (op a)))
    z (w := ⟨classicalPointAt z, m⟩) rfl
  have hm := fun c => (cutFunctor c).map ((forgetCurveRoots L _).map m)
  refine not_homologyVanishes_colourSheaf hG hv₀ hH hT hS (isFieldAlgebra_resolvedAlgebra k) ε hz f
    hn (hd.of_hom (hm _)) (hd'.of_hom (hm _)) ?_
  rw [← Prestack.valueTuple_pullback, ← Prestack.valueTuple_pullback]
  exact (isZero_iff_forall_homologyVanishes _).1 h u 0

end SatakeTheory.Tori

end
