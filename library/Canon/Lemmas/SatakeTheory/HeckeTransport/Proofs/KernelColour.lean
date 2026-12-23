import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourFibre

/-!
# Kernels of Hecke functors as colours

Let the chains on discs over a colour of Hecke kind be the square roots of a line on a local Hecke
stack.  Half-twisted D-modules on the latter are then colours.  Beside a module such a colour acts
through the pairs of roots on the Hecke stack that the chains of the action are.

## Main definitions and results

* `SatakeTheory.HeckeTransport.kernelToFibre`: half-twisted D-modules on the local Hecke stack as
  objects of the automorphic family over a colour.
* `SatakeTheory.HeckeTransport.exists_isAction_of_isUniversalTransformation`: the action of kernels
  as a pushed tensor product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq deRhamMap)
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory.HeckeTransport

/-- A morphism that is the inverse of another one up to isomorphisms. -/
theorem hom_inv_comp_eq {C : Type*} [Category* C] {A B D E F : C} (f : A ⟶ B) [IsIso f] (i : D ≅ B)
    (j : E ≅ A) {d : D ⟶ E} (h : d ≫ j.hom = i.hom ≫ inv f) (g : E ⟶ F) :
    f ≫ i.inv ≫ d ≫ g = j.inv ≫ g := by
  rw [(Iso.eq_comp_inv j).2 h]
  simp

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n : ℕ}

section Colour

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (s : ℕ)
  {Z : ClassicalPrestack k} (Ψ : (labelsDisc hL n).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The points at a colour beside a module, in a prestack that its chains on discs map to. -/
abbrev besideMap : positionPoints (globalOperations χ hχ)
      (ComposableArrows.mk₀ (besideLabels.{u} n s)) (colourPosition.{u} n s) ⟶
    (Prestack.dgPoints Z.deRham : SSet.{u + 1}) :=
  fibreMap (hlift := exists_isHomLift_of_leftFibrations hG)
    (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) ((labelsDiscChain hL hG n s).comp Ψ)

omit [CharZero k] in
/-- They lie over the algebras. -/
theorem besideMap_algebra : besideMap hL hG s Ψ ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ globalAlgebras χ hχ :=
  fibreMap_algebra _ _ _

/-- Among the points at the colour alone they are those of the discs. -/
theorem keptPositionPoints_besideMap :
    keptPositionPoints algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
          (0 : Fin 1) ≫ besideMap hL hG s Ψ = localMap hL Ψ := by
  have h₁ : besideMap hL hG s Ψ = (labelsSpaceIso hG n s).inv ≫
      Prestack.dgPointsMap (deRhamMap (labelsDiscChain hL hG n s)) ≫
        Prestack.dgPointsMap (deRhamMap Ψ) := by
    rw [← Prestack.dgPointsMap_comp, ← Hecke.deRhamMap_comp]
    rfl
  rw [h₁]
  exact hom_inv_comp_eq (labelsFromLocal n s χ hχ) (labelsSpaceIso hG n s) (localSpaceIso hL _)
    (dgPointsMap_labelsDiscChain hL hG n s) _

variable {s Ψ} {K : SSet.{u + 1}} {V : K ⟶ (Prestack.QCoh Z.deRham : SSet.{u + 1})}
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (besideLabels.{u} n s))}

/-- A colour of Hecke kind alone is the only one. -/
theorem eq_heckeColour (i : Fin (FactorisationOperad.single.{u + 1} (heckeColour n)).index.card) :
    (0 : Fin 1) = i :=
  Subsingleton.elim (α := Fin 1) _ i

/-- **The value at the colour** of crystals on a prestack that its chains on discs map to. -/
theorem valueAt_of_aloneSections (ha : a ≫ colourRestriction χ hχ (besideLabels.{u} n s) =
      V ≫ aloneSections hL (eq_heckeColour.{u} (n := n)) Ψ) :
    a ≫ valueAt (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (besideLabels.{u} n s)) (colourPosition.{u} n s) =
      V ≫ positionSections (moduleFamilyProj k) (besideMap hL hG s Ψ)
        (besideMap_algebra hL hG s Ψ) := by
  have : IsIso (keptPositionPoints algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
        (0 : Fin 1)) := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  refine comp_valueAt_of_keepSections (σ₀ := ComposableArrows.mk₀ (besideLabels.{u} n s))
    (r := (0 : Fin 1)) algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (fibreMap_algebra _ _ Ψ) ?_ _
      (keptPositionPoints_besideMap hL hG s Ψ)
  exact (ha =≫ _).trans ((Category.assoc _ _ _).trans
    (V ≫= aloneSections_colourValue hL (eq_heckeColour.{u} (n := n)) Ψ))

end Colour

variable {Hl : ClassicalPrestack k} {Λ : StackLine Hl}

section Kernels

variable (Λ) in
/-- Negation of the roots of a line, in the centre of their gerbe. -/
def gerbeCentre : (squareRootGerbe Λ).baseCenter :=
  ⟨(gerbeNeg Λ).hom, fun P => Hl.p.map_id P.point⟩

omit [CharZero k] in
/-- Negating twice changes nothing. -/
theorem gerbeCentre_mul_self : gerbeCentre Λ * gerbeCentre Λ = 1 :=
  Subtype.ext (gerbeNeg Λ).hom_inv_id

variable {Ψ : (labelsDisc hL n).toBasedCategory ⥤ᵇ (squareRootGerbe Λ).toBasedCategory}
  (hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
  (hneg : ∀ P, Ψ.map ((colourCentre hL (Y := FactorisationOperad.single.{u + 1} (heckeColour n))
    (r := (0 : Fin 1)) rfl).1.app P) = negHom (Ψ.obj P))

/-- Half-twisted D-modules on a local Hecke stack as objects of the automorphic family over a
colour. -/
def kernelToFibre : (halfTwisted Λ : SSet.{u + 1}) ⟶ fibre (automorphicFamily.proj k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single.{u + 1} (heckeColour n))) :=
  colourToFibre hL eq_heckeColour hΨ rfl (gerbeCentre Λ) gerbeCentre_mul_self hneg

end Kernels

section Action

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {Ψ : (labelsDisc hL n).toBasedCategory ⥤ᵇ (squareRootGerbe Λ).toBasedCategory}
  {r : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) _)).tensor (Λ.pullback r))
    (L.pullback (heckeModified X (hopfGroup k H) _))}
  {s : ℕ} {e : Fin (n + 1) → Fin s}
  {Φ : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (heckeGerbe L Λ r (stepTuple X (actionLabels e))).toBasedCategory}
  (τ : Φ.comp (gerbeEnds (actionLabels e) φ) ⟶ chainRoots L (isStep_colourAction e))
  (σ : Φ.comp (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e))) ⟶
    (labelsChainDisc hL hG e).comp Ψ)
  {K : SSet.{u + 1}}
  {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
    (ComposableArrows.mk₀ (besideLabels.{u} n s))}
  {V : K ⟶ (Prestack.QCoh (squareRootGerbe Λ).deRham : SSet.{u + 1})}
  (hV : a ≫ valueAt _ _ _ _ (colourPosition.{u} n s) = V ≫ positionSections (moduleFamilyProj k)
    (besideMap hL hG s Ψ) (besideMap_algebra hL hG s Ψ))
  {F : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
  (hF : a ≫ valueAt _ _ _ _ (modulePlace.{u} n s) =
    F ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (besideLabels.{u} n s))

/-- The values at the colour and at the module. -/
def kernelValue (i : Fin 2) : PositionValue (ω := globalOperations χ hχ)
    (β := globalAlgebras χ hχ) (p := moduleFamilyProj k) a
      (![colourPosition.{u} n s, modulePlace.{u} n s] i) :=
  match i with
  | 0 => ⟨_, Prestack.dgPoints.algebra _, besideMap hL hG s Ψ, besideMap_algebra hL hG s Ψ, V, hV⟩
  | 1 => besideValue hG hF

variable (Λ L r e) in
/-- The pairs of roots on the Hecke stack, with their modification of discs and with their first
bundle. -/
def gerbeMap (i : Fin 2) :
    (Prestack.dgPoints (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham : SSet.{u + 1}) ⟶
      (kernelValue hL hG hV hF i).space :=
  match i with
  | 0 => Prestack.dgPointsMap (deRhamMap (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e))))
  | 1 => Prestack.dgPointsMap (deRhamMap (heckeGerbeSource L Λ r (stepTuple X (actionLabels e))))

/-- They lie over the algebras. -/
theorem gerbeMap_base (i : Fin 2) : gerbeMap hL Λ L hG r e hV hF i ≫
    (kernelValue hL hG hV hF i).base = Prestack.dgPoints.algebra _ :=
  match i with
  | 0 => Prestack.dgPointsMap_algebra _
  | 1 => Prestack.dgPointsMap_algebra _

include τ σ in
/-- The modification of discs and the first bundle of the pairs of roots are those of the transports
to the colour and to the module. -/
theorem isTransportedMap_gerbeMap (i : Fin 2) : IsTransportedMap (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ω := globalOperations χ hχ) (globalAlgebras χ hχ)
    (x := labelsStart.{u} e) (toPlace.{u} e i) (kernelValue hL hG hV hF i).base
    (operationMap hG Φ ≫ gerbeMap hL Λ L hG r e hV hF i) (kernelValue hL hG hV hF i).map :=
  match i with
  | 0 => by
    have h := LocalHecke.isTransportedMap_fibreMap
      (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) (toPlace.{u} e 0)
      (Ψ := (chainProjection hG _).comp
        (Φ.comp (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e)))))
      (Φ := (labelsDiscChain hL hG n s).comp Ψ)
      (BasedCategory.whiskerLeft (chainProjection hG _) σ ≫
        eqToHom (congrArg (BasedFunctor.comp · ((labelsTransport hG e).comp
            ((labelsDiscChain hL hG n s).comp Ψ)))
          (projection_comp_inclusion hG (mapOperation (colourAction n e)))))
    have h₁ := operationMap_comp hG (Ψ := Φ)
      (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e)))
    exact (congrArg (fun g => IsTransportedMap _ (toPlace.{u} e 0) _ g _) h₁).mp h
  | 1 => by
    have h := isTransportedMap_toStart hG (gerbeTransportStart e τ)
    have h₁ := operationMap_comp hG (Ψ := Φ)
      (heckeGerbeSource L Λ r (stepTuple X (actionLabels e)))
    exact (congrArg (fun g => IsTransportedMap _ (toPlace.{u} e 1) _ g _) h₁).mp h

omit [CharZero k] in
include τ in
/-- The modified bundle of the pairs of roots is that of the transport to the end. -/
theorem isTransportedMap_gerbeTarget : IsTransportedMap (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ω := globalOperations χ hχ) (globalAlgebras χ hχ)
    (x := labelsStart.{u} e) (pushHom (π := toFinPtd.{u + 1}) (σ := labelsChain.{u} e)
      (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))
    (Prestack.dgPoints.algebra (rootedTuples L s).deRham)
    (operationMap hG Φ ≫ Prestack.dgPointsMap
      (deRhamMap (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ)))
    (operationMap hG (startFunctor L (identityOperation (moduleObject.{u + 1} s)))) := by
  have h := isTransportedMap_toEnd hG (gerbeTransportEnd e τ)
  have h₁ := operationMap_comp hG (Ψ := Φ)
    (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ)
  exact (congrArg (fun g => IsTransportedMap _ (pushHom (π := toFinPtd.{u + 1})
    (σ := labelsChain.{u} e) (ModuleOperation.modulePosition (moduleObject.{u + 1} s))) _ g _)
      h₁).mp h

variable (Λ L r e) in
/-- The sheaves on the pairs of roots whose tensor product is pushed to the modified bundle. -/
abbrev kernelFactors (V : K ⟶ (Prestack.QCoh (squareRootGerbe Λ).deRham : SSet.{u + 1}))
    (F : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})) :
    Fin 2 → (K ⟶ (Prestack.QCoh (heckeGerbe L Λ r (stepTuple X (actionLabels e))).deRham :
      SSet.{u + 1})) :=
  ![V ≫ ClassicalPrestack.dmodPullback (heckeGerbeLocal L Λ r (stepTuple X (actionLabels e))),
    (F ≫ (halfTwistedProd L _).ι) ≫
      ClassicalPrestack.dmodPullback (heckeGerbeSource L Λ r (stepTuple X (actionLabels e)))]

/-- These are the pullbacks of the values at the colour and at the module. -/
theorem sections_kernelValue (i : Fin 2) :
    ((kernelValue hL hG hV hF i).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (gerbeMap hL Λ L hG r e hV hF i)
          (gerbeMap_base hL hG hV hF i) =
    kernelFactors Λ L r e V F i ≫ (Prestack.QCoh _).ι :=
  match i with
  | 0 => (underlyingPullback_ι (deRhamMap (heckeGerbeLocal L Λ r _)) _).symm
  | 1 => (underlyingPullback_ι (deRhamMap (heckeGerbeSource L Λ r _)) _).symm

variable {N₀ : K ⟶ (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _)}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _))}
  {w : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra _)}
  (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)

include τ σ hΦ hV hF in
/-- **Universal edges of an action of kernels** from a universal transformation on the pairs of
roots. -/
theorem exists_family_of_isUniversalTransformation
    (hw : IsUniversalTransformation (fun i => kernelFactors Λ L r e V F i ≫ (Prestack.QCoh _).ι)
      (N₀ ≫ (Prestack.QCoh _).ι)
      (Prestack.dgPointsMap (deRhamMap (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ)))
      (Prestack.dgPointsMap_algebra _) x pr w) :
    ∃ J : K ⊗ Δ[1] ⟶ globalHeckeSheaves χ hχ,
      J ≫ correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
          (moduleFamilyProj k) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (colourAction n e)) ∧
      ι₀ ≫ J = a ≫ toFamily _ _ _ _ ∧ ι₁ ≫ J = (N₀ ≫ tupleSections hG s) ≫ toFamily _ _ _ _ ∧
      ∀ l : K _⦋0⦌, IsUniversalGlobalEdge χ hχ
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ J)) :=
  exists_family_of_spaces (f := colourAction.{u + 1} n e)
    (leftFibrations_globalOperations χ hχ hG) (c := tuplePosition.{u} s)
    (fun c' => (eq_tuplePosition c').symm) (card_leaves_labelsStart.{u} e)
    (strictMono_places.{u} n s) (toPlace.{u} e) (a' := a) (kernelValue hL hG hV hF)
    (b' := N₀ ≫ tupleSections hG s) (tupleValue hG N₀)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (HeckeActionOperad.moduleObject.{u + 1} s)) L R)
    (J := operationMap hG Φ) (operationMap_algebra hG _) (descends_operationMap hG _ hΦ)
    (g := gerbeMap hL Λ L hG r e hV hF) (gerbeMap_base hL hG hV hF)
    (isTransportedMap_gerbeMap hL hG τ σ hV hF)
    (g' := Prestack.dgPointsMap
      (deRhamMap (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ)))
    (Prestack.dgPointsMap_algebra _) (isTransportedMap_gerbeTarget hG τ) (x := x) (pr := pr)
    (u := w) ((congrArg (fun V => IsUniversalTransformation V _ _ _ _ _ _)
      (funext (sections_kernelValue hL hG hV hF))).mpr hw)

variable (hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
  (hneg : ∀ P, Ψ.map ((colourCentre hL (Y := FactorisationOperad.single.{u + 1} (heckeColour n))
    (r := (0 : Fin 1)) rfl).1.app P) = negHom (Ψ.obj P))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (M : K ⟶ (halfTwisted Λ : SSet.{u + 1}))

include τ σ hΦ hA in
/-- **The action of kernels as a pushed tensor product.**  Let the tensor products of the inverse
images of some kernels and some half-twisted crystals on the pairs of roots have a universal
transformation to the inverse images of some crystals from the modified bundle.  The latter are
half-twisted and the values of the action. -/
theorem exists_isAction_of_isUniversalTransformation
    (hw : IsUniversalTransformation (fun i => kernelFactors Λ L r e (M ≫ (halfTwisted Λ).ι) F i ≫
        (Prestack.QCoh _).ι) (N₀ ≫ (Prestack.QCoh _).ι)
      (Prestack.dgPointsMap (deRhamMap (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ)))
      (Prestack.dgPointsMap_algebra _) x pr w) :
    ∃ N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}),
      N ≫ (halfTwistedProd L _).ι = N₀ ∧
      IsAction χ hχ e (M ≫ kernelToFibre hL hΨ hneg) (F ≫ crystalsToFibre hG s)
        (N ≫ crystalsToFibre hG s) := by
  have := quasicategory_dgAlgebra k
  let C : K ⟶ sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) :=
    M ≫ InfinityCat.fullMap (aloneSections hL (eq_heckeColour.{u} (n := n)) Ψ)
      fun N hN => (isHalfTwisted_aloneSections_iff hL eq_heckeColour hΨ rfl (gerbeCentre Λ)
        gerbeCentre_mul_self hneg N).2 hN
  obtain ⟨a, g, haC, haF, hg, hcol⟩ := exists_isColoured_crystals hG hA hL C F
  have hV := valueAt_of_aloneSections hL hG (V := M ≫ (halfTwisted Λ).ι) haC
  obtain ⟨J, hJ, h₀, h₁, hJu⟩ := exists_family_of_isUniversalTransformation hL hG τ σ hV haF hΦ hw
  have hN (l : K _⦋0⦌) := (toFamily_tupleSections_mem_iff hG s (N₀.app _ l)).1 (by
    have h := isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG _ (hJu l) (by
      rw [δ_one_component, h₀, ← hg]
      exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ l).1.2)
    rwa [δ_zero_component, h₁] at h)
  let N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) :=
    Subcomplex.lift N₀ (range_le_fullSubcomplex _ hN)
  refine ⟨N, rfl, g, hcol,
    carries_of_isUniversalEdge (leftFibrations_globalOperations χ hχ hG)
      (P := automorphicObjects χ hχ) rfl hA hJ (h₀.trans hg.symm) (h₁.trans ?_) hJu⟩
  exact ((Category.assoc _ _ _).trans ((N ≫= crystalsToFibre_ι hG s).trans
    ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))).symm

end Action

end SatakeTheory.HeckeTransport

end
