import Canon.Lemmas.MainEquivalence.Families.Proofs.ActionOperations
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Families.Proofs.SeenImages
import Canon.Lemmas.MainEquivalence.Families.TransportedImages
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ComposedTransports
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePulledMaps

/-!
# The pairs over a cover and transport of chains to the output

The chains of the pairs of bundles over a cover have images over all operations of the action of the
permutations of the labels.  With the second bundle of a pair those over the action of the colour
are a base change of the transport of chains to the module.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_transport`: for any operations isomorphic
  to the action of the colour and to the identity of the module.
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_acted`: for the images of the pairs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat SSet
open LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory

namespace SatakeTheory.MainEquivalence

/-- Transport of objects along an isomorphism is an equivalence. -/
theorem isPointEquivalence_operationTransport {k : Type u} [CommRing k] {B : Type (u + 1)}
    [Category.{0} B] {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) {ρ σ : B} (f : ρ ⟶ σ)
    [IsIso f] : IsPointEquivalence (operationTransport p hlift hfac f) :=
  .of_isEquivalence_fibre (isEquivalence_fibre_operationTransport_of_isIso p hlift hfac f)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

section Covers

variable {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  {n : ℕ} {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U'}
  (hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι _) [Mono (lift v p)]

/-- **The second bundle of the pairs over a cover is a base change of transport of chains** between
operations isomorphic to the action of the colour and to the identity of the module. -/
theorem isPointEquivalence_pairLift_transport {ρ σ : HeckeOperation.{u}}
    (α : ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n id)) ⟶ ρ) [IsIso α]
    (β : ModuleOperation.toOperation.obj (identityOperation (moduleObject.{u + 1} (n + 1))) ⟶ σ)
    [IsIso β] {f : ρ ⟶ σ}
    (hf : α ≫ f = ModuleOperation.toOperation.map (toEnd (colourAction.{u + 1} n id)) ≫ β)
    {c : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory ⥤ᵇ
      (operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ρ).toBasedCategory}
    {h : (fiberProduct φ (rootBase L S)).toBasedCategory ⥤ᵇ
      (operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) σ).toBasedCategory}
    (κ : (((coverLabels L hq d.hom hd).chains (isStep_colourAction.{u} id)).comp
      (chainInclusion hG _)).comp (operationTransport (HeckeChain.toBase χ hχ)
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) α) ⟶ c)
    (θ : c.comp (operationTransport (HeckeChain.toBase χ hχ)
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f) ⟶
      (coverSecond L φ).comp h) :
    IsPointEquivalence (pairLift c (coverSecond L φ) θ) := by
  let hl := exists_isHomLift_of_leftFibrations hG
  let hu := @existsUnique_factor_of_leftFibrations _ _ _ _ _ hG
  let J := (chainProjection hG (identityOperation (moduleObject.{u + 1} (n + 1)))).comp
    (startFunctor L _)
  have hJ : IsPointEquivalence J := .of_isEquivalence_fibre fun R =>
    isEquivalence_fibre_curveProjection_comp χ hχ hl hu _ _ R
      (isEquivalence_fibre_startFunctor (isIdle_identityOperation _) L R)
  have e : ModuleOperation.toOperation.map (toEnd (colourAction.{u + 1} n id)) =
      α ≫ f ≫ inv β := by
    rw [← Category.assoc, hf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨ε⟩ := nonempty_finish_hom hG (id : Fin (n + 1) → Fin (n + 1))
  let T {ρ σ : HeckeOperation.{u}} (o : ρ ⟶ σ) :=
    operationTransport (HeckeChain.toBase χ hχ) hl hu o
  let τ : T (ModuleOperation.toOperation.map (toEnd (colourAction.{u + 1} n id))) ⟶
      (T α).comp ((T f).comp (T (inv β))) :=
    eqToHom (congrArg T e) ≫ (PointArrows.transportComp hl hu α (f ≫ inv β)).inv ≫
      BasedCategory.whiskerLeft (T α) (PointArrows.transportComp hl hu f (inv β)).inv
  exact isPointEquivalence_pairLift_coverSecond hq hd
    ((isPointEquivalence_chainInclusion hχ hG _).comp
      (isPointEquivalence_operationTransport hl hu α))
    ((isPointEquivalence_operationTransport hl hu (inv β)).comp hJ)
    (ε ≫ BasedCategory.whiskerLeft (chainInclusion hG _) (BasedCategory.whiskerRight τ J)) κ θ

variable {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
  (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
  (E : Deck.BaseImages (coverChains χ hχ hq d.hom hd hb hφ hz))
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)

/-- **The second bundle of the pairs over a cover is a base change of the transport** of their
images to the module. -/
theorem isPointEquivalence_pairLift_acted
    {i j : Operation (Deck.functor (labelsAction.{u + 1} n) ⋙ toFinPtd.{u + 1})} (f : i ⟶ j)
    (hi : i.src.2 = ⟨0⟩) (hi' : i.tgt.2 = ⟨1⟩) (hj : j.src.2 = ⟨1⟩) (hj' : j.tgt.2 = ⟨1⟩)
    {h : (fiberProduct φ (rootBase L S)).toBasedCategory ⥤ᵇ
      (operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((Operation.along
          (Deck.functor (labelsAction.{u + 1} n)) toFinPtd).obj j)).toBasedCategory}
    (θ : (toOperationFibre (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (E.acted.functor_comp hp
          (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp) i).comp
            (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
              (existsUnique_factor_of_leftFibrations hG)
                ((Operation.along (Deck.functor (labelsAction.{u + 1} n)) toFinPtd).map f)) ⟶
      (coverSecond L φ).comp h) :
    IsPointEquivalence (pairLift (toOperationFibre (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (E.acted.functor_comp hp
        (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp) i) (coverSecond L φ) θ) := by
  have := isIso_actionWhole hi hi'
  obtain ⟨β, hβ, e⟩ := exists_actionWhole_eq hj hj'
  have e' : actionWhole i ≫ (Operation.along (Deck.functor (labelsAction.{u + 1} n))
      toFinPtd).map f = actionWhole j :=
    ((Deck.wholeCone (labelsAction.{u + 1} n) Ends.isInitial Ends.isTerminal
      positionMap_labelsAction).naturality f).symm.trans (Category.id_comp _)
  obtain ⟨κ⟩ := FamilyImages.nonempty_transport_hom (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (K := ((coverLabels L hq d.hom hd).chains
      (isStep_colourAction.{u} id)).comp (chainInclusion hG _)) E.acted hp
        (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp i
  exact isPointEquivalence_pairLift_transport hG hq hd (actionWhole i) β (e'.trans e) κ θ

end Covers

end SatakeTheory.MainEquivalence

end
