import Canon.Lemmas.MainEquivalence.MovingDivisors.ExtensionPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledCovers
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MatchedPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues

/-!
# The labelled chain of a pair with a point of the extension

Over an extension of the parameters over which a divisor has labels, the pairs of bundles that agree
off the divisor are labelled chains. Here such chains are taken of a pair over the given parameters
with a point of the extension. Their modifications come from the arrow of the pair.

## Main results

* `SatakeTheory.MainEquivalence.exists_chain_hasModification`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel LanglandsTheory.Hecke SatakeTheory.ModuleFibre
open MainEquivalence.PartialBundle
open LanglandsStatement.HeckeActionOperad HopfAlgebra

namespace SatakeTheory.MainEquivalence

/-- Arrows over an identity go to identities. -/
theorem map_eq_eqToHom_of_isHomLift {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮}
    {R : 𝒮} {a b : 𝒳} {φ : a ⟶ b} (h : p.IsHomLift (𝟙 R) φ) (e : p.obj a = p.obj b) :
    p.map φ = eqToHom e := by
  rw [IsHomLift.fac' p (𝟙 R) φ]
  simp

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k} {Q : (squareRootGerbe (lineOver L S)).obj}
  {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ testScheme Q.point.fst.algebra} {q : U' ⟶ U}
  {hq : IsPullback q p' p (testHom (rootStructure Q))} {v : U ⟶ X}
  {n t : ℕ} {e : Fin (n + 1) → Fin t}
  {z : Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size →
    (testScheme Q.point.fst.algebra ⟶ X)}
  {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U'}
  {hd : d.hom ≫ lift (q ≫ v) p' = graphsComplementι _}
  {c : (rootedPairsOff L p' (q ≫ v)).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
  (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction e)))
  {E : (fiberProduct (ofFunctorMap (coyoneda.map (rootStructure Q).op))
    (pairsToBase L (p := p) (v := v))).toBasedCategory ⥤ᵇ
      (rootedPairsOff L p' (q ≫ v)).toBasedCategory}
  (hE : E.comp (pairsToBase L) = fiberProductFst _ _)
  (θ : E.comp (extendPairs L hq v) ⟶ fiberProductSnd _ _)
  {w : (rootedPairsOff L p v).obj} (μ : Q ⟶ w.fst)
  (hμ : rootStructure Q ≫ μ.point.fst.map = fromBase (pairsToBase L) w)

include α hE θ

/-- **The modification of the labelled chain of a pair** comes from the map off the labels that is
inverse to the arrow of the pair. -/
theorem exists_chain_hasModification {J : Type u} [Fintype J]
    {y : J → (testScheme Q.point.fst.algebra ⟶ X)}
    {σ : ULift.{u} (Fin (n + 1)) → J} (hσ : Function.Surjective σ)
    (hy : ∀ i, z (actionLabels.{u} e i) = y (σ i))
    {β : restriction (p := p) v Q.point.fst (rootStructure Q) ⟶ (restrictRoots L p v).obj w.snd}
    (hβ : β = (restrictRoots L p v).map μ ≫ w.iso.hom)
    {o : MapOver (graphsComplementι (paramTuple y β.map.hom))
      (Q.point.fst.torsor.pullback (offToBase y β.map.hom)) w.snd.point.fst.torsor}
    (ho : IsOffMap (Q := w.snd.point.fst) β o) :
    ∃ φ : w.snd.point.fst.algebra ⟶ (labelsActionFibre L e).p.obj
        ((E.comp c).obj (extensionPoint (q := pairsToBase L) (a := w) hμ)),
      IsIso φ ∧ w.iso.hom.map ≫ φ = eqToHom ((E.comp c).w_obj
        (extensionPoint (q := pairsToBase L) (a := w) hμ)).symm ∧
      HasModification ((labelsModification L e).obj ((E.comp c).obj (extensionPoint
        (q := pairsToBase L) (a := w) hμ)))
        (⟨β.map.hom, _, o⟩ : Modification w.snd.point.fst.algebra y Q.point.fst.torsor) φ ∧
      ∀ i, ((labelsModification L e).obj ((E.comp c).obj (extensionPoint
        (q := pairsToBase L) (a := w) hμ))).points i = testHom (β.map ≫ φ) ≫ y (σ i) := by
  let x := extensionPoint (q := pairsToBase L) (a := w) hμ
  have hθ : IsIso (θ.app x) := @LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ _ _ _ _ _
    (θ.app x) (θ.isHomLift' x)
  have hα : IsIso (α.app (E.obj x)) := @LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ _ _ _ _ _
    (α.app (E.obj x)) (α.isHomLift' (E.obj x))
  have h₁ : (rootedPairsOff L p v).p.map (θ.app x) = eqToHom (E.w_obj x) :=
    map_eq_eqToHom_of_isHomLift (θ.isHomLift' x) _
  have h₂ : (SatakeTheory.HeckeKernel.stepTarget (actionLabels.{u} e) L).p.map (α.app (E.obj x)) =
      eqToHom (c.w_obj (E.obj x)).symm :=
    map_eq_eqToHom_of_isHomLift (α.isHomLift' (E.obj x)) _
  have h₃ : ((E.obj x).fst.point.snd.2 ≫ (E.obj x).fst.point.iso.inv) ≫
      (θ.app x).fst.point.fst.map = μ.point.fst.map := by
    have h := fromBase_comp E (pairsToBase L) x
    rw [hE] at h
    exact (congrArg₂ (· ≫ ·) (base_eq_fromBase (E.obj x)) h₁).trans
      (h.symm.trans (Category.comp_id _))
  obtain ⟨φ, hφ, hφ', h⟩ := exists_hasModification L hq (α.app (E.obj x)) (θ.app x) μ.point.fst
    h₃ hσ hy ((restrictRoots L p v).map μ).base_map hβ ho
  refine ⟨φ, hφ, ?_, h⟩
  have h₄ : eqToHom (E.w_obj x) ≫ w.iso.hom.map ≫ φ = eqToHom (c.w_obj (E.obj x)).symm :=
    (congrArg (· ≫ w.iso.hom.map ≫ φ) h₁.symm).trans (hφ'.trans h₂)
  rw [← cancel_epi (eqToHom (E.w_obj x)), h₄, eqToHom_trans]

end SatakeTheory.MainEquivalence

end
