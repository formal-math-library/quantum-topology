import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Colours
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColouredPair
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TupleCrystals

/-!
# The universal arrow of an action of a colour

Let a Hecke colour with one label act on a half-twisted crystal on bundles with a root and points,
with another such crystal as the value.  On the chains of the action the product of the D-module of
the colour with the pullback of the first crystal from the first bundle has an arrow universal to
pullback of the second one from the last bundle.

## Main results

* `SatakeTheory.Tori.hasProductArrow_of_isAction`: the universal arrow.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- Every object of a full subfamily over a tuple is a tuple of sections. -/
theorem exists_toFullFibre_eq {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
    {P : Set ((correspondenceFamily ω β p) _⦋0⦌)} {σ₀ : ComposableArrows O 0}
    (x : (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β p) σ₀ :
      SSet.{w}) _⦋0⦌) : ∃ C, (toFullFibre P σ₀).app _ C = x := by
  obtain ⟨v, hv⟩ := exists_toFibre_eq (⟨x.1.1, x.2⟩ : (tupleFibre ω β p σ₀) _⦋0⦌)
  have h : (toFamily ω β p σ₀).app _ v = x.1.1 := congrArg Subtype.val hv
  exact ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2
    (h ▸ (vertex_mem_fullSubcomplex_iff _).1 x.1.2 : (toFamily ω β p σ₀).app _ v ∈ P)⟩,
      Subtype.ext (Subtype.ext h)⟩

/-- Sections whose value at the module is a crystal on bundles with a root and a tuple. -/
theorem toParts_modulePosition {Y : HeckeActionOperad.{u + 1}}
    {v : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) _⦋0⦌}
    {N : (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : (valueAt _ _ _ _ (ModuleOperation.modulePosition Y)).app _ v =
      (moduleSections hG Y).app _ N) :
    Sections.toParts (globalOperations χ hχ) (ComposableArrows.mk₀ Y)
      (ModuleOperation.modulePosition Y) ≫ sectionValue v =
        operationMap hG (startFunctor L (identityOperation Y)) ≫ Prestack.sectionMap _ N := by
  rw [← sectionValue_moduleSections, ← h]
  exact (sectionValue_restriction _ rfl v).symm

/-- The value at the module of a crystal alone. -/
theorem toParts_tupleSections
    (N : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌) :
    Sections.toParts (globalOperations χ hχ) (ComposableArrows.mk₀ (moduleObject.{u + 1} s))
      (ModuleOperation.modulePosition (moduleObject.{u + 1} s)) ≫
        sectionValue ((tupleSections hG s).app _ N) =
        operationMap hG (startFunctor L (identityOperation (moduleObject.{u + 1} s))) ≫
          Prestack.sectionMap _ N :=
  toParts_modulePosition hG (Y := moduleObject.{u + 1} s) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (tupleSections_moduleValue hG (m := s)) (op ⦋0⦌)) N)

/-- The colours of sections with given restriction to the colours. -/
theorem keepColours_toFamily {a₀ : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideColour.{u} s))) _⦋0⦌}
    {C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (h : (colourRestriction χ hχ (besideColour.{u} s)).app _ a₀ = C.1) :
    (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ a₀) =
      ((toFullFibre _ _).app _ C).1.1 := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toFamily_colourRestriction (χ := χ) (hχ := hχ) (besideColour.{u} s)) (op ⦋0⦌)) a₀
  exact h₁.trans (congrArg ((toFamily _ _ _ _).app _) h)

/-- **The universal arrow of an action of a colour** on crystals on bundles with roots. -/
theorem hasProductArrow_of_isAction
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)
    {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) (SSet.const M ≫ crystalsToFibre hG s)
      (SSet.const N ≫ crystalsToFibre hG s)) :
    HasProductArrow (startCentre L _) (firstTuple L e) (lastTuple L e) (chainSheaf hG hv₀)
      (tupleCrystal (k := k) M) (tupleCrystal (k := k) N) := by
  obtain ⟨C, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  obtain ⟨a, g, haC, haM, hg, hcol⟩ := exists_isColoured_crystals hG hA hL
    (SSet.const C : Δ[0] ⟶ _) (SSet.const M : Δ[0] ⟶ _)
  have hcar := h.carries hG hL hA
    ((congrArg (fun c => IsColoured χ hχ c _ g) (SSet.const_comp _ _)).mp hcol)
  have hb : (SSet.const N ≫ crystalsToFibre hG s) ≫ (fibre (globalAutomorphicFamily.proj χ hχ)
      (moduleTuple s)).ι ≫ (globalAutomorphicFamily χ hχ).ι =
        (SSet.const ((tupleSections hG s).app _ (tupleCrystal (k := k) N)) :
          (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ toFamily _ _ _ (moduleTuple s) := by
    rw [Category.assoc, crystalsToFibre_ι, SSet.const_comp, SSet.const_comp]
    rfl
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨v, hv, hvA, hcart, hin, hout⟩ := exists_edge_of_carries hcar (a' := a) hg
    (b' := SSet.const ((tupleSections hG s).app _ (tupleCrystal (k := k) N))) hb l
  have h₁ : (colourRestriction χ hχ (besideColour.{u} s)).app _ (a.app _ l) = C.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app haC (op ⦋0⦌)) l).trans
      (congrArg Subtype.val (InfinityCat.const_app_zero C l))
  have h₂ : (globalHeckeSheaves.keepColours χ hχ).app _ ((toFamily _ _ _ _).app _ (a.app _ l)) =
      ⟨_, v₀, hv₀⟩ := (keepColours_toFamily h₁).trans hc₀
  have h₃ : (valueAt _ _ _ _ (ModuleOperation.modulePosition (besideColour.{u} s))).app _
      (a.app _ l) = (moduleSections hG (besideColour.{u} s)).app _ (tupleCrystal (k := k) M) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app haM (op ⦋0⦌)) l).trans
      (congrArg (fun M => (moduleSections hG (besideColour.{u} s)).app _ (tupleCrystal (k := k) M))
        (InfinityCat.const_app_zero M l))
  have hs := (vertex_mem_fullSubcomplex_iff _).1
    ((globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 ⟨_, hvA⟩).2
  exact hasProductArrow_of_isUniversalGlobalEdge hG hv₀ hv
    (isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hA hU hcart) hs.1 hs.2
    ((hin _).trans (toParts_acting hv₀ h₂)) ((hin _).trans (toParts_modulePosition hG h₃))
    ((hout _).trans ((congrArg (fun y => Sections.toParts (globalOperations χ hχ) _ _ ≫
      sectionValue y) (InfinityCat.const_app_zero _ l)).trans (toParts_tupleSections hG _)))

end SatakeTheory.Tori

end
