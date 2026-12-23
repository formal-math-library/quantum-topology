import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DiscRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedCross
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.MatchedRoots
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.InducedFamilies

/-!
# Half-twisted crystals at induced chains on the curve

Let the line `L` of `G` become the line `L'` of `M` times the square of a line `R`, and let the
canonical roots of chains of `M`-bundles on discs and those of the induced chains differ by `R`.
The half-twisted crystal of a crystal on loops of `G` is, at the discs of induced chains with roots
on the curve, that of its restriction to loops of `M`.

## Main results

* `MainEquivalence.exists_matchedRoots`: isomorphisms from the canonical roots.
* `MainEquivalence.nonempty_crystals_iso`: the half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (restrictPointsι elementsPrestack)
open SatakeTheory.LocalHecke (localFibre inputCentre)

namespace MainEquivalence

/-- The maps between two lifts are carried by those of the lifts. -/
theorem comp_of_liftMaps {R C D : Type*} [Category* R] [Category* C] [Category* D] {q : R ⥤ C}
    {K T : D ⥤ R} {e : K ⋙ q ⟶ T ⋙ q} {hq : FactorsUniquely q} {d d' : D} (φ : d ⟶ d')
    {l : LiftMap e d} {l' : LiftMap e d'} (h : (liftMaps e hq).map φ l = l') :
    K.map φ ≫ l'.1 = l.1 ≫ T.map φ := by
  subst h
  exact l.comp_map hq φ

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {P : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H'))}
  (hP₀ : ∀ B, P B → B.operation = discOperation.{u})
  (hP₁ : ∀ {B B'}, (B ⟶ B') → B'.operation = discOperation.{u} → P B → P B')
  (hP₂ : HoldsSmoothLocally (X := chainsOver k H' X discOperation.{u}) fun B => P B.1)
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} (M : RootProduct hH hH' R hP)
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {s : ℕ} (e : Fin 1 → Fin s)
  {Z : ClassicalPrestack k} (A : Z.toBasedCategory ⥤ᵇ (actionFibre L' e).toBasedCategory)
  (hA : ∀ z, hasSpinorCharts π 𝒜 F F' ((curveToDisc hL' hG' e).obj (A.obj z)).1.chain)
  (hAP : ∀ z, P ((curveToDisc hL' hG' e).obj (A.obj z)).1.chain)

/-- The isomorphisms from the canonical root of the chain on discs. -/
abbrev curveRoots : Z.obj ⥤ Type u :=
  spinorFamilyRoots hH' 𝒜 F' hL' (A.comp (curveToDisc hL' hG' e)) fun z => (hA z).1

/-- The canonical roots of the induced chains. -/
abbrev canonicalFamily : Z.toBasedCategory ⥤ᵇ (localFibre hL discOperation).toBasedCategory :=
  (inducedFamily π hH 𝒜 F hasOneLabel_discOperation hL' (A.comp (curveToDisc hL' hG' e))
    fun z => (hA z).2).comp (spinorRoots hH 𝒜 F hasOneLabel_discOperation hL)

/-- The roots of the induced chains. -/
abbrev inducedDiscs : Z.toBasedCategory ⥤ᵇ (localFibre hL discOperation).toBasedCategory :=
  A.comp ((inducedFibre i _).comp (curveToDisc hL hG e))

section Identities

variable {B : ColourChain.{u, u + 1} X (hopfGroup k H')} (hB : hasSpinorCharts π 𝒜 F F' B.chain)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The map of canonical roots of an identity. -/
theorem chartedColourMap_id : chartedColourMap hH' hB hB (𝟙 B) = 𝟙 _ :=
  RootedColourChain.Hom.ext' rfl ((chartedRoot hH' π 𝒜 F F').map_id ⟨B.chain, hB⟩)

omit [ConnectedSpace (PrimeSpectrum H')] in
/-- The map of canonical roots of the induced chains of an identity. -/
theorem inducedRootColourMap_id : inducedRootColourMap hH hB hB (𝟙 B) = 𝟙 _ :=
  RootedColourChain.Hom.ext' rfl ((inducedRoot hH π 𝒜 F F').map_id ⟨B.chain, hB⟩)

end Identities

section Roots

variable {A hA} {z : Z.obj} (r : (curveRoots hH' hL' hG' e A hA).obj z)

/-- An isomorphism from the canonical root, for the disc of the chain. -/
def discRoot : (chartedColour hH' (B := (colourDisc hG' (A.obj z)).colourChain) (hA z)).point ⟶
    (colourDisc hG' (A.obj z)).point :=
  r.1

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- It lies over the identity of the chain. -/
theorem toChain_discRoot : (RootedChainPoint.toChain k H' X).map (discRoot hH' hL' hG' e r) =
    𝟙 (colourDisc hG' (A.obj z)).point.chain :=
  r.2

end Roots

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- It is natural. -/
theorem discRoot_map {x y : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj} (f : x ⟶ y) :
    (chartedColourMap hH' (hA x.1) (hA y.1) (colourDiscMap hG' (A.map f.1)).colourChain).point ≫
        discRoot hH' hL' hG' e y.2 =
      discRoot hH' hL' hG' e x.2 ≫ (colourDiscMap hG' (A.map f.1)).point := by
  have h := comp_of_liftMaps f.1 f.2
  exact h

include hP₀ hP₁ hP₂ M hAP in
/-- **Isomorphisms from the canonical roots of induced chains**: over reduced algebras those from
the canonical roots of the chains on discs give such isomorphisms for the induced chains, naturally
and compatibly with the change of signs. -/
theorem exists_matchedRoots :
    ∃ η : ∀ x : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj, IsReduced (Z.p.obj x.1) →
        ((canonicalFamily hH hL hL' hG' e A hA).obj x.1 ⟶ (inducedDiscs i hL hG e A).obj x.1),
      (∀ x hx, (localFibre hL discOperation).p.map (η x hx) =
        eqToHom (((canonicalFamily hH hL hL' hG' e A hA).w_obj x.1).trans
          ((inducedDiscs i hL hG e A).w_obj x.1).symm)) ∧
      (∀ {x y : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj} (hx hy) (f : x ⟶ y),
        (canonicalFamily hH hL hL' hG' e A hA).map f.1 ≫ η y hy =
          η x hx ≫ (inducedDiscs i hL hG e A).map f.1) ∧
      ∀ {z} (hz : IsReduced (Z.p.obj z)) (r r' : (curveRoots hH' hL' hG' e A hA).obj z),
        r'.1 = r.1 ≫ ((inputCentre hL' (ρ := discOperation.{u}) (a := (0 : Fin 1)) rfl).1.app
          ((curveToDisc hL' hG' e).obj (A.obj z))).1 →
        η ⟨z, r'⟩ hz = η ⟨z, r⟩ hz ≫ (inputCentre hL (ρ := discOperation.{u}) (a := (0 : Fin 1))
          rfl).1.app ((inducedDiscs i hL hG e A).obj z) := by
  have hρ : (FactorisationOperation.colour discOperation.{u}).isHecke = true := rfl
  refine (exists_inducedCross i (ρ := discOperation.{u}) hρ hP₀ hP₁ hP₂ M hχ hχ').elim
    fun Y hY => ?_
  have hR {z : Z.obj} (hz : IsReduced (Z.p.obj z)) :
      IsReduced (colourDisc hG' (A.obj z)).colourChain.chain.algebra :=
    (congrArg (fun R : CommAlgCat.{u} k => IsReduced R)
      ((A.comp (curveToDisc hL' hG' e)).w_obj z)).mpr hz
  have hc (z : Z.obj) := (card_points_actionFibre (A.obj z)).le
  let w (x : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj) :=
    rootedCross hH' hG' (hA x.1) (discRoot hH' hL' hG' e x.2) (toChain_discRoot hH' hL' hG' e x.2)
  have hw (x : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj)
      (hx : IsReduced (Z.p.obj x.1)) :=
    isHomLift_induced (hχ := hχ) i _ (hY.1 (hAP x.1) (hc x.1) (hR hx) (w x))
      (isHomLift_rootedCross hH' hG' (hA x.1) _ (toChain_discRoot hH' hL' hG' e x.2))
  have hζ (x : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj)
      (hx : IsReduced (Z.p.obj x.1)) := (existsUnique_discRoot i hG (hw x hx)).exists
  choose ζ hζ hζ' using hζ
  have hη (x) (hx) := isHomLift_discRoot_point (hζ x hx)
  let η (x : (elementsPrestack Z (curveRoots hH' hL' hG' e A hA)).obj)
      (hx : IsReduced (Z.p.obj x.1)) : (canonicalFamily hH hL hL' hG' e A hA).obj x.1 ⟶
        (inducedDiscs i hL hG e A).obj x.1 := fibreMap hL (ζ x hx).point (hη x hx)
  refine ⟨η, fun x hx => map_fibreMap hL (a := (canonicalFamily hH hL hL' hG' e A hA).obj x.1)
    (b := (inducedDiscs i hL hG e A).obj x.1) (ζ x hx).point (hη x hx) _,
      fun {x y} hx hy f => ?_, fun {z} hz r r' h => ?_⟩
  · have h₁ := hY.2 (A.map f.1).1 (colourDiscMap hG' (A.map f.1)).colourChain (hAP x.1) (hAP y.1)
      (hc x.1) (hc y.1) (hR hx) (hR hy) (w x) (w y) (rootedCross_naturality hH' hG' (hA x.1)
        (hA y.1) _ (toChain_discRoot hH' hL' hG' e x.2) _ (toChain_discRoot hH' hL' hG' e y.2)
          (A.map f.1) (discRoot_map hH' hL' hG' e A hA f))
    have h₂ := discRoot_naturality i (A.map f.1) h₁ (hw x hx) (hζ x hx) (hζ' x hx) (hζ y hy)
      (hζ' y hy)
    exact Functor.Fiber.hom_ext (congrArg RootedColourChain.Hom.point h₂)
  · have h₁ := hY.2 (startNeg (A.obj z).1) (𝟙 (colourDisc hG' (A.obj z)).colourChain) (hAP z)
      (hAP z) (hc z) (hc z) (hR hz) (hR hz) (w ⟨z, r'⟩) (w ⟨z, r⟩) (by
        rw [chartedColourMap_id, RootedCrossChain.postcomp_id]
        exact rootedCross_neg hH' hG' (hA z) _ (toChain_discRoot hH' hL' hG' e r)
          (toChain_discRoot hH' hL' hG' e r') h)
    rw [inducedRootColourMap_id, RootedCrossChain.postcomp_id] at h₁
    have h₂ := discRoot_neg i h₁ (hζ ⟨z, r⟩ hz) (hζ' ⟨z, r⟩ hz) (hζ ⟨z, r'⟩ hz) (hζ' ⟨z, r'⟩ hz)
    exact Functor.Fiber.hom_ext (congrArg RootedColourChain.Hom.point h₂)

variable {I : Type} [Nonempty I] (c : I → ChainNode discOperation.{u})

include hP₀ hP₁ hP₂ M hAP in
/-- **The half-twisted crystal at the discs of a family of induced chains** is that of the
restriction to loops of `M`. -/
theorem nonempty_inducedDiscs_iso :
    Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL c ⋙
        crystalPullback (inducedDiscs i hL hG e A) ≅
      (crystalPullback (T' := loopPrestack k H' I) (T := loopPrestack k H I)
          (LoopChain.induce π I) ⋙
        rootedCrystals hH' 𝒜 F' hasOneLabel_discOperation hL' c) ⋙
          crystalPullback (A.comp (curveToDisc hL' hG' e))) := by
  have hA := fun z => hP _ (hAP z)
  obtain ⟨l⟩ := nonempty_inducedFamily_hom π hH hH' 𝒜 F F' hasOneLabel_discOperation hL' c
    (A.comp (curveToDisc hL' hG' e)) (fun z => (hA z).1) fun z => (hA z).2
  refine (exists_matchedRoots hH hH' i hP₀ hP₁ hP₂ M hL hL' hG hG' e A hA hAP).elim fun η h => ?_
  exact nonempty_rootedCrystals_iso_of_roots hH hH' π 𝒜 F F' hasOneLabel_discOperation
    (a := (0 : Fin 1)) rfl rfl hL hL' c (inducedDiscs i hL hG e A)
    (A.comp (curveToDisc hL' hG' e)) (fun z => (hA z).1)
    (inducedFamily π hH 𝒜 F hasOneLabel_discOperation hL' (A.comp (curveToDisc hL' hG' e))
      fun z => (hA z).2) η h.1 h.2.1 h.2.2 l

omit A in
include hP₀ hP₁ hP₂ M in
/-- **The half-twisted crystal at the discs of induced chains** with roots on the curve is that of
the restriction to loops of `M`. -/
theorem nonempty_crystals_iso :
    Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_discOperation hL c ⋙
        crystalPullback ((inducedFibre i _).comp (curveToDisc hL hG e)) ≅
      (crystalPullback (T' := loopPrestack k H' I) (T := loopPrestack k H I)
          (LoopChain.induce π I) ⋙
        rootedCrystals hH' 𝒜 F' hasOneLabel_discOperation hL' c) ⋙
          crystalPullback (curveToDisc hL' hG' e)) := by
  let Q : ObjectProperty (actionFibre L' e).obj := fun a =>
    P ((curveToDisc hL' hG' e).obj a).1.chain
  have hQ : ∀ {a b : (actionFibre L' e).obj}, (a ⟶ b) → Q a → Q b := fun {_ b} f h =>
    hP₁ ((curveToDisc hL' hG' e).map f).1.chain ((curveToDisc hL' hG' e).obj b).2 h
  have hQ₂ : HoldsSmoothLocally Q :=
    holdsSmoothLocally_inverseImage (W := chainsOver k H' X discOperation) (P := fun B => P B.1)
      (fun {_ b} f => hP₁ f.1 b.2) hP₂
      ((curveToDisc hL' hG' e).comp (forgetRoots (exists_isHomLift_of_leftFibrations hL')
        (existsUnique_factor_of_leftFibrations hL') chainBase_exists_lift
          chainBase_existsUnique_factor _))
  let ι := restrictPointsι (actionFibre L' e) Q hQ
  have hE : (crystalPullback ι).IsEquivalence := by
    have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
    exact InfinityCat.isEquivalence_hoFunctor_map
      (isEquivalence_dmodPullback_restrictPointsι hQ hQ₂)
  obtain ⟨j⟩ := nonempty_inducedDiscs_iso hH hH' i hP₀ hP₁ hP₂ M hL hL' hG hG' e ι
    (fun z => z.2) c
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful (crystalPullback ι)).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (crystalPullback_comp ι _).symm)
      ≪≫ j ≪≫ Functor.isoWhiskerLeft _ (eqToIso (crystalPullback_comp ι _)) ≪≫
        (Functor.associator _ _ _).symm)⟩

end MainEquivalence
