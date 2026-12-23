import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.PositionValues
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadChains
import Canon.Lemmas.MainEquivalence.Families.TransportedImages
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow

/-!
# The kernel of a Hecke colour on pairs of bundles over a cover

Pairs of bundles over a cover with labelled points that agree off these points are points at which a
Hecke colour with these labels is read.  Its reading is the D-module of the colour on the chains of
these pairs.

## Main results

* `SatakeTheory.MainEquivalence.FamilyImages.exists_chainPoints_at`: points of images of a family of
  objects over one operation.
* `SatakeTheory.MainEquivalence.comp_eq_labelsValue`: the values at a colour.
* `SatakeTheory.MainEquivalence.exists_iso_colourPart`: the reading of a colour.
* `SatakeTheory.MainEquivalence.nonempty_iso_colourKernel`: the sheaf of this reading.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Hecke (fibreSpaceIso)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps to the identity of an operator. -/
theorem operation_comp_eqToHom {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    {ρ : Operation π} {Y : O} {m : Y ⟶ Y} (hm : m = 𝟙 Y) {r : Fin (π.obj Y).card}
    {t : ρ ⟶ ⟨Y, Y, m, r⟩} {f : ρ ⟶ ⟨Y, Y, 𝟙 Y, r⟩} (h₁ : t.pre = f.pre) (h₂ : t.post = f.post) :
    t ≫ eqToHom (congrArg (fun m => (⟨Y, Y, m, r⟩ : Operation π)) hm) = f := by
  subst hm
  exact (Category.comp_id _).trans (Operation.Hom.ext h₁ h₂)

/-- Sheaves are isomorphic if their values are. -/
theorem nonempty_iso_of_valueColours {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {M N : sheafColours Y} (i : ((valueColours Y).obj M).1 ≅ ((valueColours Y).obj N).1)
    (hi : (valuePositions Y).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom) : Nonempty (M ≅ N) :=
  let i' : (valueColours Y).obj M ≅ (valueColours Y).obj N :=
    { hom := ⟨i.hom, hi⟩
      inv := ⟨i.inv, IsHomLift.lift_id_inv _ _ i⟩
      hom_inv_id := Subtype.ext i.hom_inv_id
      inv_hom_id := Subtype.ext i.inv_hom_id }
  ⟨(valueColours Y).preimageIso i'⟩

section Images

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {I O : Type (u + 1)}
  [Category.{0} I] [Category.{0} O] {C : Type (u + 1)} [Category.{u} C] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {ρ : Operation π} {Γ : I ⥤ Operation π}
  {t : (Functor.const I).obj ρ ⟶ Γ}
  {K : P.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  (E : FamilyImages p P.p (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) t)
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hK : (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ p =
    Functor.prod' ((Functor.const _).obj ρ) P.p)

/-- **The points of images over one operation** are those of transport. -/
theorem FamilyImages.exists_chainPoints_at {i : I} {σ : Operation π} (hσ : Γ.obj i = σ) {f : ρ ⟶ σ}
    (hf : t.app i ≫ eqToHom hσ = f) :
    ∃ F : P.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory,
      lift (SSet.const (nerveEquiv.symm i)) (𝟙 _) ≫ chainPoints hc (E.functor_comp hp hK) =
        Prestack.dgPointsMap (deRhamMap F) ≫ (fibreSpaceIso hlift hfac hc hW σ).hom ≫
          pullback.snd _ _ ∧
      Nonempty (K.comp (operationTransport p hlift hfac f) ⟶ F) := by
  subst hσ
  obtain rfl : t.app i = f := (Category.comp_id _).symm.trans hf
  exact ⟨_, chainPoints_at hlift hfac hc hW _ i, E.nonempty_transport_hom hlift hfac hp hK i⟩

end Images

open AlgebraicGeometry ClassicalLanglands LanglandsStatement SatakeTheory.HeckeKernel
  SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberProduct)
open LanglandsStatement.HeckeActionOperad (toFinPtd algebraEmbedding)

section Colours

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {n s : ℕ} {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The values at a colour** of tuples of sheaves that contain it. -/
theorem comp_eq_labelsValue {y : CorrespondenceSimplex (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k) (op ⦋0⦌)}
    (hy : (globalHeckeSheaves.keepColours χ hχ).app _ y = ⟨_, v₀, hv₀⟩) {Z : SSet.{u + 1}}
    {c : Z ⟶ partPoints (globalOperations χ hχ) y.1}
    {f : Z ⟶ operationPoints (globalOperations χ hχ) (labelsColour.{u} n s).whole}
    (h : c ≫ pullback.snd _ _ = f ≫ pullback.snd _ _) :
    c ≫ y.2.1 = f ≫ labelsValue χ hχ hv₀ s := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  refine (comp_eq_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (labelsColour n s)
    ⟨_, v₀, hv₀⟩ (colourPart n) rfl (fun _ _ e => colourOperation_whole_injective e)
    (eq_colourPart n) y (𝟙 _)
    (hy.trans (ConcreteCategory.congr_hom ((correspondenceFamily _ _ _).map_id (op ⦋0⦌)) _).symm) c
      ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) pullback.condition.symm).trans
          ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))))).trans
    (congrArg (· ≫ _) ?_)
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (pullback.lift_snd _ _ _).trans h

end Colours

section Cover

open SSet.Truncated (HomotopyCategory)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)
  (A : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
    permuteBeside.{u + 1} σ⁻¹)

omit [CharZero k] in
/-- The points of the pairs at the colour. -/
theorem exists_points_colour :
    ∃ F : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).toBasedCategory ⥤ᵇ
        (labelsFibre hG n (n + 1)).toBasedCategory,
      lift (SSet.const (nerveEquiv.symm ⟨(⟨1⟩, LabelParts.colour n), (⟨1⟩, LabelParts.colour n),
          𝟙 _, (0 : Fin 1)⟩)) (𝟙 _) ≫ (coverAction hp E).points =
        Prestack.dgPointsMap (deRhamMap F) ≫ (labelsSpaceIso hG n (n + 1)).hom ≫
          pullback.snd _ _ ∧
      Nonempty (((coverLabels L hq d hd).chains (isStep_colourAction.{u} id)).comp
        (labelsChainColour hG id) ⟶ F) := by
  let ι := partPositions (Ends.arrow (colourAction.{u + 1} n id)) toFinPtd
  let T := PartTuple.toWhole (Ends.arrow (colourAction.{u + 1} n id) ⋙ toFinPtd)
  let M := KeptOperation.toWhole (Deck.actedPositions (partsAction n) ι
    (coverAction hp E).act_positions) ⋙
      Operation.along ((𝟭 _).prod T) (Deck.functor (labelsAction n) ⋙ toFinPtd)
  let i := M.obj ⟨(⟨1⟩, LabelParts.colour n), (⟨1⟩, LabelParts.colour n), 𝟙 _, (0 : Fin 1)⟩
  have hm : (Deck.functor (labelsAction.{u + 1} n)).map i.hom = 𝟙 (besideLabels.{u} n (n + 1)) :=
    (Deck.functor (labelsAction.{u + 1} n)).map_id _
  have hσ : (Operation.along (Deck.functor (labelsAction.{u + 1} n)) toFinPtd).obj i =
      (labelsColour.{u} n (n + 1)).whole :=
    congrArg (fun m => (⟨besideLabels.{u} n (n + 1), besideLabels.{u} n (n + 1), m,
      colourPosition.{u} n (n + 1)⟩ : Operation toFinPtd)) hm
  have hf : (Deck.wholeCone (labelsAction n) Ends.isInitial Ends.isTerminal
      positionMap_labelsAction).app i ≫ eqToHom hσ = toColourPart.{u} id := by
    refine operation_comp_eqToHom hm ?_ ?_
    · have h : ((labelsAction.{u + 1} n).act 1).app ⟨0⟩ ≫
          (Ends.arrow (colourAction n id)).map (Ends.isInitial.to ⟨0⟩) = 𝟙 _ := by
        rw [(labelsAction n).act_one]
        exact Category.id_comp _
      exact h
    · have h : ((labelsAction.{u + 1} n).act 1⁻¹).app ⟨0⟩ ≫
          (Ends.arrow (colourAction n id)).map (Ends.isTerminal.from ⟨0⟩) = colourAction n id := by
        rw [inv_one, (labelsAction n).act_one]
        exact Category.id_comp _
      exact h
  obtain ⟨F, hF, hF'⟩ := E.acted.exists_chainPoints_at (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) (K := ((coverLabels L hq d hd).chains
      (isStep_colourAction.{u} id)).comp (chainInclusion hG _)) hp
        (coverChains χ hχ hq d hd hb hφ hz).chain_comp (i := i) hσ hf
  refine ⟨F, Eq.trans ?_ hF, hF'⟩
  have h : SSet.const (nerveEquiv.symm ⟨(⟨1⟩, LabelParts.colour n), (⟨1⟩, LabelParts.colour n),
      𝟙 _, (0 : Fin 1)⟩) ≫ nerveMap M = SSet.const (X := (Prestack.dgPoints (fiberProduct φ
        (pairsToBase (p := p) (v := v) L)).deRham : SSet.{u + 1})) (nerveEquiv.symm i) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  exact (lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun f => lift f (𝟙 _) ≫ _) h)

/-- **The colour is read as its kernel** on the pairs. -/
theorem exists_iso_colourPart {x : 𝒳 _⦋0⦌} (hx : HomotopyCategory.mk x = A.obj)
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ (j.app _ x) = ⟨_, v₀, hv₀⟩) :
    ∃ t : ((coverAction hp E).read hj hα).obj (Deck.ActedOver.lift (h := partsAction n)
          (e := LabelParts.colour n) A).obj ≅
        ((valueColours _).obj ((colourPullback (deRhamMap ((coverLabels L hq d hd).chains
          (isStep_colourAction.{u} id)))).obj ((toSheafColours _).obj
            (hoObj (labelsChainSheaf hG id hv₀))))).1,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) t.hom := by
  obtain ⟨A, hA, m, h₁, h₂⟩ := A
  subst hx
  obtain ⟨F, hF, ⟨κ⟩⟩ := exists_points_colour hG hp E
  obtain ⟨c, hc₁, hc₂⟩ := exists_readPositions_obj_eq hj (Deck.actedPositions (partsAction n)
    (partPositions (Ends.arrow (colourAction n id)) toFinPtd) (coverAction hp E).act_positions)
      (coverAction hp E).points_operation (coverAction hp E).points_base hα
        (d := (⟨1⟩, LabelParts.colour n)) rfl (0 : Fin 1) hA
  have e₁ := comp_eq_labelsValue hv₀ hc (s := n + 1) (c := c)
    (f := Prestack.dgPointsMap (deRhamMap F) ≫ (labelsSpaceIso hG n (n + 1)).hom)
      (hc₁.trans (hF.trans (Category.assoc _ _ _).symm))
  have e₂ := hc₂ (N := (Prestack.underlyingPullback (deRhamMap F)).app _
    (labelsSheaf hG hv₀ (n + 1))) ((HeckeAction.sectionMap_underlyingPullback _ _).trans
      ((congrArg (_ ≫ ·) (sectionMap_labelsSheaf hG hv₀ _)).trans
        ((Category.assoc _ _ _).symm.trans e₁.symm)))
  obtain ⟨i⟩ := nonempty_colourPullback_iso κ
  let C := (coverLabels L hq d hd).chains (isStep_colourAction.{u} id)
  let N := (toSheafColours _).obj (hoObj (labelsSheaf hG hv₀ (n + 1)))
  have e₃ : (Prestack.underlyingPullback (deRhamMap (C.comp (labelsChainColour hG id)))).app _
      (labelsSheaf hG hv₀ (n + 1)) =
        (Prestack.underlyingPullback (deRhamMap C)).app _ (labelsChainSheaf hG id hv₀) := by
    rw [← deRhamMap_comp_eq, Prestack.underlyingPullback_comp]
    rfl
  have e₄ : (colourPullback (deRhamMap (C.comp (labelsChainColour hG id)))).obj N =
      (colourPullback (deRhamMap C)).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀))) :=
    congrArg (fun V => (toSheafColours _).obj (hoObj V)) e₃
  let t := (valueColours _).mapIso ((i.app N).symm ≪≫ eqToIso e₄)
  exact ⟨eqToIso e₂ ≪≫ Functor.Fiber.fiberInclusion.mapIso t,
    (IsHomLift.comp_eqToHom_lift_iff (valuePositions _) (𝟙 (FinPtd.of.{u + 1} 1)) t.hom.1 e₂).2
      t.hom.2⟩

/-- **The kernel of the colour** is its D-module on the chains of the pairs. -/
theorem nonempty_iso_colourKernel {x : 𝒳 _⦋0⦌} (hx : HomotopyCategory.mk x = A.obj)
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ (j.app _ x) = ⟨_, v₀, hv₀⟩)
    {hs : ∀ σ τ, deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) (hφ σ)) ≫
      deRhamMap (moveFirst (pairsToBase L) (hφ τ)) =
        deRhamMap (moveFirst (pairsToBase L) (hφ (σ * τ)))}
    {K : ActedSheaf hs} (i : (ActedSheaf.values K).obj ≅
      ((coverAction hp E).component (x := LabelParts.colour n) hj hα hs A).obj)
    (hi : (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom) :
    Nonempty (K.obj ≅ (colourPullback (deRhamMap ((coverLabels L hq d hd).chains
      (isStep_colourAction.{u} id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))) := by
  obtain ⟨t, ht⟩ := exists_iso_colourPart hG hp E hv₀ hj hα A hx hc
  exact nonempty_iso_of_valueColours (i ≪≫ t) (Category.comp_id (𝟙 (FinPtd.of.{u + 1} 1)) ▸
    isHomLift_comp hi ht)

end Cover

end SatakeTheory.MainEquivalence
