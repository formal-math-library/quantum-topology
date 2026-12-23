import Canon.Lemmas.MainEquivalence.Families.Proofs.ColourKernels

/-!
# Isomorphic Hecke colours have isomorphic kernels

The sheaf of a Hecke colour on the chains over its identity depends only on the isomorphism class of
the colour.  So the kernel of a colour on pairs of bundles over a cover is the D-module on chains of
any colour to which it is isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_of_objects`: isomorphic objects of a family, in one
  position, have isomorphic sheaves.
* `SatakeTheory.MainEquivalence.nonempty_labelsSheaf_iso`: the case of colours.
* `SatakeTheory.MainEquivalence.nonempty_iso_colourKernel_of_iso`: the kernels.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Objects

variable {k : Type u} [Field k] [CharZero k] {O D : Type (u + 1)} [Category.{0} O] [Category.{0} D]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O} {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q)
  (hq : IsCoCartesianFibration q) {Y : Prestack k}

section Readings

variable {κ : D ⥤ O} {Φ : D ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)

/-- Isomorphic objects have isomorphic readings. -/
theorem exists_readPositions_iso {d : D} {b : FinPtd.{u + 1}} (hd : Φ.obj d = b)
    {x y : ((truncation 2).obj 𝒳).HomotopyCategory} (hx : (indexFunctor q).obj x = κ.obj d)
    (hy : (indexFunctor q).obj y = κ.obj d) (i : x ≅ y)
    (hi : (indexFunctor q).IsHomLift (𝟙 (κ.obj d)) i.hom) :
    ∃ t : (readPositions hj ι hω hβ hq).obj ⟨d, x, hx⟩ ≅
        (readPositions hj ι hω hβ hq).obj ⟨d, y, hy⟩,
      (valuePositions Y).IsHomLift (𝟙 b) t.hom := by
  let r : (⟨d, x, hx⟩ : BaseChange κ (indexFunctor q)) ≅ ⟨d, y, hy⟩ :=
    { hom := ⟨𝟙 d, i.hom, (κ.map_id d).symm ▸ hi⟩
      inv := ⟨𝟙 d, i.inv, (κ.map_id d).symm ▸ IsHomLift.lift_id_inv _ _ i⟩
      hom_inv_id := BaseChange.Hom.ext (Category.comp_id _) i.hom_inv_id
      inv_hom_id := BaseChange.Hom.ext (Category.comp_id _) i.inv_hom_id }
  refine ⟨(readPositions hj ι hω hβ hq).mapIso r, ?_⟩
  subst hd
  exact Φ.map_id d ▸ isHomLift_of_comp_eq (readPositions_index hj ι hω hβ hq) r.hom

end Readings

include hj hq in
/-- **Isomorphic objects in one position have isomorphic sheaves.** -/
theorem nonempty_iso_of_objects {Y₀ : O} (h₀ : π.obj Y₀ = FinPtd.of 1) {r : Fin (π.obj Y₀).card}
    {g : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
    (hω : g ≫ ω = SSet.const (nerveEquiv.symm (Operation.identity Y₀ r)))
    (hβ : g ≫ β = Prestack.dgPoints.algebra Y) {x y : 𝒳 _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hi : (indexFunctor q).IsHomLift (𝟙 Y₀) i.hom) {M N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ {c}, c ≫ pullback.snd _ _ = g → Prestack.sectionMap _ M = c ≫ (j.app _ x).2.1)
    (hN : ∀ {c}, c ≫ pullback.snd _ _ = g → Prestack.sectionMap _ N = c ≫ (j.app _ y).2.1) :
    Nonempty ((toSheafColours Y).obj (hoObj M) ≅ (toSheafColours Y).obj (hoObj N)) := by
  let κ := (Functor.const O).obj Y₀
  let ι := allPositions (κ ⋙ π)
  have hs : ∀ {b : FinPtd.{u + 1}} (_ : b = FinPtd.of 1) (r r' : Fin b.card), r = r' := by
    rintro _ rfl r r'
    exact Subsingleton.elim (α := Fin 1) r r'
  have key : ∀ {r₁ r₂ : Fin (π.obj Y₀).card} (h₁ : r₁ = r) (h₂ : r₂ = r)
      {m : Operation.identity Y₀ r₁ ⟶ Operation.identity Y₀ r₂} (_ : m.pre = 𝟙 Y₀)
      (_ : m.post = 𝟙 Y₀), m = eqToHom (congrArg (Operation.identity Y₀) h₁) ≫ 𝟙 _ ≫
        eqToHom (congrArg (Operation.identity Y₀) h₂).symm := by
    rintro _ _ rfl rfl m h₁ h₂
    have h : m = 𝟙 _ := Operation.Hom.ext h₁ h₂
    simpa using h
  have e : nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π) =
      SSet.const (nerveEquiv.symm (Operation.identity Y₀ r)) := by
    have h : KeptOperation.toWhole ι ⋙ Operation.along κ π =
        (Functor.const _).obj (Operation.identity Y₀ r) :=
      CategoryTheory.Functor.ext (fun x => congrArg (Operation.identity Y₀) (hs h₀ _ _))
        fun x y f => key (hs h₀ _ _) (hs h₀ _ _) rfl rfl
    rw [h]
    rfl
  have hω' : (snd (nerve (KeptOperation ι)) _ ≫ g) ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hω).trans ((SSet.comp_const _ _).trans
      ((congrArg (_ ≫ ·) e).trans (SSet.comp_const _ _)).symm))
  have hβ' : (snd (nerve (KeptOperation ι)) _ ≫ g) ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hβ)
  have hx := IsHomLift.domain_eq (indexFunctor q) (𝟙 Y₀) i.hom
  have hy := IsHomLift.codomain_eq (indexFunctor q) (𝟙 Y₀) i.hom
  obtain ⟨c, hc, hc'⟩ := exists_readPositions_obj_eq (κ := κ) hj ι hω' hβ' hq (d := Y₀) h₀ r hx
  obtain ⟨d, hd, hd'⟩ := exists_readPositions_obj_eq (κ := κ) hj ι hω' hβ' hq (d := Y₀) h₀ r hy
  obtain ⟨t, ht⟩ := exists_readPositions_iso hj hq ι hω' hβ' (d := Y₀) h₀ hx hy i hi
  have hg {z : (nerve (KeptOperation ι)) _⦋0⦌} :
      lift (SSet.const z) (𝟙 (Prestack.dgPoints Y : SSet.{u + 1})) ≫ snd _ _ ≫ g = g :=
    (lift_snd_assoc _ _ _).trans (Category.id_comp g)
  have e₁ := (hc' (hM (hc.trans hg))).symm
  have e₂ := hd' (hN (hd.trans hg))
  exact nonempty_iso_of_valueColours (eqToIso e₁ ≪≫ t ≪≫ eqToIso e₂)
    ((IsHomLift.comp_eqToHom_lift_iff _ _ _ e₁).2 ((IsHomLift.eqToHom_comp_lift_iff _ _ _ e₂).2 ht))

end Objects

open AlgebraicGeometry ClassicalLanglands LanglandsStatement SatakeTheory.HeckeKernel
  SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberProduct deRhamMap)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding heckeObject)

/-- Inverse images of sheaves. -/
theorem toSheafColours_underlyingPullback {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}
    (f : X ⟶ Y) (N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (toSheafColours X).obj (hoObj ((Prestack.underlyingPullback f).app _ N)) =
      (colourPullback f).obj ((toSheafColours Y).obj (hoObj N)) :=
  rfl

section Colours

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The local points of the chains over the identity of a colour beside a module. -/
def labelsPoints (n s : ℕ) : (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  let i := inv (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (labelsColour.{u} n s)) ≫ pullback.snd _ _
  (labelsSpaceIso hG n s).hom ≫ i

variable {n s : ℕ}

/-- The local points of the chains of a colour lie over its identity. -/
theorem labelsPoints_operation : labelsPoints hG n s ≫ pullback.fst _ _ ≫
      automorphicPoints.toOperation k H X =
    SSet.const (nerveEquiv.symm (Operation.identity (heckeObject n).points (onlyColour n))) := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) pullback.condition.symm))).trans ?_)
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans
    (SSet.comp_const _ _))).trans (SSet.comp_const _ _)

/-- The algebras of the local points of the chains of a colour. -/
theorem labelsPoints_algebra : labelsPoints hG n s ≫ pullback.snd _ _ =
    Prestack.dgPoints.algebra _ := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  have h := (IsIso.inv_comp_eq _).2 (keptPointsAt_base algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (labelsColour.{u} n s)).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_)
  exact fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- The sheaf of a colour is its value at the local points. -/
theorem sectionMap_labelsSheaf_eq_comp {y : CorrespondenceSimplex _ _ (moduleFamilyProj k) (op ⦋0⦌)}
    (hy : y = ⟨_, v₀, hv₀⟩) {c} (hc : c ≫ pullback.snd _ _ = labelsPoints hG n s) :
    Prestack.sectionMap _ (labelsSheaf hG hv₀ s) = c ≫ y.2.1 := by
  subst hy
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour.{u} n s)
  let y₀ : CorrespondenceSimplex _ _ (moduleFamilyProj k) (op ⦋0⦌) := ⟨_, v₀, hv₀⟩
  let i := inv (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (labelsColour.{u} n s)) ≫
      partOfOperation algebraEmbedding (moduleFamilyProj k) (labelsColour n s) y₀ (colourPart n) rfl
  have h : c = (labelsSpaceIso hG n s).hom ≫ i := by
    refine comp_partPoints_ext (eq_colourPart n) (hc.trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
  refine (sectionMap_labelsSheaf hG hv₀ s).trans (Eq.trans ?_ (congrArg (· ≫ v₀) h.symm))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

omit [CharZero k] in
/-- Tuples of one colour. -/
theorem exists_eq_colourChain
    {y : CorrespondenceSimplex (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (pullback.snd (automorphicPoints.toAlgebras k H X)
        (toAnimated k)) (moduleFamilyProj k) (op ⦋0⦌)} (h : y.1 = colourChain.{u} n) :
    ∃ v hv, y = ⟨colourChain.{u} n, v, hv⟩ := by
  obtain ⟨_, v, hv⟩ := y
  subst h
  exact ⟨v, hv, rfl⟩

variable {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve FactorisationOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = q)
  (hq : IsCoCartesianFibration q)
  {v₁ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₁ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₁)

include hj hq in
variable (s) in
/-- **Isomorphic colours have isomorphic sheaves.** -/
theorem nonempty_labelsSheaf_iso {x y : 𝒳 _⦋0⦌} (hx : j.app _ x = ⟨_, v₀, hv₀⟩)
    (hy : j.app _ y = ⟨_, v₁, hv₁⟩) (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hi : (indexFunctor q).IsHomLift (𝟙 (heckeObject n).points) i.hom) :
    Nonempty ((toSheafColours _).obj (hoObj (labelsSheaf hG hv₀ s)) ≅
      (toSheafColours _).obj (hoObj (labelsSheaf hG hv₁ s))) :=
  nonempty_iso_of_objects hj hq rfl (labelsPoints_operation hG) (labelsPoints_algebra hG) i hi
    (sectionMap_labelsSheaf_eq_comp hG hv₀ hx) (sectionMap_labelsSheaf_eq_comp hG hv₁ hy)

omit hj hq in
/-- Isomorphic sheaves of colours give isomorphic sheaves on chains. -/
theorem nonempty_labelsChainSheaf_iso {e : Fin (n + 1) → Fin s}
    (i : (toSheafColours _).obj (hoObj (labelsSheaf hG hv₀ s)) ≅
      (toSheafColours _).obj (hoObj (labelsSheaf hG hv₁ s))) :
    Nonempty ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)) ≅
      (toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₁))) :=
  ⟨eqToIso (toSheafColours_underlyingPullback _ _) ≪≫
    (colourPullback (deRhamMap (labelsChainColour hG e))).mapIso i ≪≫
      eqToIso (toSheafColours_underlyingPullback _ _).symm⟩

end Colours

section Cover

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

  {𝒳' : SSet.{u + 1}} {q' : 𝒳' ⟶ nerve FactorisationOperad.{u + 1}}
  {j' : 𝒳' ⟶ correspondenceFamily
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)}
  (hj' : j' ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = q')
  (hq' : IsCoCartesianFibration q') {c : 𝒳 ⟶ 𝒳'}
  (hc : c ≫ j' = j ≫ globalHeckeSheaves.keepColours χ hχ)

include hj' hq' hc in
/-- **The kernel of a colour up to isomorphism** is the D-module of the colour on the chains of the
pairs. -/
theorem nonempty_iso_colourKernel_of_iso {y : 𝒳' _⦋0⦌} (hy : j'.app _ y = ⟨_, v₀, hv₀⟩)
    (t : (mapHo c).obj A.obj ≅ HomotopyCategory.mk y)
    (ht : (indexFunctor q').IsHomLift (𝟙 (heckeObject n).points) t.hom)
    {hs : ∀ σ τ, deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) (hφ σ)) ≫
      deRhamMap (moveFirst (pairsToBase L) (hφ τ)) =
        deRhamMap (moveFirst (pairsToBase L) (hφ (σ * τ)))}
    {K : ActedSheaf hs} (i : (ActedSheaf.values K).obj ≅
      ((coverAction hp E).component (x := LabelParts.colour n) hj hα hs A).obj)
    (hi : (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom) :
    Nonempty (K.obj ≅ (colourPullback (deRhamMap ((coverLabels L hq d hd).chains
      (isStep_colourAction.{u} id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))) := by
  obtain ⟨A, hA, m, h₁, h₂⟩ := A
  obtain ⟨(x : 𝒳 _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective A
  have hx : j'.app _ (c.app _ x) = (globalHeckeSheaves.keepColours χ hχ).app _ (j.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) x
  have hσ : (j'.app _ (c.app _ x)).1 = colourChain.{u} n := by
    have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hj' (op ⦋0⦌)) (c.app (op ⦋0⦌) x)
    have h₁ := IsHomLift.domain_eq (indexFunctor q') (𝟙 (heckeObject n).points) t.hom
    exact Eq.trans h₀ (ComposableArrows.ext₀ h₁)
  obtain ⟨v₁, hv₁, h⟩ := exists_eq_colourChain hσ
  obtain ⟨e⟩ := nonempty_labelsSheaf_iso hG (n + 1) hv₁ hj' hq' hv₀ h hy t ht
  have h' := hx.symm.trans h
  obtain ⟨e'⟩ := nonempty_iso_colourKernel hG hp E hv₁ hj hα ⟨_, hA, m, h₁, h₂⟩ rfl h' i hi
  obtain ⟨f⟩ := nonempty_labelsChainSheaf_iso hG (e := id) hv₁ hv₀ e
  exact ⟨e' ≪≫ (colourPullback _).mapIso f⟩

end Cover

end SatakeTheory.MainEquivalence
