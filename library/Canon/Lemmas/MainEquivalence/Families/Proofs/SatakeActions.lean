import Canon.Lemmas.MainEquivalence.Families.Proofs.LabelledActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PulledCrystals

/-!
# Modules with permuted labels over a Satake map

Let permutations of the labels act on a module over the source of a Satake map.  The module is read
as a half-twisted crystal on bundles with points, with an action.  The same crystal is read at the
position of the module in the automorphic family.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ModuleSlots.exists_iso_tuple_map`: maps of families keep readings.
* `SatakeTheory.MainEquivalence.satakeSheaf`: the sheaf of a module over a Satake map.
* `SatakeTheory.MainEquivalence.exists_iso_satakeSheaf`: its reading in the automorphic family.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {O D : Type (u + 1)} [Category.{0} O] [Category.{0} D]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {𝒳 𝒳' : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O} {q' : 𝒳' ⟶ nerve O}
  {j : 𝒳' ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q') {g : 𝒳 ⟶ 𝒳'}
  (hg : g ≫ q' = q) {Y : Prestack k} {κ : D ⥤ O} {Φ : D ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')

/-- Readings of a family along a map to another one. -/
theorem mapObjects_readPositions : mapObjects κ hg ⋙ readPositions hj ι hω hβ hq' =
    readPositions ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hj).trans hg)) ι hω hβ hq := by
  refine (congrArg (· ⋙ mapHo _) (mapObjects_comp_baseChangeHo κ hg hq hq')).trans ?_
  refine congrArg (baseChangeHo κ hq ⋙ ·) ((mapHo_comp _ _).symm.trans (congrArg mapHo ?_))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (pullback.lift_snd _ _ _)).trans
      (Category.assoc _ _ _))

end

namespace ModuleSlots

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {𝒳 𝒳' : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {α' : 𝒳' ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳' ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α') {g : 𝒳 ⟶ 𝒳'}
  (hg : g ≫ α' = α) (hα : IsCoCartesianFibration α) (hα' : IsCoCartesianFibration α') {m : ℕ}
  (d : Permuted.{u} m) (Y : Deck.ActedOver (indexFunctor α) fun σ => (d.move σ).hom.1)
  {Y' : Deck.ActedOver (indexFunctor α') fun σ => (d.move σ).hom.1}
  {b : (mapHo g).obj Y.obj ≅ Y'.obj}
  (hb : (indexFunctor α').IsHomLift (𝟙 d.obj.operator) b.hom)
  (hb' : ∀ σ, (mapHo g).map (Y.move σ).hom ≫ b.hom = b.hom ≫ (Y'.move σ).hom)

include hb hb' in
/-- **The module in another family**, with its action. -/
theorem exists_iso_tuple_map :
    ∃ i : (tuple (j := g ≫ j) ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hj).trans hg))
        hα d Y).obj ≅ (tuple hj hα' d Y').obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (tuple (j := g ≫ j) ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hj).trans hg))
          hα d Y).IsEquivariant (tuple hj hα' d Y') i.hom := by
  let M := d.lift (indexFunctor α) (κ := forget (Fin m)) (fun _ => rfl) Y.obj_eq Y.move
    Y.isHomLift_move Y.move_mul
  have hj₀ : (g ≫ j) ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hj).trans hg)
  have e : read m hj₀ hα = mapObjects (forget (Fin m)) hg ⋙ read m hj hα' :=
    (mapObjects_readPositions hj hg (position.{u} (Fin m)) (a := (labels m).points χ hχ)
      (chainPoints_operation _ _) (chainPoints_algebra _ _) hα hα').symm
  have h₁ := M.isEquivariant_eqToHom_map (t := mapObjects (forget (Fin m)) hg)
    (O := fun σ : Equiv.Perm (Fin m) => moveBase (κ := forget (Fin m)) (κ' := forget (Fin m))
      (indexFunctor α') (relabel σ) rfl) (hO := fun _ _ => moveBase_comp (indexFunctor α') rfl)
    (fun _ => rfl) (r := read m hj hα') (fun σ => relabel_read hj hα' σ)
    (hQ := fun σ τ => pullValues_comp (permutePoints_comp L σ τ))
    (p := read m hj₀ hα) (fun σ => relabel_read hj₀ hα σ) e
  let M' := d.lift (indexFunctor α') (κ := forget (Fin m)) (fun _ => rfl) Y'.obj_eq Y'.move
    Y'.isHomLift_move Y'.move_mul
  let θ : (mapObjects (forget (Fin m)) hg).obj M.obj ≅ M'.obj :=
    ⟨⟨𝟙 _, b.hom, hb⟩, ⟨𝟙 _, b.inv, IsHomLift.lift_id_inv _ d.obj.operator b⟩,
      BaseChange.Hom.ext (Category.comp_id _) b.hom_inv_id,
      BaseChange.Hom.ext (Category.comp_id _) b.inv_hom_id⟩
  have h₂ : (M.map (mapObjects (forget (Fin m)) hg)
      (hQ := fun _ _ => moveBase_comp (indexFunctor α') rfl) fun _ => rfl).IsEquivariant M'
        θ.hom := fun σ => by
    let t := mapObjects (forget (Fin m)) hg
    have h := (congrArg (t.map (M.move σ).hom ≫ ·) (eqToHom_refl _ rfl)).trans
      (Category.comp_id _)
    refine (congrArg (· ≫ _) h).trans ?_
    exact BaseChange.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (hb' σ)
  have h₃ := h₁.comp (h₂.map (read m hj hα') (fun σ => relabel_read hj hα' σ)
    (hQ := fun σ τ => pullValues_comp (permutePoints_comp L σ τ)))
  have hε := Functor.congr_obj e M.obj
  have h₄ : (valuePositions (rootedTuples L m).deRham).IsHomLift (𝟙 (FinPtd.of 1))
      ((read m hj hα').map θ.hom) := by
    have h : (read m hj hα' ⋙ valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) θ.hom := by
      have e := readPositions_index hj (position.{u} (Fin m)) (a := (labels m).points χ hχ)
        (chainPoints_operation _ _) (chainPoints_algebra _ _) hα'
      exact e ▸ IsHomLift.map (BaseChange.toBase _ _ ⋙ (Functor.const _).obj (FinPtd.of 1)) θ.hom
    exact isHomLift_map_of_comp (read m hj hα') (valuePositions _) _ θ.hom
  exact ⟨eqToIso hε ≪≫ (read m hj hα').mapIso θ,
    @IsHomLift.comp_eqToHom_lift _ _ _ _ (valuePositions _) _ _ _ _ _ _ h₄ _ hε, h₃⟩

end ModuleSlots

section Family

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {hH : HopfAlgebra.IsReductive k H} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} {hq : IsCoCartesianFibration q}
  {F : Q ⟶ globalHeckeSheaves χ hχ} {hF : F ≫ globalProjection χ hχ = q}
  {hu : ∀ e, IsCoCartesianEdge q e → IsUniversalGlobalEdge χ hχ (F.app _ e)}
  {c : ∀ n, (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))}
  {hc : ∀ n, c n ≫ (fibre _ _).ι ≫ F = (halfTwistedProd L _).ι ≫ tupleSections hG n ≫
    toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n)}
  {he : ∀ n, IsEquivalence (c n)} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {T : BundleRead (prodSpaces X (squareRootGerbe L)) (indexFunctor q)
    (fun n => homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj) (crystalsAtStart L)}
  (hT : T = familyRead hH hG hq hF hu hc he hm) {n : ℕ}
  (Y : Deck.ActedOver (indexFunctor q) fun σ : Equiv.Perm (Fin n) =>
    (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1)
  {N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))} (j : Y.obj ≅ (T.module n).obj N)
  (hj : (indexFunctor q).IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)

include hT in
private theorem exists_iso_of_eq_familyRead :
    ∃ i : (ModuleSlots.tuple hF hq (ModuleSlots.alone n) Y).obj ≅
        (ActedSheaf.values (hs := ModuleSlots.permutePoints_comp (m := n) L)
          (T.actedSheaf (G := prodSpaces X (squareRootGerbe L)) (MonoidHom.id _) Y j hj)).obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ModuleSlots.tuple hF hq (ModuleSlots.alone n) Y).IsEquivariant
          (ActedSheaf.values (hs := ModuleSlots.permutePoints_comp (m := n) L)
            (T.actedSheaf (G := prodSpaces X (squareRootGerbe L)) (MonoidHom.id _) Y j hj))
              i.hom := by
  subst hT
  exact exists_iso_labelledSheaf hH hG hq hF hu hc he hm Y j hj

end Family

section Satake

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k)) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {n : ℕ}
  (Y : Deck.ActedOver (indexFunctor (satakeFamily.proj hχ S)) fun σ : Equiv.Perm (Fin n) =>
    (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1)
  {N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))}
  (j : Y.obj ≅ ((satakeRead hH hm hS).module n).obj N)
  (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)

/-- **A module with permuted labels over the source of a Satake map**, as a sheaf. -/
@[reducible] def satakeSheaf : ActedSheaf (ModuleSlots.permutePoints_comp (m := n) L) :=
  (satakeRead hH hm hS).actedSheaf (G := prodSpaces X (squareRootGerbe L)) (MonoidHom.id _) Y j hj

variable {B : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
    fun σ : Equiv.Perm (Fin n) => (CommonSlots.changeLabels.{u} ⇑σ⁻¹).1}
  {b : (mapHo (pullback.fst _ S)).obj Y.obj ≅ B.obj}
  (hb : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
    (𝟙 (moduleObject.{u + 1} n)) b.hom)
  (hb' : ∀ σ, (mapHo (pullback.fst _ S)).map (Y.move σ).hom ≫ b.hom = b.hom ≫ (B.move σ).hom)

include hb hb' in
/-- **It is the module in the automorphic family.** -/
theorem exists_iso_satakeSheaf :
    ∃ i : (ActedSheaf.values (satakeSheaf hH hm hS Y j hj)).obj ≅
        (ModuleSlots.tuple (j := (globalAutomorphicFamily χ hχ).ι) rfl hα (ModuleSlots.alone n)
          B).obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values (satakeSheaf hH hm hS Y j hj)).IsEquivariant
          (ModuleSlots.tuple (j := (globalAutomorphicFamily χ hχ).ι) rfl hα (ModuleSlots.alone n)
            B) i.hom := by
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG (leftFibrations_chains hH).1
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  have e : ∃ (hu : _) (c : _) (hc : _) (he : _), satakeRead hH hm hS = familyRead hH hG hq
      (F := pullback.fst _ S ≫ (globalAutomorphicFamily χ hχ).ι) rfl hu (c := c) hc he hm := by
    unfold satakeRead
    exact ⟨_, _, _, _, rfl⟩
  obtain ⟨hu, c, hc, he, hT⟩ := e
  obtain ⟨i, hi, hi'⟩ := exists_iso_of_eq_familyRead hT Y j hj
  obtain ⟨i', h₁, h₂⟩ := ModuleSlots.exists_iso_tuple_map (j := (globalAutomorphicFamily χ hχ).ι)
    rfl (g := pullback.fst _ S) rfl hq hα (ModuleSlots.alone n) Y hb hb'
  exact ⟨i.symm ≪≫ i', Functor.IsHomLift.comp_right_id (IsHomLift.lift_id_inv _ _ i) h₁,
    hi'.inv.comp h₂⟩

end Satake

end SatakeTheory.MainEquivalence

end
