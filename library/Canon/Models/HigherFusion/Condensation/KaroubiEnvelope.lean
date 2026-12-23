import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherFusion.Condensation.Completeness.Sanity
import Canon.Lemmas.HigherFusion.Condensation.DiscreteMappingSpace
import Canon.Models.HigherFusion.Condensation.KaroubiChains

/-!
# The monads and bimodules of a category form its idempotent completion

Let `C` be a category whose idempotent completion has no isomorphisms but identities, and view
categories as 1-uple simplicial spaces through their nerves. The space of monads and bimodules of
`C` is then the nerve of Mathlib's `Idempotents.Karoubi C`, the identity monads form the functor
`toKaroubi`, and `toKaroubi` is a condensation envelope.

## Main results

* `HigherFusion.KaroubiNerve.toCompletion`: the map to the nerve of the completion.
* `HigherFusion.KaroubiNerve.isIso_toCompletion`: it is an isomorphism.
* `HigherFusion.KaroubiNerve.identityMonads_comp_toCompletion`: it turns identity monads into
  `toKaroubi`.
* `HigherFusion.KaroubiNerve.isCondensationEnvelope_toKaroubi`: the envelope.
-/

universe u

open CategoryTheory CategoryTheory.Idempotents Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.KaroubiNerve

variable {C : Type u} [Category.{u} C]

/-- The diagram of sets underlying the nerve with discrete levels. -/
abbrev nerveSets (D : Type u) [Category.{u} D] : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve D

/-! ### The cells -/

/-- The vertices of a representable, as a map from the points. -/
def vertexSection (k : Fin 1 → SimplexCategory) :
    (vertexPoints.{u} 0).obj k ⟶ (representableFunctor.{u} 1).obj k :=
  Functor.whiskerRight
    ({ app := fun m => ↾fun j => ⟨toZero m.unop ≫ fun i =>
          SimplexCategory.const ⦋0⦌ (k i)
            (Fin.cast (by rw [Subsingleton.elim (α := Fin 1) i 0]) j.down)⟩
       naturality := fun m m' φ => by
        ext j
        refine ULift.ext _ _ ?_
        change toZero m'.unop ≫ _ = φ.unop ≫ toZero m.unop ≫ _
        rw [← Category.assoc, hom_zeroIndex_ext (φ.unop ≫ toZero m.unop) (toZero m'.unop)]
        rfl } : firstVerticesPresheaf.{u} k ⟶ representablePresheaf.{u} k)
    (SimplicialObject.const (Type u))

/-- In dimension one the faces of a cell are its vertices. -/
theorem vertexFacesι_eq (k : Fin 1 → SimplexCategory) :
    (vertexFacesι.{u} 0).app k = (vertexFacesCollapse 0).app k ≫ vertexSection k := by
  ext m L f
  refine ULift.ext _ _ ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => f.2 x))

/-- A map out of the collapsed cell is determined by its value at the cell. -/
theorem cellShape_hom_ext {k : Fin 1 → SimplexCategory} {T : NUpleSimplicialSpace.{u} 1}
    {f g : (cellShape.{u} 0).obj k ⟶ T}
    (h : (pushout.inl (vertexFacesι.{u} 0) (vertexFacesCollapse 0)).app k ≫ f =
      (pushout.inl (vertexFacesι.{u} 0) (vertexFacesCollapse 0)).app k ≫ g) : f = g := by
  have hp := (IsPushout.of_hasPushout (vertexFacesι.{u} 0) (vertexFacesCollapse 0)).app k
  refine hp.hom_ext h ?_
  have hw := (hp.w_assoc f).symm.trans
    ((congrArg ((vertexFacesι.{u} 0).app k ≫ ·) h).trans (hp.w_assoc g))
  ext m L j
  let v : (((vertexFaces.{u} 0).obj k).obj m).obj L := ⟨(((vertexSection k).app m).app L j),
    fun _ => rfl⟩
  have := congrArg (fun t => (t.app m).app L v) hw
  have hj : ((((vertexFacesCollapse.{u} 0).app k).app m).app L) v = j :=
    ULift.ext _ _ (Fin.ext rfl)
  change (f.app m).app L ((((pushout.inr _ _ : _ ⟶ cellShape.{u} 0).app k).app m).app L j) =
    (g.app m).app L ((((pushout.inr _ _ : _ ⟶ cellShape.{u} 0).app k).app m).app L j)
  rw [← hj]
  exact this

/-- The cell in the free cell. -/
noncomputable abbrev cellInCells : representableFunctor.{u} 1 ⟶ walkingCells.{u} 0 :=
  pushout.inl _ _ ≫ walkingCellsUnit 0

/-- The collapse of a chain sends its cell to the cell. -/
theorem cellGenerator_collapse :
    cellGenerator.{u} ≫ walkingChainsCollapse 0 = cellInCells := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (walkingChainsCollapse_unit 0)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pushout.inl_desc _ _ _))

/-- A map out of the monads and bimodules that sends a collapsed cell to its image under a
functor `F` carries identity monads to `F`. -/
theorem identityMonads_comp_eq {D : Type u} [Category.{u} D] (F : C ⥤ D)
    [IsIso (toMapsFromCells (discreteNerve C))]
    (c : monadsAndBimodules (discreteNerve C) ⟶ discreteNerve D)
    (hc : ∀ (K : (Fin 1 → SimplexCategory)ᵒᵖ)
      (Ψ : (walkingCells.{u} 0).obj K.unop ⟶ discreteNerve C),
      (c.app K).app (op ⦋0⦌) (coherentNat.ofNatTrans (((walkingBimoduleStringsι.{u} 0).app K.unop ≫
        (walkingChainsCollapse.{u} 0).app K.unop) ≫ Ψ)) =
      generatorValue (cellGenerator.app K.unop ≫ (walkingChainsCollapse.{u} 0).app K.unop ≫ Ψ ≫
        discreteSpace.map (nerveMap F))) :
    identityMonads (discreteNerve C) ≫ c =
      mapsFromPrecomp cellInCells.{u} (discreteNerve C) ≫ inv (toMapsFromCells (discreteNerve C)) ≫
        discreteSpace.map (nerveMap F) := by
  ext1
  funext K
  refine discrete_hom_ext (S := (nerveSets D).obj K) fun φ => ?_
  obtain ⟨Ψ, rfl⟩ := exists_natTrans_eq_of_discrete (V := nerveSets C) φ
  let Ψ' : (walkingCells.{u} 0).obj K.unop ⟶ discreteNerve C := Ψ
  let g : representable.{u} K.unop ⟶ discreteNerve C := cellInCells.app K.unop ≫ Ψ'
  have hr : ((mapsFromPrecomp cellInCells.{u} (discreteNerve C)).app K).app (op ⦋0⦌)
      (coherentNat.ofNatTrans Ψ') = ((toMapsFromCells (discreteNerve C)).app K).app (op ⦋0⦌)
        (generatorValue g) := by
    refine (coherentNat.precomp_ofNatTrans _ _).trans ?_
    let ev := coherentNat.evalAt (F := (representableFunctor.{u} 1).obj K.unop)
      (G := discreteNerve C) K (representableGenerator K.unop)
    have hev : IsIso ev := Condensation.isIso_evalAt_representableGenerator (nerveSets C) K
    refine ((isIso_iff_bijective (ev.app (op ⦋0⦌))).1 inferInstance).1 ?_
    exact (coherentNat.evalAt_ofNatTrans g _ _).trans (congrArg (fun t => t.app (op ⦋0⦌)
      (generatorValue g)) (Condensation.toMapsFromCells_evalAt (discreteNerve C) K)).symm
  have hinv := congrArg (fun t => ((inv (toMapsFromCells (discreteNerve C)) ≫ discreteSpace.map
      (nerveMap F)).app
    K).app (op ⦋0⦌) t) hr
  refine Eq.trans ?_ hinv.symm
  refine Eq.trans ?_ (congrArg (fun t => ((t ≫ discreteSpace.map (nerveMap F)).app K).app (op ⦋0⦌)
    (generatorValue g)) (IsIso.hom_inv_id (toMapsFromCells (discreteNerve C)))).symm
  refine (congrArg ((c.app K).app (op ⦋0⦌)) (coherentNat.precomp_ofNatTrans _ Ψ)).trans ?_
  refine (hc K Ψ').trans ?_
  refine (congrArg generatorValue ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Ψ' ≫ discreteSpace.map (nerveMap F))
      (NatTrans.congr_app cellGenerator_collapse K.unop)))).trans ?_
  rfl

section Base

variable (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)

include hC

/-- Functors out of a free cell are its chains of arrows. -/
theorem isIso_restrictCell :
    IsIso (mapsFromPrecomp cellInCells.{u} (discreteNerve C)) := by
  have : ∀ K, IsIso ((mapsFromPrecomp cellInCells.{u} (discreteNerve C)).app K) := fun K => by
    let ev := coherentNat.evalAt (F := (representableFunctor.{u} 1).obj K.unop)
      (G := discreteNerve C) K (representableGenerator K.unop)
    have hev : IsIso ev := Condensation.isIso_evalAt_representableGenerator (nerveSets C) K
    suffices h : IsIso ((mapsFromPrecomp cellInCells.{u} (discreteNerve C)).app K ≫ ev) from
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hev h
    refine isIso_of_bijective_ofNatTrans (V := nerveSets C) (S := (nerveSets C).obj K) _ ?_
    have hval : ∀ Ψ : (walkingCells.{u} 0).obj K.unop ⟶ discreteNerve C,
        ((mapsFromPrecomp cellInCells.{u} (discreteNerve C)).app K ≫ ev).app (op ⦋0⦌)
          (coherentNat.ofNatTrans Ψ) = generatorValue (cellInCells.app K.unop ≫ Ψ) := fun Ψ =>
      (congrArg (ev.app (op ⦋0⦌)) (coherentNat.precomp_ofNatTrans _ _)).trans
        (coherentNat.evalAt_ofNatTrans _ _ _)
    refine ⟨fun Ψ Ψ' h => eq_of_isFreeOn (isFreeOn_walkingCellsUnit K.unop)
      (((discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC)) (cellShape_hom_ext ?_), fun s => ?_⟩
    · exact representable_hom_ext ((hval Ψ).symm.trans (h.trans (hval Ψ')))
    · have hp := (IsPushout.of_hasPushout (vertexFacesι.{u} 0) (vertexFacesCollapse 0)).app K.unop
      let g : representable.{u} K.unop ⟶ discreteNerve C :=
        representable.desc (C := discreteNerve C) s
      obtain ⟨Ψ, hΨ⟩ := exists_extend_of_isFreeOn (isFreeOn_walkingCellsUnit K.unop)
        (((discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC)) (hp.desc g (vertexSection K.unop ≫
            g)
          ((congrArg (· ≫ g) (vertexFacesι_eq K.unop)).trans (Category.assoc _ _ _)))
      refine ⟨Ψ, (hval Ψ).trans ((congrArg generatorValue ?_).trans (generatorValue_desc _))⟩
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΨ).trans (hp.inl_desc _ _ _))
  exact NatIso.isIso_of_isIso_app _

/-- A functor that a completion of the monads and bimodules turns identity monads into is a
condensation envelope. -/
theorem isCondensationEnvelope_of_isCompletion {D : Type u} [Category.{u} D]
    (hD : IsCompleteNFoldSegal (discreteNerve D)) (F : C ⥤ D)
    [IsIso (toMapsFromCells (discreteNerve C))]
    (c : monadsAndBimodules (discreteNerve C) ⟶ discreteNerve D) (hc : IsCompletion c)
    (hid : identityMonads (discreteNerve C) ≫ c = mapsFromPrecomp cellInCells.{u} (discreteNerve C)
        ≫
      inv (toMapsFromCells (discreteNerve C)) ≫ discreteSpace.map (nerveMap F)) :
    IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences.{u} 1).Q.map
      (ObjectProperty.homMk (discreteSpace.map (nerveMap F)) :
        (⟨_, (discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC⟩ : InftyNCat.{u} 1) ⟶
          ⟨_, hD⟩)) := by
  have := isIso_restrictCell hC
  have h₁ : IsCompleteNFoldSegal (mapsFrom (representableFunctor.{u} 1) (discreteNerve C)) :=
    IsCompleteNFoldSegal.of_iso (asIso (toMapsFromCells (discreteNerve C)))
      ((discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC)
  have h₂ : IsCompleteNFoldSegal (mapsFrom (walkingCells.{u} 0) (discreteNerve C)) :=
    IsCompleteNFoldSegal.of_iso (asIso (mapsFromPrecomp cellInCells.{u} (discreteNerve C))).symm h₁
  let A : InftyNCat.{u} 1 := ⟨_, (discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC⟩
  let B : InftyNCat.{u} 1 := ⟨_, hD⟩
  have hr : HigherCat.levelwiseWeakEquivalences 1
      (ObjectProperty.homMk (mapsFromPrecomp cellInCells.{u} (discreteNerve C)) :
        (⟨_, h₂⟩ : InftyNCat.{u} 1) ⟶ ⟨_, h₁⟩) := fun k =>
    @isWeakEquivalence_of_isIso _ _
      ((mapsFromPrecomp cellInCells.{u} (discreteNerve C)).app (op k)) inferInstance
  refine ⟨CompletenessSanity.isLocallyCondensationComplete_one _, B, c,
    Iso.refl _, hc, ?_⟩
  let g : (⟨_, h₁⟩ : InftyNCat.{u} 1) ⟶ B :=
    ObjectProperty.homMk (inv (toMapsFromCells (discreteNerve C)) ≫ discreteSpace.map (nerveMap F))
  have e : (ObjectProperty.homMk (identityMonads (discreteNerve C) ≫ c) :
      (⟨_, h₂⟩ : InftyNCat.{u} 1) ⟶ B) =
      ObjectProperty.homMk (mapsFromPrecomp cellInCells.{u} (discreteNerve C)) ≫ g :=
    ObjectProperty.hom_ext _ (hid)
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ _ ≫ (HigherCat.levelwiseWeakEquivalences 1).Q.map t ≫
    (Iso.refl ((HigherCat.levelwiseWeakEquivalences.{u} 1).Q.obj B)).hom) e).symm
  have hinv := Iso.inv_hom_id_assoc (Localization.isoOfHom
    (HigherCat.levelwiseWeakEquivalences.{u} 1).Q (HigherCat.levelwiseWeakEquivalences 1) _ hr)
    ((HigherCat.levelwiseWeakEquivalences.{u} 1).Q.map g)
  rw [Localization.isoOfHom_hom] at hinv
  rw [Iso.refl_hom, Category.comp_id, Functor.map_comp]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hinv).symm
  rw [← Functor.map_comp]
  refine congrArg _ (ObjectProperty.hom_ext _ ?_)
  exact ((IsIso.hom_inv_id_assoc (toMapsFromCells (discreteNerve C)) (discreteSpace.map (nerveMap
      F)))).symm


end Base

variable (hK : ∀ (P Q : Karoubi C) (f : P ⟶ Q), IsIso f → ∃ h : P = Q, f = eqToHom h)

include hK

/-- The nerve of `C` is a complete Segal space. -/
theorem isCompleteNFoldSegal_base : IsCompleteNFoldSegal (discreteNerve C) :=
  (discreteSpace.isCompleteNFoldSegal_nerve_iff _).2 (forall_isIso_eq_eqToHom hK)

/-! ### The monads and bimodules -/

/-- The chain of arrows of the completion given by a class of strings of bimodules. -/
noncomputable def classValue (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (c : SSet.π₀ (coherentNat ((walkingBimoduleStrings.{u} 0).obj K.unop) (discreteNerve C))) :
    (nerveSets (Karoubi C)).obj K :=
  have h : ∃ α : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve C,
      SSet.π₀.mk (coherentNat.ofNatTrans α) = c := by
    obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := nerveSets C) φ
    exact ⟨α, rfl⟩
  stringValue hK h.choose

/-- At the class of a strict string it is the value of the string. -/
theorem classValue_mk (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (α : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve C) :
    classValue hK K (SSet.π₀.mk (coherentNat.ofNatTrans α)) = stringValue hK α := by
  unfold classValue
  generalize_proofs h
  exact congrArg (stringValue hK) (natTrans_eq_of_π₀_mk_eq (V := nerveSets C) h.choose_spec)

/-- The map to the nerve of the completion at one level. -/
noncomputable def toCompletionApp (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (monadsAndBimodules (discreteNerve C)).obj K ⟶ (discreteNerve (Karoubi C)).obj K :=
  discreteHomEquiv.symm (classValue hK K)

/-- Its value at a strict string. -/
theorem toCompletionApp_ofNatTrans (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (α : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve C) :
    (toCompletionApp hK K).app (op ⦋0⦌) (coherentNat.ofNatTrans α) = stringValue hK α :=
  ((discreteHomEquiv_mk _ _).symm.trans
    (congrFun (discreteHomEquiv.apply_symm_apply _) _)).trans (classValue_mk hK K α)

/-- The map from the monads and bimodules of `C` to the nerve of its idempotent completion. -/
noncomputable def toCompletion :
    monadsAndBimodules (discreteNerve C) ⟶ discreteNerve (Karoubi C) where
  app := toCompletionApp hK
  naturality K K' f := by
    refine discrete_hom_ext (S := (nerveSets (Karoubi C)).obj K') fun φ => ?_
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete (V := nerveSets C) φ
    let α' : (walkingBimoduleStrings.{u} 0).obj K.unop ⟶ discreteNerve C := α
    obtain ⟨G, hG, -⟩ := existsUnique_extension hK α'
    refine (congrArg ((toCompletionApp hK K').app (op ⦋0⦌))
      (coherentNat.precomp_ofNatTrans ((walkingBimoduleStrings.{u} 0).map f.unop) α)).trans ?_
    refine (toCompletionApp_ofNatTrans hK K' _).trans ?_
    refine Eq.trans (stringValue_eq hK (G := (walkingChains.{u} 0).map f.unop ≫ G) ?_) ?_
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
        ((walkingBimoduleStringsι.{u} 0).naturality f.unop).symm).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG).trans (Category.assoc _ _ _).symm)
    · refine Eq.trans ?_ (congrArg (fun x => ((discreteNerve (Karoubi C)).map f).app (op ⦋0⦌) x)
        ((toCompletionApp_ofNatTrans hK K α').trans (stringValue_eq hK hG))).symm
      refine Eq.trans (congrArg generatorValue ?_)
        (generatorValue_representableMap_comp f.unop (cellGenerator.app K.unop ≫ G))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) ?_).trans (Category.assoc _ _ _))
      exact (cellGenerator.naturality f.unop).symm

/-- The monads and bimodules of `C` are the nerve of its idempotent completion. -/
theorem isIso_toCompletion : IsIso (toCompletion hK) := by
  have : ∀ K, IsIso ((toCompletion hK).app K) := fun K => by
    refine isIso_of_bijective_ofNatTrans (V := nerveSets C) (S := (nerveSets (Karoubi C)).obj K)
      _ ?_
    exact (congrArg Function.Bijective (funext fun α => toCompletionApp_ofNatTrans hK K α)).mpr
      (stringValue_bijective hK)
  exact NatIso.isIso_of_isIso_app _

/-- Identity monads and their bimodules go to `toKaroubi`. -/
theorem identityMonads_comp_toCompletion [IsIso (toMapsFromCells (discreteNerve C))] :
    identityMonads (discreteNerve C) ≫ toCompletion hK =
      mapsFromPrecomp cellInCells.{u} (discreteNerve C) ≫ inv (toMapsFromCells (discreteNerve C)) ≫
        toKaroubiMap C :=
  identityMonads_comp_eq (toKaroubi C) (toCompletion hK) fun K _ =>
    (toCompletionApp_ofNatTrans hK K _).trans (stringValue_eq hK
      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))

/-- The idempotent completion is condensation complete. -/
theorem isCondensationComplete_karoubi : IsCondensationComplete (discreteNerve (Karoubi C)) :=
  (isCondensationComplete_nerve_iff hK).2 inferInstance

/-- `toKaroubi` is a condensation envelope. -/
theorem isCondensationEnvelope_toKaroubi :
    IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences.{u} 1).Q.map
      (ObjectProperty.homMk (toKaroubiMap C) :
        (⟨_, isCompleteNFoldSegal_base hK⟩ : InftyNCat.{u} 1) ⟶
          ⟨_, isCompleteNFoldSegal_karoubi hK⟩)) := by
  have := isIso_toCompletion hK
  have := Condensation.isIso_toMapsFromCells_discreteSpace (nerve C)
  have hM : IsCompleteNFoldSegal (monadsAndBimodules (discreteNerve C)) :=
    IsCompleteNFoldSegal.of_iso (asIso (toCompletion hK)).symm (isCompleteNFoldSegal_karoubi hK)
  have hc : IsCompletion (toCompletion hK) := by
    have := IsCompletion.isIso_comp (toCompletion hK) hM.1
      ((isCompletion_id_iff _).2 (isCompleteNFoldSegal_karoubi hK))
    rwa [Category.comp_id] at this
  exact isCondensationEnvelope_of_isCompletion (forall_isIso_eq_eqToHom hK)
    (isCompleteNFoldSegal_karoubi hK) (toKaroubi C) (toCompletion hK) hc
    (identityMonads_comp_toCompletion hK)

end HigherFusion.KaroubiNerve
