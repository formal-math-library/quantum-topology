import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Levels

/-!
# Squares of classifications

Classification commutes with fibre products. So a square of simplicial sets with objects whose
comparison with the fibre product is a trivial fibration, also on objects, gives trivial fibrations
onto fibre products of classifications.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {W X Y Z S S₁ S₂ S₀ : SSet.{u}}

variable {T : S.Subcomplex} {T₁ : S₁.Subcomplex} {T₂ : S₂.Subcomplex} {T₀ : S₀.Subcomplex}
  {f₁ : S ⟶ S₁} {f₂ : S ⟶ S₂} {g₁ : S₁ ⟶ S₀} {g₂ : S₂ ⟶ S₀}

/-- Maps respecting objects compose. -/
theorem le_preimage_comp {F : S ⟶ S₁} {G : S₁ ⟶ S₀} (h : T ≤ T₁.preimage F)
    (h' : T₁ ≤ T₀.preimage G) : T ≤ T₀.preimage (F ≫ G) :=
  fun l _ hx ↦ h' l (h l hx)

/-- Objects of a square map into the objects of the fibre product. -/
theorem le_preimage_lift (w : f₁ ≫ g₁ = f₂ ≫ g₂) (h₁ : T ≤ T₁.preimage f₁)
    (h₂ : T ≤ T₂.preimage f₂) :
    T ≤ (T₁.preimage (pullback.fst g₁ g₂) ⊓ T₂.preimage (pullback.snd g₁ g₂)).preimage
      (pullback.lift f₁ f₂ w) := by
  intro l x hx
  constructor
  · show (pullback.fst g₁ g₂).app l ((pullback.lift f₁ f₂ w).app l x) ∈ T₁.obj l
    exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst f₁ f₂ w) l) x) (h₁ l hx)
  · show (pullback.snd g₁ g₂).app l ((pullback.lift f₁ f₂ w).app l x) ∈ T₂.obj l
    exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_snd f₁ f₂ w) l) x) (h₂ l hx)

/-- Classifications of a commutative square commute. -/
theorem pinnedDiagramMap_square (w : f₁ ≫ g₁ = f₂ ≫ g₂) (h₁ : T ≤ T₁.preimage f₁)
    (h₂ : T ≤ T₂.preimage f₂) (k₁ : T₁ ≤ T₀.preimage g₁) (k₂ : T₂ ≤ T₀.preimage g₂) :
    pinnedDiagramMap f₁ h₁ ≫ pinnedDiagramMap g₁ k₁ =
      pinnedDiagramMap f₂ h₂ ≫ pinnedDiagramMap g₂ k₂ :=
  (pinnedDiagramMap_comp f₁ g₁ h₁ k₁ (le_preimage_comp h₁ k₁)).symm.trans
    ((pinnedDiagramMap_congr w _ (le_preimage_comp h₂ k₂)).trans
      (pinnedDiagramMap_comp f₂ g₂ h₂ k₂ _))

/-- Classification commutes with fibre products. -/
theorem isPullback_pinnedDiagramMap_app (sq : IsPullback f₁ f₂ g₁ g₂)
    (hT : T = T₁.preimage f₁ ⊓ T₂.preimage f₂) (h₁ : T ≤ T₁.preimage f₁)
    (h₂ : T ≤ T₂.preimage f₂) (k₁ : T₁ ≤ T₀.preimage g₁) (k₂ : T₂ ≤ T₀.preimage g₂)
    (b : SimplexCategoryᵒᵖ) :
    IsPullback ((pinnedDiagramMap f₁ h₁).app b) ((pinnedDiagramMap f₂ h₂).app b)
      ((pinnedDiagramMap g₁ k₁).app b) ((pinnedDiagramMap g₂ k₂).app b) := by
  have pb := sq.map (ihom (SSet.stdSimplex.{u}.obj b.unop))
  refine IsPullback.mk' (NatTrans.congr_app (pinnedDiagramMap_square sq.w h₁ h₂ k₁ k₂) b) ?_ ?_
  · intro C u u' e₁ e₂
    refine (cancel_mono (pinnedMaps T _).ι).1 (pb.hom_ext ?_ ?_)
    · exact e₁ =≫ (pinnedMaps T₁ _).ι
    · exact e₂ =≫ (pinnedMaps T₂ _).ι
  · intro C u v e
    let l := pb.lift (u ≫ (pinnedMaps T₁ _).ι) (v ≫ (pinnedMaps T₂ _).ι)
      (e =≫ (pinnedMaps T₀ _).ι)
    have hl : SSet.Subcomplex.range l ≤ pinnedMaps T _ := by
      rintro m _ ⟨x, rfl⟩
      refine (mem_pinnedMaps_iff T _ _).2 fun p ↦ hT.symm ▸ ⟨?_, ?_⟩
      · show f₁.app m ((evalVertex p S).app m (l.app m x)) ∈ T₁.obj m
        have hx := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pb.lift_fst (u ≫ (pinnedMaps T₁ _).ι) (v ≫ (pinnedMaps T₂ _).ι)
            (e =≫ (pinnedMaps T₀ _).ι)) m) x
        refine Set.mem_of_eq_of_mem ?_ ((mem_pinnedMaps_iff T₁ _ _).1 (u.app m x).2 p)
        refine Eq.trans ?_ (congrArg ((evalVertex p S₁).app m) hx)
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ihom_map_evalVertex f₁ p) m) (l.app m x)).symm
      · show f₂.app m ((evalVertex p S).app m (l.app m x)) ∈ T₂.obj m
        have hx := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pb.lift_snd (u ≫ (pinnedMaps T₁ _).ι) (v ≫ (pinnedMaps T₂ _).ι)
            (e =≫ (pinnedMaps T₀ _).ι)) m) x
        refine Set.mem_of_eq_of_mem ?_ ((mem_pinnedMaps_iff T₂ _ _).1 (v.app m x).2 p)
        refine Eq.trans ?_ (congrArg ((evalVertex p S₂).app m) hx)
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ihom_map_evalVertex f₂ p) m) (l.app m x)).symm
    exact ⟨SSet.Subcomplex.lift l hl,
      (cancel_mono (pinnedMaps T₁ _).ι).1 (pb.lift_fst _ _ (e =≫ (pinnedMaps T₀ _).ι)),
      (cancel_mono (pinnedMaps T₂ _).ι).1 (pb.lift_snd _ _ (e =≫ (pinnedMaps T₀ _).ι))⟩

/-- A square of simplicial sets with objects whose comparison with the fibre product is a trivial
fibration, also on objects, gives trivial fibrations onto the fibre products of classifications. -/
theorem rlp_lift_pinnedDiagramMap_app (w : f₁ ≫ g₁ = f₂ ≫ g₂) (h₁ : T ≤ T₁.preimage f₁)
    (h₂ : T ≤ T₂.preimage f₂) (k₁ : T₁ ≤ T₀.preimage g₁) (k₂ : T₂ ≤ T₀.preimage g₂)
    (hS : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift f₁ f₂ w))
    (hT : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.restrictMap _ (le_preimage_lift w h₁ h₂)))
    (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift ((pinnedDiagramMap f₁ h₁).app b) ((pinnedDiagramMap f₂ h₂).app b)
        (NatTrans.congr_app (pinnedDiagramMap_square w h₁ h₂ k₁ k₂) b)) := by
  have pb := isPullback_pinnedDiagramMap_app
    (T := T₁.preimage (pullback.fst g₁ g₂) ⊓ T₂.preimage (pullback.snd g₁ g₂))
    (IsPullback.of_hasPullback g₁ g₂) rfl inf_le_left inf_le_right k₁ k₂ b
  have hF := le_preimage_lift w h₁ h₂
  rw [show pullback.lift ((pinnedDiagramMap f₁ h₁).app b) ((pinnedDiagramMap f₂ h₂).app b)
      (NatTrans.congr_app (pinnedDiagramMap_square w h₁ h₂ k₁ k₂) b) =
      (pinnedDiagramMap _ hF).app b ≫ pb.isoPullback.hom by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← NatTrans.comp_app,
        ← pinnedDiagramMap_comp _ _ hF inf_le_left (le_preimage_comp hF inf_le_left)]
      exact congrArg (NatTrans.app · b) (pinnedDiagramMap_congr (pullback.lift_fst _ _ _).symm _ _)
    · refine (pullback.lift_snd _ _ _).trans ?_
      rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← NatTrans.comp_app,
        ← pinnedDiagramMap_comp _ _ hF inf_le_right (le_preimage_comp hF inf_le_right)]
      exact congrArg (NatTrans.app · b)
        (pinnedDiagramMap_congr (pullback.lift_snd _ _ _).symm _ _)]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2
    (rlp_pinnedDiagramMap_app _ hF hS hT b)

/-- Restriction of a monomorphism to a subcomplex and its image is an isomorphism. -/
theorem isIso_restrictMap_image {D D' : SSet.{u}} (d : D ⟶ D') [Mono d] (U : D.Subcomplex)
    (h : U ≤ (U.image d).preimage d) : IsIso (SSet.restrictMap d h) := by
  have : Mono (SSet.restrictMap d h ≫ (U.image d).ι) :=
    inferInstanceAs (Mono (U.ι ≫ d))
  have : Mono (SSet.restrictMap d h) := mono_of_mono _ (U.image d).ι
  have : ∀ l, Epi ((SSet.restrictMap d h).app l) := fun l ↦ (epi_iff_surjective _).2 fun z ↦ by
    obtain ⟨x, hx, e⟩ := z.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have : Epi (SSet.restrictMap d h) := NatTrans.epi_of_epi_app _
  exact isIso_of_mono_of_epi _

variable {R R₁ R₂ R₀ : SSet.{u}} {r₁ : R ⟶ R₁} {r₂ : R ⟶ R₂} {s₁ : R₁ ⟶ R₀} {s₂ : R₂ ⟶ R₀}
  {d : R ⟶ S} {d₁ : R₁ ⟶ S₁} {d₂ : R₂ ⟶ S₂} {d₀ : R₀ ⟶ S₀}
  {U : R.Subcomplex} {U₁ : R₁.Subcomplex} {U₂ : R₂.Subcomplex}

/-- In fibre squares related by monomorphisms pairs of points in images are images of pairs. -/
theorem preimage_image_inf_eq_image [Mono d₀] (pbR : IsPullback r₁ r₂ s₁ s₂)
    (pbS : IsPullback f₁ f₂ g₁ g₂) (c₁ : d ≫ f₁ = r₁ ≫ d₁) (c₂ : d ≫ f₂ = r₂ ≫ d₂)
    (e₁ : d₁ ≫ g₁ = s₁ ≫ d₀) (e₂ : d₂ ≫ g₂ = s₂ ≫ d₀) :
    (U₁.image d₁).preimage f₁ ⊓ (U₂.image d₂).preimage f₂ =
      (U₁.preimage r₁ ⊓ U₂.preimage r₂).image d := by
  refine le_antisymm (fun m z hz ↦ ?_) ?_
  · obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := hz
    have hab : s₁.app m a = s₂.app m b := by
      refine (mono_iff_injective (d₀.app m)).1 inferInstance ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₁.symm m) a).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ m) b)
      refine (congrArg (g₁.app m) ea).trans (Eq.trans ?_ (congrArg (g₂.app m) eb).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app pbS.w m) z
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback (pbR.map ((evaluation _ _).obj m)) a b hab
    have hx₁' : r₁.app m x = a := hx₁
    have hx₂' : r₂.app m x = b := hx₂
    refine ⟨x, ⟨show r₁.app m x ∈ U₁.obj m from hx₁'.symm ▸ ha,
      show r₂.app m x ∈ U₂.obj m from hx₂'.symm ▸ hb⟩, ?_⟩
    refine Types.ext_of_isPullback (pbS.map ((evaluation _ _).obj m)) ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app c₁ m) x).trans
        ((congrArg (d₁.app m) hx₁).trans ea)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app c₂ m) x).trans
        ((congrArg (d₂.app m) hx₂).trans eb)
  · rintro m _ ⟨x, hx, rfl⟩
    exact ⟨⟨_, hx.1, (ConcreteCategory.congr_hom (NatTrans.congr_app c₁ m) x).symm⟩,
      _, hx.2, (ConcreteCategory.congr_hom (NatTrans.congr_app c₂ m) x).symm⟩

/-- Objects included from another square along monomorphisms: the comparison with the fibre
product on objects is a trivial fibration if it is one there. -/
theorem rlp_restrictMap_image [Mono d] [Mono d₁] [Mono d₂] [Mono d₀] (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (w' : r₁ ≫ s₁ = r₂ ≫ s₂) (c₁ : d ≫ f₁ = r₁ ≫ d₁) (c₂ : d ≫ f₂ = r₂ ≫ d₂)
    (e₁ : d₁ ≫ g₁ = s₁ ≫ d₀) (e₂ : d₂ ≫ g₂ = s₂ ≫ d₀) (h₁ : U.image d ≤ (U₁.image d₁).preimage f₁)
    (h₂ : U.image d ≤ (U₂.image d₂).preimage f₂) (u₁ : U ≤ U₁.preimage r₁)
    (u₂ : U ≤ U₂.preimage r₂)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.restrictMap _ (le_preimage_lift w' u₁ u₂))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.restrictMap _ (le_preimage_lift w h₁ h₂)) := by
  let T' := (U₁.image d₁).preimage (pullback.fst g₁ g₂) ⊓
    (U₂.image d₂).preimage (pullback.snd g₁ g₂)
  let U' := U₁.preimage (pullback.fst s₁ s₂) ⊓ U₂.preimage (pullback.snd s₁ s₂)
  let D : pullback s₁ s₂ ⟶ pullback g₁ g₂ := pullback.map s₁ s₂ g₁ g₂ d₁ d₂ d₀ e₁.symm e₂.symm
  have eD₁ : D ≫ pullback.fst g₁ g₂ = pullback.fst s₁ s₂ ≫ d₁ := pullback.lift_fst _ _ _
  have eD₂ : D ≫ pullback.snd g₁ g₂ = pullback.snd s₁ s₂ ≫ d₂ := pullback.lift_snd _ _ _
  have : Mono D := ⟨fun a b e ↦ pullback.hom_ext
    ((cancel_mono d₁).1 (by simpa [D, pullback.map, pullback.lift_fst] using e =≫ pullback.fst _ _))
    ((cancel_mono d₂).1 (by
      simpa [D, pullback.map, pullback.lift_snd] using e =≫ pullback.snd _ _))⟩
  have hT : T' = U'.image D := preimage_image_inf_eq_image (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) eD₁ eD₂ e₁ e₂
  have hi : IsIso (SSet.restrictMap D (T := U') (T' := T')
      (hT ▸ fun m x hx ↦ ⟨x, hx, rfl⟩)) := by
    revert hT
    generalize T' = T''
    rintro rfl
    exact isIso_restrictMap_image D U' _
  have hd := isIso_restrictMap_image d U (fun m x hx ↦ ⟨x, hx, rfl⟩)
  refine ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (@asIso _ _ _ _ _ hd) (@asIso _ _ _ _ _ hi)
      ((cancel_mono T'.ι).1 ?_))).1 h
  show (U.ι ≫ d) ≫ pullback.lift f₁ f₂ w = (U.ι ≫ pullback.lift r₁ r₂ w') ≫ D
  rw [Category.assoc, Category.assoc]
  refine congrArg (U.ι ≫ ·) (pullback.hom_ext ?_ ?_) <;>
    simp [D, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, c₁, c₂]

end Canon
