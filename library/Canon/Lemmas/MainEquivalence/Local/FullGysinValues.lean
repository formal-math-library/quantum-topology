import Canon.Lemmas.MainEquivalence.Local.GysinValues
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullRigidity

/-!
# Shifted values on the diagonal in a class of objects

Let the values of a functor of one label belong to a class of objects from which units can be
dropped.  The targets of its Gysin maps then belong to the class, and are the targets for the
functor to the full subcategory.  So maps to them from joins of values are known from the maps
before the value is joined.

## Main results

* `SatakeTheory.MainEquivalence.isGysinValue_full_iff`: the targets in the full subcategory.
* `SatakeTheory.MainEquivalence.IsGysinValue.surjective_comp_attach_of_mem`: maps to them.
-/

universe w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad SatakeTheory.OneLabelFunctor
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

section Full

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {𝒬 : ObjectProperty 𝒳} {h𝒬 : IsTupleClass P 𝒬} {hF : ∀ V, 𝒬 (F.toFunctor.obj V)}
  (hP' : HasTuples (𝒬.ι ⋙ P))

/-- Joining a value after arrows of the full subcategory of a class. -/
theorem addMap_full_comp {N N' : 𝒬.FullSubcategory} (f : N ⟶ N') {V : C}
    {θ : ((F.full h𝒬 hF).add hP' N V).obj ⟶ F.add hP N.obj V}
    (h₁ : θ ≫ F.base hP N.obj V = ((F.full h𝒬 hF).base hP' N V).hom)
    (h₂ : θ ≫ F.added hP N.obj V = ((F.full h𝒬 hF).added hP' N V).hom)
    {θ' : ((F.full h𝒬 hF).add hP' N' V).obj ⟶ F.add hP N'.obj V}
    (h₁' : θ' ≫ F.base hP N'.obj V = ((F.full h𝒬 hF).base hP' N' V).hom)
    (h₂' : θ' ≫ F.added hP N'.obj V = ((F.full h𝒬 hF).added hP' N' V).hom) :
    ((F.full h𝒬 hF).addMap hP' f (𝟙 V)).hom ≫ θ' = θ ≫ F.addMap hP f.hom (𝟙 V) := by
  refine add_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁', addMap_base, reassoc_of% h₁]
    exact 𝒬.ι.congr_map ((F.full h𝒬 hF).addMap_base hP' f (𝟙 V))
  · rw [Category.assoc, Category.assoc, h₂', addMap_added, reassoc_of% h₂]
    exact 𝒬.ι.congr_map ((F.full h𝒬 hF).addMap_added hP' f (𝟙 V))

end Full

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P}
  {h : HasColourStrata T} {M : h.stratification.Realisation P} {𝒬 : ObjectProperty 𝒳}
  [∀ X, (𝒬.inverseImage (M.incl X)).IsTriangulated] (h𝒬 : IsTupleClass P 𝒬)
  (hF𝒬 : ∀ V, 𝒬 (F.toFunctor.obj V))
  (h𝒬' : IsStrataClass T fun X => 𝒬.inverseImage (M.incl X))

include hF𝒬 h𝒬 h𝒬' in
/-- The targets of Gysin maps of values in a class belong to it. -/
theorem IsGysinValue.mem {V : C} {N : 𝒯 (single twoLabels)} (hN : IsGysinValue F M V N) :
    𝒬 ((M.incl _).obj N) := by
  obtain ⟨hN, A, i, hi, ⟨e⟩⟩ := hN
  have hA : 𝒬.inverseImage (M.incl (steps 1)) A :=
    h𝒬.image (.of_isIso P (𝟙 (steps 1)) i.hom) (hF𝒬 V)
  refine h𝒬'.of_strata fun {U} r hr hU => ?_
  rcases IsStrataClass.exists_factor_or_not (X := single twoLabels) (a := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) restrictsTo_mergeLabels_one hr hU with
    ⟨r', rfl⟩ | ⟨R, C, hR, hC⟩
  · exact h𝒬'.transport_comp h _ _ (h𝒬'.of_iso e.symm
      ((𝒬.inverseImage (M.incl (steps 1))).le_shift 2 A hA))
  · obtain ⟨Z, hZ, hZ'⟩ := (𝒬.inverseImage (M.incl U)).exists_prop_of_containsZero
    exact h𝒬'.of_iso (hZ.iso (hN hR hC)) hZ'

/-- **The targets of Gysin maps** in the full subcategory of a class are those of the whole. -/
theorem isGysinValue_full_iff {V : C}
    {N : (𝒬.inverseImage (M.incl (single twoLabels))).FullSubcategory} :
    IsGysinValue (F.full h𝒬 hF𝒬) (h𝒬'.realisation M h𝒬) V N ↔ IsGysinValue F M V N.obj := by
  let Q := 𝒬.inverseImage (M.incl (steps 1))
  refine and_congr (isSupportedOnDiagonal_restrict_iff h𝒬') ⟨?_, ?_⟩
  · rintro ⟨A, i, hi, ⟨e⟩⟩
    exact ⟨A.obj, 𝒬.ι.mapIso i, isHomLift_ι_comp_iff.1 hi,
      ⟨Q.ι.mapIso e ≪≫ (Q.ι.commShiftIso (2 : ℤ)).app A⟩⟩
  · rintro ⟨A, i, hi, ⟨e⟩⟩
    have hA : Q A := h𝒬.image (.of_isIso P (𝟙 (steps 1)) i.hom) (hF𝒬 V)
    exact ⟨⟨A, hA⟩, 𝒬.isoMk i, isHomLift_ι_comp_iff.2 hi,
      ⟨Q.isoMk (e ≪≫ ((Q.ι.commShiftIso (2 : ℤ)).app ⟨A, hA⟩).symm)⟩⟩

include h𝒬 hF𝒬 h𝒬' in
/-- **Maps to the targets of Gysin maps**, when units can be dropped from the objects of a class: if
all maps from an object to the targets go through an arrow, those from the join of a value after it
go through the join of the value after the arrow. -/
theorem IsGysinValue.surjective_comp_attach_of_mem [RightRigidCategory C]
    (hF : F.KeepsUnitsIn 𝒬 hP) (hs : F.KeepsTriangles hP M) {E E₁ J J₁ : 𝒯 (single twoLabels)}
    (hE : 𝒬 ((M.incl _).obj E)) (hE₁ : 𝒬 ((M.incl _).obj E₁)) {t : E ⟶ E₁}
    (ht : ∀ (W : C) N, IsGysinValue F M W N → Function.Surjective fun g : E₁ ⟶ N => t ≫ g) {V : C}
    {j : twoLabels.{w}.Label} {i : F.add hP ((M.incl _).obj E) V ⟶ (M.incl _).obj J}
    (hi : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i)
    {i₁ : F.add hP ((M.incl _).obj E₁) V ⟶ (M.incl _).obj J₁}
    (hi₁ : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i₁)
    {t' : J ⟶ J₁} (e : F.addMap hP ((M.incl _).map t) (𝟙 V) ≫ i₁ = i ≫ (M.incl _).map t') {W : C}
    {N : 𝒯 (single twoLabels)} (hN : IsGysinValue F M W N) :
    Function.Surjective fun g : J₁ ⟶ N => t' ≫ g := by
  let Q := 𝒬.inverseImage (M.incl (single twoLabels))
  have hP' := h𝒬.hasTuples hP
  have hJ : Q J := h𝒬.image hi (F.add_mem h𝒬 hF𝒬 hP hE V)
  have hJ₁ : Q J₁ := h𝒬.image hi₁ (F.add_mem h𝒬 hF𝒬 hP hE₁ V)
  obtain ⟨θ, hθ, h₁, h₂⟩ := exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF𝒬) hP' (X := single twoLabels)
    (N := ⟨(M.incl _).obj E, hE⟩) (M.obj_incl E) V
  obtain ⟨θ₁, hθ₁, h₁', h₂'⟩ := exists_fullAdd hP (h𝒬 := h𝒬) (hF := hF𝒬) hP'
    (X := single twoLabels) (N := ⟨(M.incl _).obj E₁, hE₁⟩) (M.obj_incl E₁) V
  have key := IsGysinValue.surjective_comp_attach (F := F.full h𝒬 hF𝒬)
    (M := h𝒬'.realisation M h𝒬) (hP := hP') (KeepsUnitsIn.full hP' hF) (hs.full h𝒬 hF𝒬 h𝒬')
    (E := ⟨E, hE⟩) (E₁ := ⟨E₁, hE₁⟩) (J := ⟨J, hJ⟩) (J₁ := ⟨J₁, hJ₁⟩) (t := Q.homMk t)
    (t' := Q.homMk t') (fun W N hN f => by
      obtain ⟨g, hg⟩ := ht W N.obj ((isGysinValue_full_iff h𝒬 hF𝒬 h𝒬').1 hN) f.hom
      exact ⟨Q.homMk g, Q.hom_ext hg⟩)
    (V := V) (j := j) (i := 𝒬.homMk (θ ≫ i)) (isStronglyCocartesian_ι_comp
      (isStronglyCocartesian_comp hθ hi (Category.id_comp _).symm))
    (i₁ := 𝒬.homMk (θ₁ ≫ i₁)) (isStronglyCocartesian_ι_comp
      (isStronglyCocartesian_comp hθ₁ hi₁ (Category.id_comp _).symm))
    (𝒬.hom_ext ?_) (N := ⟨N, hN.mem h𝒬 hF𝒬 h𝒬'⟩) ((isGysinValue_full_iff h𝒬 hF𝒬 h𝒬').2 hN)
  · intro f
    obtain ⟨g, hg⟩ := key (Q.homMk f)
    exact ⟨g.hom, congrArg (·.hom) hg⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i₁)
      (addMap_full_comp hP' (((h𝒬'.realisation M h𝒬).incl _).map (X := ⟨E, hE⟩) (Y := ⟨E₁, hE₁⟩)
        (Q.homMk t)) h₁ h₂ h₁' h₂')).trans ((Category.assoc _ _ _).trans
          ((congrArg (θ ≫ ·) e).trans (Category.assoc _ _ _).symm)))

end SatakeTheory.MainEquivalence
