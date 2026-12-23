import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DegreePart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections

/-!
# Parts of the functions in the monoidal homotopy category

The monoidal homotopy category of sheaves is equivalent to the homotopy category of sheaves.  So
universal arrows to its unit from products are parts of the functions on a family.

## Main results

* `MainEquivalence.exists_isDegreePart_of_bijective`: parts of the functions.
* `MainEquivalence.subsingleton_of_colours`: no functions of a weight.
* `MainEquivalence.bijective_map_comp_unitSheaf`: constant functions.
-/

universe u

open CategoryTheory MonoidalCategory Opposite SSet InfinityCat Functor.OplaxMonoidal
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section

/-- Isomorphic functors are bijective on the same arrows to an object. -/
theorem bijective_map_comp_of_natIso {C D : Type*} [Category* C] [Category* D] {F K : C ⥤ D}
    (θ : F ≅ K) {N O : C} {O' : D} (u : F.obj O ≅ O')
    (h : Function.Bijective fun i : N ⟶ O => K.map i) :
    Function.Bijective fun i : N ⟶ O => F.map i ≫ u.hom := by
  refine (congrArg Function.Bijective (funext fun i => ?_)).mp
    (((θ.symm.app N).homCongr (θ.symm.app O ≪≫ u)).bijective.comp h)
  simp

variable {𝓐 𝓑 𝓒 𝓐' 𝓑' 𝓒' : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓒] [Category* 𝓐']
  [Category* 𝓑'] [Category* 𝓒'] {F : 𝓐 ⥤ 𝓑} {G : 𝓑 ⥤ 𝓒} {F' : 𝓐' ⥤ 𝓑'} {G' : 𝓑' ⥤ 𝓒'}
  {s : 𝓐 ⥤ 𝓐'} {t : 𝓑 ⥤ 𝓑'} {r : 𝓒 ⥤ 𝓒'} [s.IsEquivalence] [r.IsEquivalence]

/-- Along equivalences universal arrows from the values of a composite functor come from universal
arrows. -/
theorem exists_universal_of_equivalences (θ : F ⋙ t ≅ s ⋙ F') (θ' : G ⋙ r ≅ t ⋙ G') {V : 𝓒}
    {V' : 𝓒'} (v : r.obj V ≅ V') {M' : 𝓐'} {w : G'.obj (F'.obj M') ⟶ V'}
    (hw : ∀ N, Function.Bijective fun x : N ⟶ M' => G'.map (F'.map x) ≫ w) :
    ∃ (M : 𝓐) (j : t.obj (F.obj M) ≅ F'.obj M') (w₀ : G.obj (F.obj M) ⟶ V),
      (∀ N, Function.Bijective fun x : N ⟶ M => G.map (F.map x) ≫ w₀) ∧
        r.map w₀ ≫ v.hom = θ'.hom.app (F.obj M) ≫ G'.map j.hom ≫ w := by
  let i := s.objObjPreimageIso M'
  let e := Functor.isoWhiskerLeft F θ' ≪≫ Functor.isoWhiskerRight θ G'
  let j := θ.app _ ≪≫ F'.mapIso i
  refine ⟨_, j, r.preimage (θ'.hom.app _ ≫ G'.map j.hom ≫ w ≫ v.inv),
    (bijective_map_comp_equivalence_iff (F := F ⋙ G) (F' := F' ⋙ G') e _).1 fun N => ?_, by simp⟩
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (v.symm.homToEquiv.bijective.comp ((hw N).comp i.homToEquiv.bijective))
  have h := (θ.app (s.objPreimage M')).map_inv_hom_id G'
  dsimp at h
  simp [e, j, reassoc_of% h]

end

variable {k : Type u} [Field k] [CharZero k]

/-- The comparison with the monoidal homotopy category is an equivalence. -/
instance isEquivalence_toSheafColours (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
  Operators.isEquivalence_underlyingToColours (sheafTensor Y)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Y' Y D : Prestack k} {f : Y' ⟶ Y}

/-- **Functions on the base** are the constant functions on a stack over it, if they are so in the
monoidal homotopy category. -/
theorem bijective_map_comp_unitSheaf (h : ∀ N : ColoursQCoh hm Y, Function.Bijective
      fun i : N ⟶ 𝟙_ _ => (pullbackColourMap hm f).map i ≫ η (pullbackColourMap hm f))
    (N : qcohHo.obj (op Y)) : Function.Bijective fun x : N ⟶ Tori.unitSheaf Y =>
      (sheafPullback f).map x ≫ eqToHom (sheafPullback_unitSheaf f) := by
  suffices key : ∀ N : StableHomotopy (isStableCategory_qcoh Y), Function.Bijective
      fun x : N ⟶ CoarseFunctor.unitObject Y => (hoPull f).map x ≫
        eqToHom (hoPull_obj_unitObject f) from key N
  intro N
  let E {Z : Prestack k} (M : StableHomotopy (isStableCategory_qcoh Z)) :
      (M ⟶ CoarseFunctor.unitObject Z) ≃ ((toColours hm Z).obj M ⟶ 𝟙_ _) :=
    (Functor.FullyFaithful.ofFullyFaithful (toColours hm Z)).homEquiv.trans
      (unitColour hm Z).homToEquiv
  refine ((E ((hoPull f).obj N)).comp_bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (((toColoursPull hm f).app N).homFromEquiv.symm.bijective.comp ((h _).comp (E N).bijective))
  have h₁ := (toColoursPull hm f).hom.naturality x
  simp only [Functor.comp_map] at h₁
  change (toColoursPull hm f).hom.app N ≫ (pullbackColourMap hm f).map ((toColours hm Y).map x ≫
    (unitColour hm Y).hom) ≫ η (pullbackColourMap hm f) = (toColours hm Y').map ((hoPull f).map x ≫
      eqToHom (hoPull_obj_unitObject f)) ≫ (unitColour hm Y').hom
  rw [← map_unitColour hm f, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h₁]

variable {p : Y ⟶ D} {χ : ColoursQCoh hm Y}

variable (p χ) in
/-- Products with inverse images in the two homotopy categories. -/
theorem nonempty_tensorClass_toSheafColours_iso :
    Nonempty ((sheafPullback p ⋙ tensorClass (toSkeleton χ)) ⋙ toSheafColours Y ≅
      toSheafColours D ⋙ pullbackColourMap hm p ⋙ tensorRight χ) := by
  obtain ⟨κ⟩ := nonempty_toSheafColours_comp_tensorRight_iso χ
  exact ⟨Functor.isoWhiskerLeft (sheafPullback p) κ.symm ≪≫
    Functor.isoWhiskerRight (toColoursPull hm p) (tensorRight χ)⟩

/-- **Universal arrows to the unit** from products are parts of the functions. -/
theorem exists_isDegreePart_of_bijective {𝒱 : ColoursQCoh hm D}
    {w : (pullbackColourMap hm f).obj ((pullbackColourMap hm p).obj 𝒱 ⊗ χ) ⟶ 𝟙_ _}
    (hw : ∀ N, Function.Bijective fun i : N ⟶ 𝒱 =>
      (pullbackColourMap hm f).map ((pullbackColourMap hm p).map i ▷ χ) ≫ w) :
    ∃ (A : qcohHo.obj (op Y)) (j : (toColours hm Y).obj A ≅ (pullbackColourMap hm p).obj 𝒱 ⊗ χ)
      (w₀ : (sheafPullback f).obj A ⟶ Tori.unitSheaf Y'), IsDegreePart f p (toSkeleton χ) w₀ ∧
        (toColours hm Y').map w₀ ≫ (unitColour hm Y').hom =
          (toColoursPull hm f).hom.app A ≫ (pullbackColourMap hm f).map j.hom ≫ w := by
  obtain ⟨e⟩ := nonempty_tensorClass_toSheafColours_iso p χ
  obtain ⟨M, j, w₀, h, h₀⟩ := exists_universal_of_equivalences (G := sheafPullback f) e
    (toColoursPull hm f) (V := Tori.unitSheaf Y') (unitColour hm Y') hw
  exact ⟨_, j, w₀, ⟨M, Iso.refl _, by simpa using h⟩, h₀⟩

/-- **No functions of a weight**, if there are none in the monoidal homotopy category. -/
theorem subsingleton_of_colours (h : ∀ N : ColoursQCoh hm D, Subsingleton
      ((pullbackColourMap hm f).obj ((pullbackColourMap hm p).obj N ⊗ χ) ⟶ 𝟙_ _))
    (N : qcohHo.obj (op D)) : Subsingleton ((sheafPullback f).obj
      ((sheafPullback p ⋙ tensorClass (toSkeleton χ)).obj N) ⟶ Tori.unitSheaf Y') := by
  obtain ⟨e⟩ := nonempty_tensorClass_toSheafColours_iso p χ
  let i := (toColoursPull hm f).app _ ≪≫ (pullbackColourMap hm f).mapIso (e.app N)
  exact ((Functor.FullyFaithful.ofFullyFaithful (toColours hm Y')).homEquiv.trans
    (i.homCongr (unitColour hm Y'))).subsingleton_congr.2 (h _)

end MainEquivalence
