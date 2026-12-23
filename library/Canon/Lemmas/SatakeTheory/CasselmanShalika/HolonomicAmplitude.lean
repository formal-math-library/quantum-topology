import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.LanglandsSatake.Exact.Amplitude

/-!
# Lower bounds of functors on bounded complexes from the cohomology

A triangulated functor on the bounded complexes with cohomology in a class `S` that sends the
cohomology objects of `K`, in degree zero, to degrees at least `a` sends `K` to degrees at least
`n + a` if `K` is in degrees at least `n`.

## Main results

* `DerivedCategory.isGE_obj_of_homology`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (Q : ObjectProperty D)
  [Q.IsTriangulated]

/-- A triangle with its terms in a triangulated subcategory is one of the subcategory. -/
theorem exists_distinguished_of_prop {T : Triangle D} (hT : T ∈ distTriang D) (h₁ : Q T.obj₁)
    (h₂ : Q T.obj₂) (h₃ : Q T.obj₃) :
    ∃ (f : (⟨_, h₁⟩ : Q.FullSubcategory) ⟶ ⟨_, h₂⟩) (g : (⟨_, h₂⟩ : Q.FullSubcategory) ⟶ ⟨_, h₃⟩)
      (δ : (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ (⟨_, h₁⟩ : Q.FullSubcategory)⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang Q.FullSubcategory := by
  let X₁ : Q.FullSubcategory := ⟨_, h₁⟩
  refine ⟨ObjectProperty.homMk T.mor₁, ObjectProperty.homMk T.mor₂,
    Q.ι.preimage (T.mor₃ ≫ ((Q.ι.commShiftIso (1 : ℤ)).app X₁).inv), ?_⟩
  rw [← Q.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (Q.ι.map (Q.ι.preimage (T.mor₃ ≫ ((Q.ι.commShiftIso (1 : ℤ)).app X₁).inv :
        Q.ι.obj (⟨_, h₃⟩ : Q.FullSubcategory) ⟶ Q.ι.obj (X₁⟦(1 : ℤ)⟧))) ≫
      (Q.ι.commShiftIso (1 : ℤ)).hom.app X₁) ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ T.mor₃
    rw [Q.ι.map_preimage, CategoryTheory.Functor.map_id]
    refine (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (T.mor₃ ≫ ·) (Iso.inv_hom_id_app _ X₁)).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end CategoryTheory.ObjectProperty

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms] [S.ContainsZero]

/-- An object of `S` in degree zero has its cohomology in `S`. -/
theorem boundedHomologyIn_singleFunctor_obj {Y : C} (hY : S Y) :
    boundedHomologyIn S ((singleFunctor C 0).obj Y) := by
  refine ⟨⟨⟨0, inferInstanceAs (IsGE ((singleFunctor _ 0).obj Y) 0)⟩,
    ⟨0, inferInstanceAs (IsLE ((singleFunctor _ 0).obj Y) 0)⟩⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact S.prop_of_iso ((singleFunctorCompHomologyFunctorIso _ 0).app Y).symm hY
  · refine S.prop_of_isZero ?_
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact isZero_of_isGE ((singleFunctor C 0).obj Y) 0 n hn
    · exact isZero_of_isLE ((singleFunctor C 0).obj Y) 0 n hn

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {Q : ObjectProperty (DerivedCategory C)} [Q.IsTriangulated] (hQ : Q = boundedHomologyIn S)
  (F : Q.FullSubcategory ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]

include hQ

/-- **Lower bounds from the cohomology objects.** -/
theorem isGE_obj_of_homology {K : Q.FullSubcategory} {n a : ℤ} (hn : K.obj.IsGE n)
    (h : ∀ i h, (F.obj ⟨(singleFunctor C 0).obj ((homologyFunctor C i).obj K.obj), h⟩).IsGE a) :
    (F.obj K).IsGE (n + a) := by
  have : Q.IsClosedUnderIsomorphisms := hQ ▸ inferInstance
  have hs {Y : C} (hY : S Y) : Q ((singleFunctor C 0).obj Y) :=
    hQ ▸ boundedHomologyIn_singleFunctor_obj S hY
  have hK' (K : Q.FullSubcategory) : boundedHomologyIn S K.obj := hQ ▸ K.property
  obtain ⟨⟨-, b, hb⟩, -⟩ := hK' K
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b + 1 ≤ n + m := ⟨(b + 1 - n).toNat, by omega⟩
  induction m generalizing b K with
  | zero =>
    have hz : IsZero K.obj := TStructure.t.isZero K.obj b n (by omega)
    have hz' : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _ (hz.eq_of_src _ _)
    exact (isGE_iff _ _).2 fun i _ => (homologyFunctor D i).map_isZero (F.map_isZero hz')
  | succ m ih =>
    rcases lt_or_ge b n with hbn | hbn
    · exact ih hn h b hb (by omega)
    have hH := (hK' K).2
    obtain ⟨K, hK⟩ := K
    obtain ⟨T, hT, rfl, h₁, h₁', hiso, ⟨e⟩⟩ := exists_triangle_top_homology K n b hbn
    have hlow (i : ℤ) (hi : b ≤ i) : IsZero ((homologyFunctor C i).obj T.obj₁) :=
      isZero_of_isLE T.obj₁ (b - 1) i (by omega)
    have hP₁ : Q T.obj₁ := hQ ▸ ⟨⟨⟨n, h₁⟩, ⟨b - 1, h₁'⟩⟩, fun i => by
      rcases lt_or_ge i b with hi | hi
      · obtain ⟨ei⟩ := hiso i hi
        exact S.prop_of_iso ei.symm (hH i)
      · exact S.prop_of_isZero (hlow i hi)⟩
    let H := (homologyFunctor C b).obj T.obj₂
    let s : T.obj₃ ≅ ((singleFunctor C 0).obj H)⟦-b⟧ :=
      e ≪≫ (((singleFunctors C).shiftIso (-b) b 0 (by omega)).app H).symm
    have hP₃ : Q T.obj₃ := Q.prop_of_iso s.symm (Q.le_shift (-b) _ (hs (hH b)))
    obtain ⟨f, g, δ, hd⟩ := Q.exists_distinguished_of_prop hT hP₁ hK hP₃
    refine isGE_obj₂ (F.map_distinguished _ hd) _
      (ih h₁ (fun i hi' => ?_) (b - 1) h₁' (by omega)) ?_
    · rcases lt_or_ge i b with hi | hi
      · obtain ⟨ei⟩ := hiso i hi
        have := h i (hs (hH i))
        exact TStructure.t.isGE_of_iso (F.mapIso (Q.ι.preimageIso (X := ⟨_, hs (hH i)⟩)
          (Y := ⟨_, hi'⟩) ((singleFunctor C 0).mapIso ei.symm))) a
      · refine (isGE_iff _ _).2 fun j _ => (homologyFunctor D j).map_isZero (F.map_isZero ?_)
        rw [IsZero.iff_id_eq_zero]
        exact ObjectProperty.hom_ext _ (((singleFunctor C 0).map_isZero (hlow i hi)).eq_of_src _ _)
    · let H' : Q.FullSubcategory := ⟨_, hs (hH b)⟩
      have := h b (hs (hH b))
      have h' : ((F.obj H')⟦-b⟧).IsGE (b + a) := TStructure.t.isGE_shift _ a (-b) (b + a) (by omega)
      let c : H'⟦-b⟧ ≅ ⟨_, hP₃⟩ := Q.ι.preimageIso
        (show Q.ι.obj (H'⟦-b⟧) ≅ T.obj₃ from (Q.ι.commShiftIso (-b)).app H' ≪≫ s.symm)
      let c' : (F.obj H')⟦-b⟧ ≅ F.obj ⟨_, hP₃⟩ := ((F.commShiftIso (-b)).app H').symm ≪≫ F.mapIso c
      have h₃ : (F.obj ⟨_, hP₃⟩).IsGE (b + a) := TStructure.t.isGE_of_iso c' _
      exact TStructure.t.isGE_of_ge (F.obj ⟨_, hP₃⟩) (n + a) (b + a) (by omega)

end DerivedCategory

end
