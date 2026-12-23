import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalFirst

/-!
# Maps of a total complex into its image under a functor

Natural maps of the summands of the total complex of `F` on a bounded complex `A` into the images
under an additive functor `S` of those on a bounded complex `A'`, compatible with the
differentials of `A` and `A'`, give a map of total complexes.

## Main definitions

* `BoundedTotal.into`: the map of total complexes.

## Main results

* `BoundedTotal.into_ext`: maps out of a total complex are determined on the summands;
* `BoundedTotal.mapFirst_zero`: the zero map gives the zero map.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.BoundedTotal

variable {C₁ C₂ C : Type*} [Category C₁] [Category C₂] [Category C] [Preadditive C₁]
  [Preadditive C₂] [Preadditive C] [HasFiniteBiproducts C]
  (F : C₁ ⥤ C₂ ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  {A A' : CochainComplex C₁ ℤ} {J : Finset ℤ}

/-- Maps of complexes out of a total complex are equal if they are equal on all summands. -/
lemma into_ext {K : CochainComplex C₂ ℤ} {Z : CochainComplex C ℤ} {f g : total F A J K ⟶ Z}
    (h : ∀ j m k : ℤ, j ∈ J → j + m = k →
      incl F A J K j m k ≫ f.f k = incl F A J K j m k ≫ g.f k) : f = g :=
  HomologicalComplex.hom_ext _ _ fun k => hom_ext F fun j m hj hm => h j m k hj hm

variable (S : C ⥤ C) [S.Additive] (J) (φ : ∀ j, F.obj (A.X j) ⟶ F.obj (A'.X j) ⋙ S)
  (hφ : ∀ j, F.map (A.d j (j + 1)) ≫ φ (j + 1) =
    φ j ≫ Functor.whiskerRight (F.map (A'.d j (j + 1))) S)

/-- The map on one term. -/
def intoTerm (K : CochainComplex C₂ ℤ) (k : ℤ) :
    (total F A J K).X k ⟶ S.obj ((total F A' J K).X k) :=
  biproduct.desc fun j : J => (φ j).app (K.X (k - j)) ≫ S.map (incl F A' J K j (k - j) k)

lemma incl_intoTerm (K : CochainComplex C₂ ℤ) {j m k : ℤ} (h : j + m = k) :
    incl F A J K j m k ≫ intoTerm F J S φ K k =
      (φ j).app (K.X m) ≫ S.map (incl F A' J K j m k) := by
  by_cases hj : j ∈ J
  · obtain rfl : m = k - j := by omega
    rw [incl_eq_ι F K k ⟨j, hj⟩]
    exact biproduct.ι_desc _ _
  · rw [incl_of_notMem F K hj, incl_of_notMem F K hj, S.map_zero, zero_comp, comp_zero]

include hφ in
/-- The map of total complexes of natural maps of the summands. -/
def into (K : CochainComplex C₂ ℤ) :
    total F A J K ⟶ (S.mapHomologicalComplex _).obj (total F A' J K) where
  f := intoTerm F J S φ K
  comm' := by
    rintro k _ rfl
    refine hom_ext F fun j m hj h => ?_
    show incl F A J K j m k ≫ intoTerm F J S φ K k ≫ S.map ((total F A' J K).d k (k + 1)) =
      incl F A J K j m k ≫ (total F A J K).d k (k + 1) ≫ intoTerm F J S φ K (k + 1)
    rw [← Category.assoc, incl_intoTerm F J S φ K h, Category.assoc, ← S.map_comp,
      incl_d F K hj h, ← Category.assoc (incl F A J K j m k), incl_d F K hj h]
    rw [Units.smul_def, Units.smul_def, Preadditive.add_comp, Preadditive.zsmul_comp,
      S.map_add, S.map_zsmul, Preadditive.comp_add, Preadditive.comp_zsmul, Category.assoc,
      Category.assoc, incl_intoTerm F J S φ K (show j + (m + 1) = k + 1 by omega),
      incl_intoTerm F J S φ K (show j + 1 + m = k + 1 by omega), S.map_comp, S.map_comp]
    refine congrArg₂ (fun a b => a + (m.negOnePow : ℤ) • b) ?_ ?_
    · exact (((φ j).naturality_assoc _ _).symm)
    · exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (congrArg (fun t => t.app (K.X m)) (hφ j))).symm.trans
          (Category.assoc _ _ _)))

include hφ in
lemma incl_mapFirst_into {A'' : CochainComplex C₁ ℤ} (hA : ∀ j ∉ J, IsZero (A''.X j))
    (hA' : ∀ j ∉ J, IsZero (A.X j)) (f : A'' ⟶ A) (K : CochainComplex C₂ ℤ) {j m k : ℤ}
    (h : j + m = k) :
    incl F A'' J K j m k ≫ (mapFirst F hA hA' f K ≫ into F J S φ hφ K).f k =
      ((F.map (f.f j)).app (K.X m) ≫ (φ j).app (K.X m)) ≫ S.map (incl F A' J K j m k) := by
  show incl F A'' J K j m k ≫ mapTerm F J J f K k ≫ intoTerm F J S φ K k = _
  rw [← Category.assoc, incl_mapTerm F hA f K h, Category.assoc, incl_intoTerm F J S φ K h,
    Category.assoc]

omit hφ in
lemma incl_map_commuteIso_inv (S₂ : C₂ ⥤ C₂) [S₂.PreservesZeroMorphisms]
    (α : ∀ X, F.obj X ⋙ S ≅ S₂ ⋙ F.obj X)
    (hα : ∀ {X X' : C₁} (a : X ⟶ X') (Y : C₂),
      S.map ((F.map a).app Y) ≫ (α X').hom.app Y = (α X).hom.app Y ≫ (F.map a).app (S₂.obj Y))
    {K : CochainComplex C₂ ℤ} (f : K ⟶ (S₂.mapHomologicalComplex _).obj K) {j m k : ℤ}
    (h : j + m = k) :
    incl F A J K j m k ≫ (map F f ≫ (commuteIso F S₂ S α hα K).inv).f k =
      ((F.obj (A.X j)).map (f.f m) ≫ (α (A.X j)).inv.app (K.X m)) ≫
        S.map (incl F A J K j m k) := by
  by_cases hj : j ∈ J
  · obtain rfl : m = k - j := by omega
    rw [HomologicalComplex.comp_f, ← Category.assoc, incl_map F f h, Category.assoc,
      incl_eq_ι F _ k ⟨j, hj⟩, incl_eq_ι F K k ⟨j, hj⟩]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (biproduct.ι_desc _ _)
  · rw [incl_of_notMem F K hj, zero_comp, S.map_zero, comp_zero]
    rfl

omit hφ in
lemma mapFirst_zero {J' : Finset ℤ} (hA : ∀ j ∉ J, IsZero (A.X j))
    (hA' : ∀ j ∉ J', IsZero (A'.X j)) (K : CochainComplex C₂ ℤ) :
    mapFirst F hA hA' (0 : A ⟶ A') K = 0 :=
  into_ext F fun j m k _ h => by
    refine (incl_mapTerm F hA 0 K h).trans ?_
    simp

end Canon.BoundedTotal

end
