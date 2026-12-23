import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Truncations of complexes to one degree

The truncation of a complex to one degree is its homology there, as a functor.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_truncLTι`: homology in low degrees.
* `DerivedCategory.isIso_homologyFunctor_map_truncGEπ`: homology in high degrees.
* `DerivedCategory.nonempty_truncGELE_iso_comp`: truncation to one degree.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Functor

/-- A functor with values in the image of a fully faithful functor with a retraction. -/
theorem nonempty_iso_comp_of_essImage {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {S : E ⥤ D} [S.Full] [S.Faithful] {H : D ⥤ E} (r : S ⋙ H ≅ 𝟭 E) {F : C ⥤ D}
    (hF : ∀ X, S.essImage (F.obj X)) : Nonempty (F ≅ F ⋙ H ⋙ S) := by
  let G : C ⥤ E := S.essImage.lift F hF ⋙ S.toEssImage.inv
  let i : G ⋙ S ≅ F := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (S.essImage.lift F hF)
    S.toEssImage.asEquivalence.counitIso) S.essImage.ι
  exact ⟨i.symm ≪≫ Functor.isoWhiskerLeft G (Functor.isoWhiskerRight r.symm S) ≪≫
    Functor.isoWhiskerRight i (H ⋙ S)⟩

end CategoryTheory.Functor

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Truncation from above does not change the homology in low degrees. -/
theorem isIso_homologyFunctor_map_truncLTι (X : DerivedCategory C) {m n : ℤ} (h : m < n) :
    IsIso ((homologyFunctor C m).map ((TStructure.t.truncLTι n).app X)) := by
  have h₁ := TStructure.t.triangleLTGE_distinguished n X
  let G := (TStructure.t.truncGE n).obj X
  have : G.IsGE n := TStructure.t.isGE_truncGE_obj _ _ _ le_rfl
  have : Epi ((homologyFunctor C m).map ((TStructure.t.truncLTι n).app X)) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ h₁ m).2
      ((isZero_of_isGE G n m h).eq_of_tgt _ _)
  have : Mono ((homologyFunctor C m).map ((TStructure.t.truncLTι n).app X)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ h₁ (m - 1) m).2
      ((isZero_of_isGE G n (m - 1) (by lia)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- Truncation from below does not change the homology in high degrees. -/
theorem isIso_homologyFunctor_map_truncGEπ (X : DerivedCategory C) {m n : ℤ} (h : n ≤ m) :
    IsIso ((homologyFunctor C m).map ((TStructure.t.truncGEπ n).app X)) := by
  have h₁ := TStructure.t.triangleLTGE_distinguished n X
  let G := (TStructure.t.truncLT n).obj X
  have : G.IsLE (n - 1) := TStructure.t.isLE_truncLT_obj _ _ _
  have : Epi ((homologyFunctor C m).map ((TStructure.t.truncGEπ n).app X)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ h₁ m (m + 1)).2
      ((isZero_of_isLE G (n - 1) (m + 1) (by lia)).eq_of_tgt _ _)
  have : Mono ((homologyFunctor C m).map ((TStructure.t.truncGEπ n).app X)) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _ h₁ m).2
      ((isZero_of_isLE G (n - 1) m (by lia)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

variable (C) in
/-- **Truncation to one degree is homology**, naturally. -/
theorem nonempty_truncGELE_iso_comp (m : ℤ) : Nonempty
    (TStructure.t.truncGELE m m ≅ homologyFunctor C m ⋙ singleFunctor C m) := by
  obtain ⟨e⟩ := Functor.nonempty_iso_comp_of_essImage (singleFunctorCompHomologyFunctorIso C m)
    (F := TStructure.t.truncGELE m m) fun X => by
      obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
        ((TStructure.t.truncGELE m m).obj X) m
      exact ⟨Y, ⟨e.symm⟩⟩
  have i₁ : IsIso (Functor.whiskerRight (TStructure.t.truncLEι m) (homologyFunctor C m)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X => isIso_homologyFunctor_map_truncLTι X (lt_add_one m)
  have i₂ : IsIso (Functor.whiskerRight (Functor.whiskerLeft (TStructure.t.truncLE m)
      (TStructure.t.truncGEπ m)) (homologyFunctor C m)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X => isIso_homologyFunctor_map_truncGEπ _ le_rfl
  exact ⟨e ≪≫ Functor.isoWhiskerRight ((@asIso _ _ _ _ _ i₂).symm ≪≫ @asIso _ _ _ _ _ i₁)
    (singleFunctor C m)⟩

end DerivedCategory
