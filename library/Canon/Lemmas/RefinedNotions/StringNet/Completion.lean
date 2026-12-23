import Canon.Lemmas.TensorCat.TubeCenterEquivalence

/-!
# Equivalences with the pseudo-abelian completion

## Main results

* `RefinedNotions.StringNet.exists_completion_equivalence`: a fully faithful additive functor to a
  pseudo-abelian category of which every object is a retract of a value extends to an equivalence.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents TensorCat

universe v₁ v₂ u₁ u₂

namespace RefinedNotions.StringNet

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {E : Type u₂} [Category.{v₂} E]
  [Preadditive E] [HasFiniteBiproducts E] (G : A ⥤ E) [G.Additive]

/-- The extension of a functor to finite direct sums restricts to the functor. -/
noncomputable def embeddingCompMatExtension : Mat_.embedding A ⋙ matExtension G ≅ G :=
  NatIso.ofComponents (fun X =>
    { hom := biproduct.π (fun _ : PUnit => G.obj X) ⟨⟩
      inv := biproduct.ι (fun _ : PUnit => G.obj X) ⟨⟩
      hom_inv_id := (Fintype.sum_unique fun j : PUnit => biproduct.π (fun _ : PUnit => G.obj X) j ≫
        biproduct.ι (fun _ : PUnit => G.obj X) j).symm.trans biproduct.total
      inv_hom_id := biproduct.ι_π_self _ _ })
    fun {X _} f => (biproduct.matrix_π (fun _ _ : PUnit => G.map f) ⟨⟩).trans
      (biproduct.hom_ext' _ _ fun _ => (biproduct.ι_desc ..).trans
        (biproduct.ι_π_self_assoc (fun _ : PUnit => G.obj X) _ _).symm)

/-- **A fully faithful functor of which every object is a retract** of a value extends to an
equivalence of the pseudo-abelian completion. -/
theorem exists_completion_equivalence [IsIdempotentComplete E] [G.Full] [G.Faithful]
    (hG : ∀ Y : E, ∃ (X : A) (i : Y ⟶ G.obj X) (π : G.obj X ⟶ Y), i ≫ π = 𝟙 Y) :
    ∃ K : E ≌ Karoubi (Mat_ A),
      Nonempty (G ⋙ K.functor ≅ Mat_.embedding A ⋙ toKaroubi (Mat_ A)) := by
  let F : Karoubi (Mat_ A) ⥤ E := (functorExtension (Mat_ A) E).obj (matExtension G)
  have : F.IsEquivalence := functorExtension_obj_isEquivalence (matExtension G)
    (exists_retract_matExtension G hG)
  let e : (Mat_.embedding A ⋙ toKaroubi (Mat_ A)) ⋙ F ≅ G :=
    Functor.isoWhiskerLeft (Mat_.embedding A) (toKaroubiCompFunctorExtensionObjIso _) ≪≫
      embeddingCompMatExtension G
  exact ⟨F.asEquivalence.symm, ⟨Functor.isoWhiskerRight e.symm F.inv ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding A ⋙ toKaroubi (Mat_ A)) F.asEquivalence.unitIso.symm⟩⟩

end RefinedNotions.StringNet
