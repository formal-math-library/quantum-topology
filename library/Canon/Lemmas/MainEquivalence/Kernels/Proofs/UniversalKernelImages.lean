import Canon.Lemmas.MainEquivalence.Kernels.DualImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImagePush
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelTensor
import Canon.Lemmas.MainEquivalence.Kernels.Transposes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Direct images of universal arrows to products with a kernel

Let `A` be a perfect stack and `K` a sheaf on `L × V` with a dual.  Direct images along `A` keep
universal arrows to the restrictions of products with `K`.

## Main result

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_kernelTensor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

/-- **Universal arrows to tensor products** with an object with a dual have universal transposes. -/
theorem CategoryTheory.Functor.isUniversalArrowTo_tensorRight_iff {C D : Type*} [Category* C]
    [MonoidalCategory C] [Category* D] {r : D ⥤ C} {K' K N : C} [ExactPairing K' K] {G : D}
    {v : N ⟶ r.obj G ⊗ K} : (r ⋙ tensorRight K).IsUniversalArrowTo v ↔
      r.IsUniversalArrowTo ((tensorRightHomEquiv N K' K _).symm v) := by
  rw [← IsUniversalArrowTo.comp_iff ((tensorRightAdjunction K' K).isUniversalArrowTo_unit N)]
  refine iff_of_eq (congrArg _ (Eq.trans ?_ ((tensorRightAdjunction K' K).homEquiv_unit _ _ _)))
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv, Equiv.apply_symm_apply]

/-- Isomorphisms of equal functors. -/
theorem CategoryTheory.exists_eqToIso_hom_app {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F = G) (M : C) : ∃ h, (eqToIso e).hom.app M = eqToHom h :=
  ⟨_, eqToHom_app e M⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A L T V W : Prestack k} {q : V ⟶ T}
  {K : sheafColours (prod L V)} {f : W ⟶ V} {M : sheafColours W}

/-- **Direct images keep universal arrows to products with a kernel.** -/
theorem isUniversalArrowTo_kernelTensor (hA : IsPerfectArtinStack A) (K' : sheafColours (prod L V))
    [ExactPairing K' K] (hf : IsUniversallyLeftAdjointable (f ≫ q)) {R : sheafColours (prod A W)}
    {G : sheafColours (prod A (prod L T))}
    {w : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶
      (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj ((kernelTensorOver q K A).obj G)}
    (hw : (kernelTensorOver q K A ⋙
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).IsUniversalArrowTo w)
    {a : (colourPullback (prod.snd A W)).obj M ⟶ R} (ha : IsDirectImage _ a)
    {G₀ : sheafColours (prod L T)} {b : (colourPullback (prod.snd A (prod L T))).obj G₀ ⟶ G}
    (hb : IsDirectImage _ b) {v : (colourPullback (prod.snd L W)).obj M ⟶
      (colourPullback (prod.map (𝟙 L) f)).obj ((kernelTensor q K).obj G₀)}
    (hv : (colourPullback (prod.snd A (prod L W))).map v ≫
          MainEquivalence.pullImage (u := prod.map (𝟙 A) (prod.map (𝟙 L) f))
            (p := prod.snd A (prod L V)) (p' := prod.snd A (prod L W))
            (v := prod.map (𝟙 L) f) (prod.map_snd _ _) (kernelImage q K b) =
        MainEquivalence.pullImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
          (p' := prod.snd A (prod L W)) (v := prod.snd L W) (prod.map_snd _ _) a ≫ w) :
    (kernelTensor q K ⋙ colourPullback (prod.map (𝟙 L) f)).IsUniversalArrowTo v := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_colourPullback_square (prod.map_snd (𝟙 A) (prod.map (𝟙 L) f)).symm
  have e : colourPullback (prod.map (𝟙 L) (f ≫ q)) =
      colourPullback (prod.map (𝟙 L) q) ⋙ colourPullback (prod.map (𝟙 L) f) := by
    rw [← colourPullback_comp rfl, prod.map_id_comp]
  have e' : colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f ≫ q))) =
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) q)) ⋙
        colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f)) := by
    rw [← colourPullback_comp rfl, prod.map_id_comp, prod.map_id_comp]
  obtain ⟨E, E', h⟩ := Functor.Monoidal.exists_tensorRight_iso (exists_eqToIso_hom_app e)
    (N := colourPullback (prod.snd A (prod L T))) (exists_eqToIso_hom_app e')
    (fun M => ⟨_, hκ' M⟩) K
  let K₁ := (colourPullback (prod.map (𝟙 L) f)).obj K
  let K₁' := (colourPullback (prod.map (𝟙 L) f)).obj K'
  let _ : ExactPairing K₁' K₁ := Functor.Monoidal.mapExactPairing _ K' K
  let P := colourPullback (prod.snd A (prod L W))
  let _ : ExactPairing (P.obj K₁') (P.obj K₁) := Functor.Monoidal.mapExactPairing _ K₁' K₁
  have hw' := Functor.isUniversalArrowTo_tensorRight_iff (K' := P.obj K₁').1
    ((Functor.IsUniversalArrowTo.comp_iso_iff E' w).2 hw)
  refine (Functor.IsUniversalArrowTo.comp_iso_iff E v).1
    (Functor.isUniversalArrowTo_tensorRight_iff (K' := K₁').2 ?_)
  have hα := IsDirectImage.pullImage hA (prod.snd L W) ha
  have ha' : IsDirectImage (prod.snd A (prod L W)) _ :=
    letI := BraidedCategory.exactPairing_swap K₁' K₁
    Functor.bijective_map_comp_whiskerRight P hα K₁ K₁'
  have hr : IsUniversallyLeftAdjointable (prod.map (𝟙 L) (f ≫ q)) :=
    isUniversallyLeftAdjointable_of_isPullback (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.{u + 1}.rlp) (LanglandsTheory.isPullback_points_prodSnd L T).flip
        L.property) (Tori.isPullback_prodMap_id L (f ≫ q)).flip hf
  refine IsDirectImage.isUniversalArrowTo hA hr hw' ha' hb ?_
  refine (Functor.Monoidal.tensorRightHomEquiv_symm_square_iff P).2 ?_
  have h₁ := colourPullback_obj_eq (prod.map_snd (𝟙 A) (prod.map (𝟙 L) (f ≫ q))) G₀
  have h₂ := colourPullback_obj_eq (prod.map_snd (𝟙 A) (prod.map (𝟙 L) q)) G₀
  have h₃ := colourPullback_obj_eq (prod.map_snd (𝟙 A) (prod.map (𝟙 L) f))
    ((kernelTensor q K).obj G₀)
  have h' := h b h₁.symm h₂.symm h₃.symm
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (P.map v ≫ ·) h').trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E'.hom.app G) hv).trans
    (Category.assoc _ _ _))

end SatakeTheory.MainEquivalence

end
