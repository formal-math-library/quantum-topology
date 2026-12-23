import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedImages

/-!
# Direct images of products

Let `L` and `L'` be stacks, and `p₁`, `p₂` the maps from the local systems with values in `L × L'`
to those with values in `L` and in `L'`.  Integrals of products of representations of the two
factors at moving points, times inverse images along `p₂`, have direct images along `p₁` that are
integrals of products for `L`.

## Main results

* `SatakeTheory.MainEquivalence.isProductColour_of_isPushedClass`: integrals of one representation at
  each label are product colours.
* `SatakeTheory.MainEquivalence.isProductColour_directImage`: direct images from `L × L'`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori

open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Integrals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : Type*} [Category* A] (V : A ⥤ sheafColours W)

/-- The class of the value of a representation at a label. -/
theorem ColourProduct.toSkeleton_value {ι : Type u} (i : ι) (U : A) :
    toSkeleton ((ColourProduct.value (X := X) i U).colour V) = pullbackClass
      (prod.map (𝟙 (localSystems X W)) (entryPoint X i) ≫ universalMap X W)
        (toSkeleton (V.obj U)) := by
  rw [← restrictToTuple_entryValue]
  refine (toSkeleton_colourPullback _ _).trans ((congrArg _ (toSkeleton_colourPullback _ _)).trans
    ((pullbackClass_pullbackClass _ _ _).trans (congrArg (pullbackClass · _) ?_)))
  rw [← Category.assoc, ← restrictToTuple_spreadDiagonal, Category.assoc, spreadDiagonal_entryValue]

/-- Products of a crystal and of one representation at each label. -/
theorem ColourProduct.exists_toSkeleton_eq {ι : Type u} [Fintype ι] (U : ι → A)
    (d : SheafClasses (tuplesDeRham X ι)) : ∃ M : ColourProduct A X ι,
      toSkeleton (M.colour V) = valuesClass (universalMap X W) (fun i => toSkeleton (V.obj (U i))) *
        pullbackClass (prod.snd (localSystems X W) (tuplesDeRham X ι)) d := by
  classical
  suffices h : ∀ s : Finset ι, ∃ M : ColourProduct A X ι, toSkeleton (M.colour V) =
      (∏ i ∈ s, pullbackClass (prod.map (𝟙 (localSystems X W)) (entryPoint X i) ≫
        universalMap X W) (toSkeleton (V.obj (U i)))) *
          pullbackClass (prod.snd (localSystems X W) (tuplesDeRham X ι)) d from h Finset.univ
  refine fun s => s.induction_on ?_ fun i s hi ⟨M, hM⟩ => ⟨.tensor (.value i (U i)) M, ?_⟩
  · obtain ⟨D, rfl⟩ : ∃ D : sheafColours _, toSkeleton D = d := Quotient.exists_rep d
    exact ⟨.crystal D, (toSkeleton_colourPullback _ _).trans
      (by rw [Finset.prod_empty, one_mul]; rfl)⟩
  · rw [Finset.prod_insert hi, mul_assoc, ← hM, ← toSkeleton_value]
    exact Skeleton.toSkeleton_tensorObj _ _

/-- **Colours are integrals of products.** -/
theorem isProductColour_of_isPushedClass {m : ℕ} (U : Labels.{u} m → A)
    {d : SheafClasses (tuplesDeRham X (Labels.{u} m))}
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X W))}
    (h : IsPushedClass (prod.fst (localSystems X W) (tuplesDeRham X (Labels.{u} m)))
      (valuesClass (universalMap X W) (fun i => toSkeleton (V.obj (U i))) *
        pullbackClass (prod.snd (localSystems X W) (tuplesDeRham X (Labels.{u} m))) d)
      (toSkeleton ((toColours _).obj N))) : IsProductColour V N := by
  obtain ⟨M, hM⟩ := ColourProduct.exists_toSkeleton_eq V U d
  rw [← hM] at h
  obtain ⟨η, hη⟩ := h.exists_isUniversalArrowTo
  exact ⟨m, M, η, hη⟩

end Integrals

/-- Local systems with values in a product. -/
theorem isPullback_localSystemsMap_prod {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (L L' : Prestack k) :
    IsPullback (Hom.points (localSystemsMap X (prod.fst L L')))
      (Hom.points (localSystemsMap X (prod.snd L L'))) (localSystems X L).proj
        (localSystems X L').proj := by
  let e := localSystemsProdIso X L L'
  have h₁ : e.hom ≫ prod.fst _ _ = localSystemsMap X (prod.fst L L') :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  have h₂ : e.hom ≫ prod.snd _ _ = localSystemsMap X (prod.snd L L') :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  exact IsPullback.of_iso_pullback ⟨(Hom.points_proj _).trans (Hom.points_proj _).symm⟩
    ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e) (congrArg Hom.points h₁)
      (congrArg Hom.points h₂)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {L L' : Prestack k} {A : Type*} [Category* A] {V : A ⥤ sheafColours L}

/-- Values in exterior products. -/
theorem valuesClass_prod {ι : Type u} [Fintype ι] (v : ι → SheafClasses L)
    (w : ι → SheafClasses L') :
    valuesClass (universalMap X (prod L L')) (fun i => pullbackClass (prod.fst L L') (v i) *
      pullbackClass (prod.snd L L') (w i)) =
      pullbackClass (prod.map (localSystemsMap X (prod.fst L L')) (𝟙 _))
        (valuesClass (universalMap X L) v) *
      pullbackClass (prod.map (localSystemsMap X (prod.snd L L')) (𝟙 _))
        (valuesClass (universalMap X L') w) := by
  rw [← valuesClass_prodMap, ← valuesClass_prodMap, prodMap_localSystemsMap_universal,
    prodMap_localSystemsMap_universal, valuesClass_comp, valuesClass_comp]
  exact (Finset.prod_congr rfl fun i _ => map_mul _ _ _).trans Finset.prod_mul_distrib

/-- **Direct images of colours on a product**, times inverse images from the second factor. -/
theorem isProductColour_directImage [IsProper X.hom] (hL : IsPerfectArtinStack (localSystems X L))
    (hL' : IsPerfectArtinStack (localSystems X L'))
    (hP : IsPerfectArtinStack (localSystems X (prod L L')))
    {R : sheafColours (localSystems X (prod L L')) ⥤ sheafColours (localSystems X L)}
    (adj : LanglandsSpectral.colourPullback (localSystemsMap X (prod.fst L L')) ⊣ R) {m : ℕ}
    (U : Labels.{u} m → A) {w : Labels.{u} m → SheafClasses L'}
    {d : SheafClasses (tuplesDeRham X (Labels.{u} m))}
    {E : sheafColours (localSystems X (prod L L'))}
    (h : IsPushedClass (prod.fst (localSystems X (prod L L')) (tuplesDeRham X (Labels.{u} m)))
      (valuesClass (universalMap X (prod L L')) (fun i => pullbackClass (prod.fst L L')
        (toSkeleton (V.obj (U i))) * pullbackClass (prod.snd L L') (w i)) *
          pullbackClass (prod.snd _ _) d) (toSkeleton E)) (K : sheafColours (localSystems X L'))
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X L))}
    (e : Nonempty ((toColours _).obj N ≅
      R.obj (E ⊗ (LanglandsSpectral.colourPullback (localSystemsMap X (prod.snd L L'))).obj K))) :
    IsProductColour V N := by
  have hT := isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := localSystems X (prod L L')) X
    (Labels.{u} m)
  have h₁ := h.mul_pullback hT (leftFibrations_points_prodFst _ _) (q := 𝟙 _) (r := 𝟙 _)
    (b := prod.fst _ _) (IsPullback.id_vert _).flip
    (pullbackClass (localSystemsMap X (prod.snd L L')) (toSkeleton K))
  rw [RankOne.DerivedPoint.pullbackClass_id_apply, RankOne.DerivedPoint.pullbackClass_id_apply,
    valuesClass_prod, pullbackClass_pullbackClass] at h₁
  have h₂ : toSkeleton (E ⊗ (LanglandsSpectral.colourPullback
      (localSystemsMap X (prod.snd L L'))).obj K) = toSkeleton E *
        pullbackClass (localSystemsMap X (prod.snd L L')) (toSkeleton K) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
  rw [← h₂] at h₁
  obtain ⟨d', h'⟩ := exists_isPushedClass_directImage (isPullback_localSystemsMap_prod X L L') hP hL
    hL' (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X (Labels.{u} m)) adj
      (a := valuesClass (universalMap X L) fun i => toSkeleton (V.obj (U i)))
      (b := valuesClass (universalMap X L') w * pullbackClass (prod.snd _ _) d *
        pullbackClass (prod.fst _ _) (toSkeleton K)) (by
    rw [map_mul, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.map_snd,
      prod.map_fst, Category.comp_id, ← mul_assoc, ← mul_assoc]
    exact h₁)
  refine isProductColour_of_isPushedClass V U (d := d') ?_
  rwa [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 e]

end SatakeTheory.MainEquivalence
