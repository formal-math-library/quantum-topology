import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LeviForms
import Canon.Lemmas.MainEquivalence.CompactValues.Telescope
import Canon.Lemmas.MainEquivalence.LinearFunctions.DeterminantVector
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# Vectors and forms on the sheaves of representations

On the classifying stack of a reductive group, sections of the sheaf of a representation and maps to
the sheaf of an irreducible representation are split or zero.  A vector that a subgroup fixes gives
a section on the classifying stack of the subgroup.  The structure sheaf is compact, so a form on a
telescope is not zero on one of the terms.

## Main results

* `MainEquivalence.isSplitEpi_of_simple`: maps to the sheaf of an irreducible representation.
* `MainEquivalence.isSplitMono_section`: sections of the sheaf of a representation.
* `MainEquivalence.exists_section_of_graph`: highest weight vectors.
* `MainEquivalence.exists_map_comp_ne_zero_of_telescope`: forms on a telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Triangulated.CompactThick SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Functor.LaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [HopfAlgebra k B]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}
  {ηB : classifyingPoints k B ⟶ Y.obj}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

/-- The structure sheaf is the sheaf of the trivial representation. -/
theorem isRepresentationClass_unit (hη : IsClassifyingStack k B ηB) :
    IsRepresentationClass ηB (degreeZero (𝟙_ (FDComod.{u, u} k B)))
      (toSkeleton (𝟙_ (ColoursQCoh hm Y))) := by
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (c (degreeZero (𝟙_ (FDComod k B))))
  have h₁ : IsRepresentationClass ηB (degreeZero (𝟙_ (FDComod k B))) (sheafClass x) := hx ▸ hc _
  rwa [sheafClass_unit_eq_one hη h₁] at h₁

variable [Algebra.FiniteType k B]

/-- **Maps to the sheaf of an irreducible representation** of a reductive group, from the sheaf of
a representation, are split or zero. -/
theorem isSplitEpi_of_simple [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum B)]
    (hB : HopfAlgebra.IsReductive k B) (hη : IsClassifyingStack k B ηB)
    {V W : FDComod.{u, u} k B} [Simple W] {E F : ColoursQCoh hm Y}
    (hE : IsRepresentationClass ηB (degreeZero V) (toSkeleton E))
    (hF : IsRepresentationClass ηB (degreeZero W) (toSkeleton F)) {f : E ⟶ F} (hf : f ≠ 0) :
    IsSplitEpi f := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨e⟩ := hΨ V.toComod E hE
  obtain ⟨e'⟩ := hΨ W.toComod F hF
  obtain ⟨g, hg⟩ := Ψ.map_surjective (e.hom ≫ f ≫ e'.inv)
  have hg' : FDComod.ofHom g.1 g.2 ≠ 0 := fun h => hf (by
    have h₀ : g = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap h)
    rw [h₀, Ψ.map_zero] at hg
    simpa using congr(e.inv ≫ $hg ≫ e'.hom).symm)
  have := epi_of_nonzero_to_simple hg'
  have : TensorCat.IsSemisimple (FDComod.{u, u} k B) :=
    ⟨fun N => (hB.isActSemisimple N).isSemisimpleObject⟩
  obtain ⟨⟨s, hs⟩⟩ := TensorCat.IsSemisimple.isSplitEpi_of_epi (FDComod.ofHom g.1 g.2)
  obtain ⟨s', hs'⟩ : ∃ s' : W.toComod ⟶ V.toComod, s' ≫ g = 𝟙 _ :=
    ⟨(toComod k B).map s, Comod.hom_ext (congrArg FDComod.Hom.toLinearMap hs)⟩
  have h₃ : Ψ.map s' ≫ Ψ.map g = 𝟙 _ := by rw [← Ψ.map_comp, hs', Ψ.map_id]
  refine ⟨⟨e'.inv ≫ Ψ.map s' ≫ e.hom, ?_⟩⟩
  rw [hg] at h₃
  simpa using congr(e'.inv ≫ $h₃ ≫ e'.hom)

/-- **A vector that a subgroup fixes** is a section of the sheaf of the representation on the
classifying stack of the subgroup. -/
theorem exists_ne_zero_of_lTensor_coact {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ Z.obj} {π : H →ₐc[k] B} {f : Y ⟶ Z}
    (hη : IsClassifyingStack k B ηB) (hf : IsInducedClassifyingMap π ηB η f)
    {W : FDComod.{u, u} k H} {w : W} (hw₀ : w ≠ 0)
    (hw : (π : H →ₐ[k] B).toLinearMap.lTensor W (W.coact w) = w ⊗ₜ 1) {E : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero W) (toSkeleton E)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E, κ ≠ 0 := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨e⟩ := hΨ (𝟙_ (FDComod k B)).toComod (𝟙_ _) (isRepresentationClass_unit hη)
  let V : FDComod.{u, u} k B := FDComod.corestrictObj π.toCoalgHom W
  obtain ⟨e'⟩ := hΨ V.toComod ((pullbackColourMap hm f).obj E)
    ((toSkeleton_pullbackColourMap hm f E).symm ▸ hE.pullbackClass hf)
  obtain ⟨v, hv⟩ : ∃ v : (𝟙_ (FDComod k B)).toComod ⟶ V.toComod, Comod.Hom.toLinearMap v 1 = w :=
    have ⟨v, hv⟩ := exists_hom_of_coact_eq (M := V) hw
    ⟨(toComod k B).map v, hv⟩
  refine ⟨e.inv ≫ Ψ.map v ≫ e'.hom, fun h => hw₀ ?_⟩
  have h₁ : Ψ.map v = Ψ.map 0 := by
    rw [Ψ.map_zero]
    simpa using congr(e.hom ≫ $h ≫ e'.inv)
  exact hv.symm.trans (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (Ψ.map_injective h₁)) _)

/-- Sections of the sheaf of a representation of a reductive group are split or zero. -/
theorem isSplitMono_section [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum B)]
    (hB : HopfAlgebra.IsReductive k B) {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ Z.obj} {π : H →ₐc[k] B} {f : Y ⟶ Z}
    (hη : IsClassifyingStack k B ηB) (hf : IsInducedClassifyingMap π ηB η f)
    {W : FDComod.{u, u} k H} {E : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero W) (toSkeleton E)) {X : ColoursQCoh hm Y}
    (i : X ≅ (pullbackColourMap hm f).obj E) {κ : 𝟙_ _ ⟶ X} (hκ : κ ≠ 0) : IsSplitMono κ := by
  have h := isSplitMono_of_simple hB hη (isRepresentationClass_unit hη)
    (W := FDComod.corestrictObj π.toCoalgHom W) (F := (pullbackColourMap hm f).obj E)
    ((toSkeleton_pullbackColourMap hm f E).symm ▸ hE.pullbackClass hf) (f := κ ≫ i.hom)
    fun h => hκ (by rwa [← cancel_mono i.hom, Limits.zero_comp])
  exact ⟨⟨i.hom ≫ retraction (κ ≫ i.hom), (Category.assoc _ _ _).symm.trans (IsSplitMono.id _)⟩⟩

/-- **A highest weight vector** is a section of the sheaf of the twisted representation on the
classifying stack of a subgroup. -/
theorem exists_section_of_graph {H A : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A]
    [HopfAlgebra k A] {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {g : GroupLike k A}
    {η : classifyingPoints k (H ⊗[k] AddMonoidAlgebra k ℤ) ⟶ Z.obj} {f : Y ⟶ Z}
    (hη : IsClassifyingStack k B ηB) (hf : IsInducedClassifyingMap (ι.comp (graphHom π g)) ηB η f)
    {V : FDComod.{u, u} k H} {v : V} (hv : v ≠ 0) {n : ℕ}
    (hvg : (π : H →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ ((g ^ n : GroupLike k A) : A))
    {E : ColoursQCoh hm Z} (hE : IsRepresentationClass η (degreeZero (FDComod.externalTensor V
      (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton E)) {X : ColoursQCoh hm Y}
    (i : X ≅ (pullbackColourMap hm f).obj E) : ∃ w : 𝟙_ _ ⟶ X, w ≠ 0 := by
  have h := lTensor_graphHom_coact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (n : ℤ))
    (v := v) (by rw [zpow_natCast]; exact hvg)
  have h' := (LinearMap.lTensor_comp_apply _ (ι : A →ₐ[k] B).toLinearMap _ _).trans
    ((congrArg ((ι : A →ₐ[k] B).toLinearMap.lTensor _) h).trans
      ((LinearMap.lTensor_tmul _ _ _ _).trans (congrArg _ (map_one ι))))
  obtain ⟨w, hw⟩ := exists_ne_zero_of_lTensor_coact hη hf
    (fun h => hv (by simpa using congrArg (TensorProduct.rid k V) h)) h' hE
  exact ⟨w ≫ i.inv, fun h => hw (by rwa [← cancel_mono i.inv, Limits.zero_comp])⟩

attribute [local instance] hasCoproductsColours commShiftPullback isTriangulated_pullbackColourMap

/-- On a classifying stack a form on the inverse image of a telescope is not zero on a term if it is
not zero on a section. -/
theorem exists_map_comp_ne_zero_of_telescope [IsAlgClosed k] (hη : IsClassifyingStack k B ηB)
    (g : Y ⟶ Z) {W : ℕ → ColoursQCoh hm Z} {s : ∀ n, W n ⟶ W (n + 1)} {E : ColoursQCoh hm Z}
    {a : _ ⟶ E} {b : E ⟶ _}
    (hE : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang (ColoursQCoh hm Z))
    {α : (pullbackColourMap hm g).obj E ⟶ 𝟙_ _} {u : 𝟙_ _ ⟶ E}
    (hu : (pullbackColourMap hm g).map u ≫ α ≠ 0) : ∃ n, (pullbackColourMap hm g).map
      (Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a) ≫ α ≠ 0 := by
  let F := pullbackColourMap hm g
  have : Algebra.Smooth k B := HopfAlgebra.smooth_of_charZero
  have hU : factorsFiniteSums.{u} (ColoursQCoh hm Y) (𝟙_ _) :=
    (factorsFiniteSums_unit (DerivedGeometry.isPerfectArtinStack_of_isClassifyingStack hη)).2
  have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) g (ULift.{u} ℕ)
  obtain ⟨n, w, hw⟩ := exists_comp_telescope_eq
    (SatakeTheory.MainEquivalence.map_telescope_distinguished F hE) (fun f => hU _ f)
      (fun f => (factorsFiniteSums.{u} (ColoursQCoh hm Y)).le_shift (-1 : ℤ) _ hU _ f)
        (ε F ≫ F.map u)
  have h₁ : Sigma.ι (fun n : ULift.{u} ℕ => F.obj (W n.down)) ⟨n⟩ ≫
      (PreservesCoproduct.iso F fun n : ULift.{u} ℕ => W n.down).inv =
        F.map (Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  refine ⟨n, fun h => hu ?_⟩
  rw [← cancel_epi (ε F), comp_zero]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) hw.symm).trans ?_)
  rw [reassoc_of% h₁, ← F.map_comp, Category.assoc]
  exact (congrArg (w ≫ ·) h).trans comp_zero

end MainEquivalence

end
