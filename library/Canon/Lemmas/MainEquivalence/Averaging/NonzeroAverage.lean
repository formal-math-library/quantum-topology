import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.LanglandsSatake.InvariantAlong.AmbientSubobjects
import Canon.Lemmas.MainEquivalence.Averaging.SphericalAverage
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProperSmooth

/-!
# Averages that are not zero

The average of a complex on the lattice ambient under the jets is not zero as soon as the complex
receives a non-zero map from a complex whose inverse images along the action and the projection
agree.

## Main results

* `SatakeTheory.MainEquivalence.not_isZero_jetAverage`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  DerivedGeometry
open ClassicalLanglands.ProperComparison

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The inverse image along a map with a section is faithful on bounded complexes. -/
theorem eq_zero_of_derivedInverseImage_map (a : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ a = 𝟙 Y)
    {V K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hV : DerivedCategory.TStructure.t.bounded V) (hK : DerivedCategory.TStructure.t.bounded K)
    {φ : V ⟶ K} (hφ : (derivedInverseImage a).map φ = 0) : φ = 0 := by
  let θ : DerivedCategory.TStructure.t.bounded.ι ⋙ derivedInverseImage a ⋙ derivedInverseImage s ≅
      DerivedCategory.TStructure.t.bounded.ι :=
    derivedInverseImageCompIso s a ≪≫ eqToIso (by rw [h]) ≪≫ derivedInverseImageIdIso Y
  have h₀ := θ.hom.naturality (X := ⟨V, hV⟩) (Y := ⟨K, hK⟩) (ObjectProperty.homMk φ)
  have h₁ : (derivedInverseImage s).map ((derivedInverseImage a).map φ) = 0 := by
    rw [hφ, Functor.map_zero]
  exact (cancel_epi (θ.hom.app ⟨V, hV⟩)).1 (h₀.symm.trans (((congrArg (· ≫ _) h₁).trans
    zero_comp).trans comp_zero.symm))

/-- **Direct images that are not zero.** Let `a` and `p` be smooth with one inverse image of `V`.
If `p_* a^* K` is zero, every map from `V` to `K` has inverse image zero along `a`. -/
theorem derivedInverseImage_map_eq_zero_of_isZero [IsAlgClosed k] (a p : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d p.left]
    {V K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hV : Nonempty ((derivedInverseImage a).obj V ≅ (derivedInverseImage p).obj V))
    (hK : DerivedCategory.TStructure.t.minus ((derivedInverseImage a).obj K))
    (h : IsZero ((directImage p).obj ((derivedInverseImage a).obj K))) (φ : V ⟶ K) :
    (derivedInverseImage a).map φ = 0 := by
  have : Smooth p.left := SmoothOfRelativeDimension.smooth d p.left
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  obtain ⟨e⟩ := SixOperations.nonempty_minus_derivedSheafHom_iso_directImage p d
  obtain ⟨i⟩ := hV
  let G := DerivedCategory.kInjectiveDerived (transferBimodule p).sheafHom
  have hG : IsZero (G.obj ((derivedInverseImage a).obj K)) :=
    IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ (d : ℤ)) _
      (h.of_iso (e.app ⟨_, hK⟩))
  have hz : i.inv ≫ (derivedInverseImage a).map φ = 0 :=
    ((derivedInverseImageAdjunction p).homEquiv _ _).injective (hG.eq_of_tgt _ _)
  exact (cancel_epi i.inv).1 (hz.trans comp_zero.symm)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] [IsDomain H] (ρ : MatrixRealisation k H) (N : ℕ)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {V : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}

/-- **The average is not zero** if some invariant module has a non-zero map to a shift of the
complex. -/
theorem not_isZero_jetAverage (hV : IsHolonomicDModule V)
    (hinv : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) V)
    (hK : holonomicComplexes (ρ.latticeAmbient N k) K) {n : ℤ}
    {φ : (DerivedCategory.singleFunctor _ 0).obj V ⟶ K⟦n⟧} (hφ : φ ≠ 0) :
    ¬ IsZero ((jetAverage ρ N).obj K) := by
  intro h
  have := (jetSource ρ N).property.1
  have := (ambientVariety ρ N).property.1
  let a := ρ.ambientAction N
  let p := ρ.ambientProjection N (JetAlgebra k H (2 * N))
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * N)
  have : SmoothOfRelativeDimension d p.left := smoothOfRelativeDimension_projection ρ N _ hd
  have : SmoothOfRelativeDimension d a.left := smoothOfRelativeDimension_familyAction ρ N hd _ _
  have : Smooth a.left := SmoothOfRelativeDimension.smooth d a.left
  have : Smooth p.left := SmoothOfRelativeDimension.smooth d p.left
  have h' : IsZero ((derivedInverseImage a ⋙ directImage p).obj (K⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero h).of_iso
      (((derivedInverseImage a ⋙ directImage p).commShiftIso n).app K)
  have hK' := (holonomicComplexes (ρ.latticeAmbient N k)).le_shift n _ hK
  obtain ⟨i⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a p hV.1.1 hinv
  have h₁ : Nonempty ((derivedInverseImage a).obj ((DerivedCategory.singleFunctor _ 0).obj V) ≅
      (derivedInverseImage p).obj ((DerivedCategory.singleFunctor _ 0).obj V)) :=
    ⟨(nonempty_derivedInverseImage_single_iso a V).some ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso i ≪≫
        (nonempty_derivedInverseImage_single_iso p V).some.symm⟩
  exact hφ (eq_zero_of_derivedInverseImage_map a
    (ρ.jetSlice N (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * N))) (jetSlice_unitArc_action ρ N)
      (holonomicComplexes_single _ hV).1 hK'.1 (derivedInverseImage_map_eq_zero_of_isZero a p d h₁
        (holonomicComplexes_derivedInverseImage_of_smooth a hK').1.2 h' φ))

end SatakeTheory.MainEquivalence

end
