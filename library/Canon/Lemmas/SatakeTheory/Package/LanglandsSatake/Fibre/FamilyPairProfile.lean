import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPairMinimal

/-!
# The costalks of the fibre of a lowest truncation

Let the inverse image of a family `M` to a fibre be, up to a shift, a direct image whose
cohomology modules have with their duals the costalks of twisted pairs.  If the inverse image of
the lowest truncation of `M` is in degree `1` and that of the rest is in degrees at least `2`, the
former, shifted by one, is one of these cohomology modules, so has these costalks and so has its
dual.

## Main results

* `LanglandsSatake.exists_pull_lowest_shift_iso_pushHomology`
* `LanglandsSatake.hasPairCostalks_pull_lowest`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Opposite DerivedGeometry
  DerivedCategory

open ClassicalLanglands ClassicalLanglands.ProperComparison

open LanglandsStatement (MatrixRealisation)

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- **The fibre of a lowest truncation, shifted by one, is a cohomology module of the fibre.** -/
theorem exists_pull_lowest_shift_iso_pushHomology [IsAlgClosed k] {T T₀ S : SmoothVariety k}
    (i : T₀ ⟶ T) (π : S ⟶ T₀) {M L G : Hol.{w} T} {a : L ⟶ M} {b : M ⟶ G}
    {c : G ⟶ L⟦(1 : ℤ)⟧} (hd : Triangle.mk a b c ∈ distTriang _) (E : Hol.{w} S) (m : ℤ)
    (e₀ : (P.holPull i).obj M ≅ ((P.holPush π).obj E)⟦m⟧)
    (hL : ((P.holPull i).obj L).obj.IsLE 1) (hL' : ((P.holPull i).obj L).obj.IsGE 1)
    (hG : ((P.holPull i).obj G).obj.IsGE 2) :
    Nonempty (((P.holPull i).obj L)⟦(1 : ℤ)⟧ ≅ pushHomology (P := P) π E (m + 1)) := by
  let ι := (holonomicComplexes T₀.obj).ι
  let Δ := ι.mapTriangle.obj ((P.holPull i).mapTriangle.obj (Triangle.mk a b c))
  have hΔ : Δ ∈ distTriang _ := ι.map_distinguished _ ((P.holPull i).map_distinguished _ hd)
  have h₃ : Δ.obj₃.IsGE 2 := hG
  have : IsIso ((homologyFunctor _ 1).map Δ.mor₁) :=
    have := (HomologySequence.mono_homologyMap_mor₁_iff Δ hΔ 0 1 rfl).2
      ((isZero_of_isGE Δ.obj₃ 2 0 (by omega)).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₁_iff Δ hΔ 1).2
      ((isZero_of_isGE Δ.obj₃ 2 1 (by omega)).eq_of_tgt _ _)
    isIso_of_mono_of_epi _
  let h : (homologyFunctor _ 1).obj Δ.obj₁ ≅
      (homologyFunctor _ (m + 1)).obj ((P.holPush π).obj E).obj :=
    @asIso _ _ _ _ ((homologyFunctor _ 1).map Δ.mor₁) this ≪≫
      (homologyFunctor _ 1).mapIso (ι.mapIso e₀ ≪≫ (ι.commShiftIso m).app _) ≪≫
      ((homologyFunctor _ 0).shiftIso m 1 (m + 1) (by omega)).app _
  have : Δ.obj₁.IsGE 1 := hL'
  have : Δ.obj₁.IsLE 1 := hL
  obtain ⟨Y, ⟨eY⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Δ.obj₁ 1
  let y : Y ≅ (homologyFunctor _ (m + 1)).obj ((P.holPush π).obj E).obj :=
    ((singleFunctorCompHomologyFunctorIso _ 1).app Y).symm ≪≫
      (homologyFunctor _ 1).mapIso eY.symm ≪≫ h
  exact ⟨ι.preimageIso ((ι.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso eY ≪≫
    ((singleFunctors _).shiftIso 1 0 1 (by omega)).app Y ≪≫ (singleFunctor _ 0).mapIso y)⟩

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (B : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M M' : ℕ} {S : Finset ((X →+ ℤ) × (X →+ ℤ))}

attribute [local instance] smooth_ambientPair

/-- **The costalks of the fibre of a lowest truncation.** -/
theorem hasPairCostalks_pull_lowest {T' S' : SmoothVariety k} (i' : ambientPair ρ M M' ⟶ T')
    (π : S' ⟶ ambientPair ρ M M') (E : Hol.{w} S')
    (hprof : ∀ n : ℤ, HasPairCostalks ρ B P S (pushHomology (P := P) π E n) ∧
      HasPairCostalks ρ B P S ((P.holDual _).obj (op (pushHomology (P := P) π E n))))
    {K L G : Hol.{w} T'} {a : L ⟶ K} {b : K ⟶ G} {c : G ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk a b c ∈ distTriang _) (m : ℤ)
    (e₀ : (P.holPull i').obj K ≅ ((P.holPush π).obj E)⟦m⟧)
    (hL : ((P.holPull i').obj L).obj.IsLE 1) (hL' : ((P.holPull i').obj L).obj.IsGE 1)
    (hG : ((P.holPull i').obj G).obj.IsGE 2) :
    HasPairCostalks ρ B P S (((P.holPull i').obj L)⟦(1 : ℤ)⟧) ∧
      HasPairCostalks ρ B P S ((P.holDual _).obj (op (((P.holPull i').obj L)⟦(1 : ℤ)⟧))) := by
  obtain ⟨e⟩ := exists_pull_lowest_shift_iso_pushHomology i' π hd E m e₀ hL hL' hG
  exact ⟨hasPairCostalks_of_costalk_iso B ρ (hprof (m + 1)).1 fun x => ⟨(P.holPull x).mapIso e⟩,
    hasPairCostalks_of_costalk_iso B ρ (hprof (m + 1)).2 fun x =>
      ⟨(P.holPull x).mapIso ((P.holDual _).mapIso e.op).symm⟩⟩

end SatakePackage.LanglandsSatake

end
