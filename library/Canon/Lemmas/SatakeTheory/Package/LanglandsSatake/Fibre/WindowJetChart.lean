import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapModule

/-!
# The chart of a pair of windows by lattices and jets

`(L, η, Γ) ↦ (L, η (Γ Λ₀))` forgets the jets after an automorphism of its source, so it is a base
change of the jets. At a point of the parameters the multiplication of a family is an automorphism
of the windows followed by the composition of graphs, so it is smooth.

## Main results

* `LanglandsSatake.exists_isPullback_jetChart`
* `LanglandsSatake.smoothOfRelativeDimension_jetChart`
* `LanglandsSatake.smooth_pairSlice_familyMult`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

/-- Moving the last of three factors by a shear over the middle one is an isomorphism. -/
theorem exists_iso_lift_shear {C : Type*} [Category C] [HasBinaryProducts C] {X J A A' : C}
    (g : A' ≅ A) (sh : J ⨯ A ≅ J ⨯ A) :
    ∃ e : (X ⨯ J) ⨯ A' ≅ (X ⨯ J) ⨯ A,
      e.hom ≫ prod.map prod.fst (𝟙 A) = prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g.hom) ≫ sh.hom ≫ prod.snd) := by
  refine ⟨prod.mapIso (Iso.refl _) g ≪≫ Limits.prod.associator X J A ≪≫
    prod.mapIso (Iso.refl _) sh ≪≫ (Limits.prod.associator X J A).symm, ?_⟩
  refine Limits.prod.hom_ext ?_ ?_
  · simp
  · simp [prod.comp_lift_assoc]

variable {k : Type u} [Field k]

/-- Forgetting a factor is a base change of it, on any spelling of the products. -/
theorem isPullback_map_fst_factor (A C B : SmoothVariety k)
    {A' C' B' : Over (Spec (CommRingCat.of k))} (hA : A.obj = A') (hC : C.obj = C')
    (hB : B.obj = B') :
    IsPullback (prod.map (prod.fst : A' ⨯ C' ⟶ A') (𝟙 B')).left
      ((prod.fst : (A' ⨯ C') ⨯ B' ⟶ _) ≫ prod.snd).left (A' ⨯ B').hom C'.hom := by
  subst hA hC hB
  exact isPullback_forget_factor A C B

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (N a : ℕ)

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- **The chart is a base change of the jets.** -/
theorem exists_isPullback_jetChart :
    ∃ q, IsPullback (prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ graphLattice ρ 0 a) ≫ jetAction ρ a) :
      (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶
        ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left q
      (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * a))))) := by
  have := isIso_graphLattice_zero ρ a
  obtain ⟨sh, -, h₂, -⟩ := exists_jetShear ρ a
  obtain ⟨e, he⟩ := exists_iso_lift_shear (X := ρ.latticeAmbient N k)
    (J := affineJetScheme k H (2 * a)) (asIso (graphLattice ρ 0 a)) sh
  have h := isPullback_map_fst_factor (ambientVariety ρ N) (jetVariety k H a) (ambientVariety ρ a)
    (A' := ρ.latticeAmbient N k) (C' := affineJetScheme k H (2 * a))
    (B' := ρ.latticeAmbient a k) rfl rfl rfl
  refine ⟨(e.hom ≫ prod.fst ≫ prod.snd).left, h.of_iso ((Over.forget _).mapIso e).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · refine (Category.comp_id _).trans (congrArg Over.Hom.left ((Iso.eq_inv_comp e).2 ?_))
    rw [he]
    exact congrArg (prod.lift _) (congrArg (prod.lift _ _ ≫ ·) h₂)
  · exact (Category.comp_id _).trans (congrArg Over.Hom.left
      ((e.inv_hom_id_assoc (prod.fst ≫ prod.snd)).symm))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [SmoothOfRelativeDimension (jetsDimension k H (2 * a))
  (affineJetScheme k H (2 * a)).hom]

/-- **The chart is smooth of the dimension of the jets.** -/
theorem smoothOfRelativeDimension_jetChart :
    SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ graphLattice ρ 0 a) ≫ jetAction ρ a) :
      (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶
        ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left := by
  obtain ⟨q, hq⟩ := exists_isPullback_jetChart ρ N a
  exact (smoothOfRelativeDimension_isStableUnderBaseChange
    (n := jetsDimension k H (2 * a))).of_isPullback hq.flip
      ‹SmoothOfRelativeDimension _ (affineJetScheme k H (2 * a)).hom›

variable {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ) (s : R) (φ : R →ₐ[k] k)

/-- **The multiplication at a point is smooth.** -/
theorem smooth_pairSlice_familyMult :
    Smooth (pairSlice ρ b c φ ≫ familyMult ρ b c s ≫ prod.fst).left := by
  have hu : IsIso (rationalSlice φ _ ≫ (familyShiftIso ρ b c s).hom ≫ prod.fst) :=
    ⟨rationalSlice φ _ ≫ (familyShiftIso ρ b c s).inv ≫ prod.fst,
      sliceValue_inv_hom (familyShiftIso ρ b c s).symm φ
        (inv_snd_of_hom_snd _ (familyShiftIso_snd ρ b c s)),
      sliceValue_inv_hom (familyShiftIso ρ b c s) φ (familyShiftIso_snd ρ b c s)⟩
  have e : pairSlice ρ b c φ ≫ familyMult ρ b c s ≫ prod.fst =
      prod.map (rationalSlice φ _ ≫ (familyShiftIso ρ b c s).hom ≫ prod.fst) (𝟙 _) ≫
        graphComp ρ 0 b c ≫ graphLattice ρ 0 c := by
    rw [familyMult_fst, pairSlice, prod.map_map_assoc, Category.comp_id]
  rw [e, Over.comp_left, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _)
    (MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_graphComp ρ 0 b c)
      (smooth_graphLattice ρ 0 c))

end SatakePackage.LanglandsSatake

end
