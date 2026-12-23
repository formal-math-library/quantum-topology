import Canon.Lemmas.SatakeTheory.Convolution.GraphUniversal
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.DualityUniversal
import Canon.Lemmas.SatakeTheory.IntermediateClauses

/-!
# Maps to inverse images below the codimension

Let `f` be smooth and let the direct image of the dual of `M` have no cohomology below `-δ`. On a
part of relative dimension `r` there are then no maps `M ⟶ f^* K` of degree less than `r - δ`, as
their duals are maps from an inverse image. For the compositions of graphs of loops the products of
two and of three lifts of Satake modules have these bounds.

## Main results

* `SatakeTheory.nonempty_duality_transferPullback_iso_of_smooth`: duality and smooth inverse images.
* `SatakeTheory.eq_zero_of_isGE_directImage_dual`: the vanishing.
* `SatakeTheory.eq_zero_of_dual_windows`, `SatakeTheory.eq_zero_of_dual_threefold`: for graphs of loops.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  DerivedCategory DerivedGeometry LanglandsSatake LanglandsStatement Opposite TopologicalSpace

namespace SatakeTheory

/-- Maps out of an object that a left adjoint gives vanish below the bound of the right adjoint. -/
private theorem eq_zero_of_adjunction {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F : DerivedCategory C ⥤ DerivedCategory D} {R : DerivedCategory D ⥤ DerivedCategory C}
    [R.CommShift ℤ] (adj : F ⊣ R) {K : DerivedCategory C} [K.IsLE 0] {K' M : DerivedCategory D}
    (e : F.obj K ≅ K') {n : ℤ} (hM : (R.obj M).IsGE n) {j : ℤ} (hj : j < n) (g : K' ⟶ M⟦j⟧) :
    g = 0 := by
  have := TStructure.t.isGE_shift (R.obj M) n j (n - j) (by omega)
  have hj' : TStructure.t.IsGE ((R ⋙ shiftFunctor _ j).obj M) 1 :=
    TStructure.t.isGE_of_ge ((R.obj M)⟦j⟧) 1 (n - j) (by omega)
  have : (R.obj (M⟦j⟧)).IsGE 1 := TStructure.t.isGE_of_iso ((R.commShiftIso j).symm.app M) 1
  have h (v : K ⟶ R.obj (M⟦j⟧)) : v = 0 :=
    TStructure.t.zero_of_isLE_of_isGE _ 0 1 (by omega) inferInstance this
  rw [← cancel_epi e.hom, comp_zero]
  exact (adj.homEquiv _ _).injective ((h _).trans (h _).symm)

section Modules

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [Smooth Y.hom] in
/-- **Maps vanish where those of the duals do.** -/
theorem eq_zero_of_iso_duality {K K' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hK : IsHolonomicDModule K)
    (e : (duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M')
    (e' : (duality X).obj (op ((singleFunctor _ 0).obj K)) ≅ (singleFunctor _ 0).obj K') {j : ℤ}
    (h : ∀ g : (singleFunctor _ 0).obj K' ⟶ ((singleFunctor _ 0).obj M')⟦j⟧, g = 0)
    (g : (singleFunctor _ 0).obj M ⟶ ((singleFunctor _ 0).obj K)⟦j⟧) : g = 0 := by
  have := isIso_biduality_app_of_holonomicComplexes (X := X) (((singleFunctor _ 0).obj K)⟦j⟧)
    ((holonomicComplexes X).le_shift j _ (holonomicComplexes_of_module hK))
  let θ := (shiftFunctor _ (-j)).mapIso e'.symm ≪≫ ((dualityShiftIso X j).app (op _)).symm
  have h₁ (v : ((singleFunctor _ 0).obj K')⟦-j⟧ ⟶ (singleFunctor _ 0).obj M') : v = 0 :=
    ((shiftEquiv' _ (-j) j (neg_add_cancel _)).toAdjunction.homEquiv _ _).injective
      ((h _).trans (h _).symm)
  have h₂ (v : (duality X).obj (op (((singleFunctor _ 0).obj K)⟦j⟧)) ⟶
      (duality X).obj (op ((singleFunctor _ 0).obj M))) : v = 0 := by
    rw [← cancel_epi θ.hom, ← cancel_mono e.hom]
    exact (h₁ _).trans (h₁ _).symm
  exact injective_map_op_of_mono (biduality X) _ ((h₂ _).trans (h₂ _).symm)

variable [IsAlgClosed k] (f : X ⟶ Y) [Smooth f.left]

/-- **From an inverse image there are no maps below the codimension.** -/
theorem eq_zero_of_isGE_directImage {r δ : ℤ}
    (hM : ∀ V, Disjoint V (relativeDimensionPart f r) → IsZeroOn M V)
    [((directImage f).obj ((singleFunctor _ 0).obj M)).IsGE (-δ)] {j : ℤ} (hj : j < r - δ)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (g : (singleFunctor _ 0).obj (transferPullback f K) ⟶ ((singleFunctor _ 0).obj M)⟦j⟧) :
    g = 0 := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let hU := isClosed_relativeDimensionPart f r
  let e : (extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj M ≅ M :=
    ⟨extendFromClopenSection _ hU M, (extendFromOpenUnit _ _).app M,
      extendFromClopenSection_unit _ hU M, clopenProjection_app_eq_id_of_isZeroOn_compl hU
        (hM _ (disjoint_iff.2 (TopologicalSpace.Opens.ext (Set.compl_inter_self _))))⟩
  let adj : (transferBimodule f).sheafTensorOnSheaves ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  have := isGE_kInjectiveDerived_part f r δ M
  exact eq_zero_of_adjunction adj.mapDerivedCategory
    (((transferBimodule f).sheafTensorOnSheaves.mapDerivedCategorySingleFunctor 0).app K)
    (TStructure.t.isGE_of_iso ((kInjectiveDerived _).mapIso ((singleFunctor _ 0).mapIso e)) _) hj g

variable [CompactSpace X.left] {K K' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **Duality commutes with inverse images along smooth maps** on holonomic modules. -/
theorem nonempty_duality_transferPullback_iso_of_smooth (hK : IsHolonomicDModule K)
    (e : (duality Y).obj (op ((singleFunctor _ 0).obj K)) ≅ (singleFunctor _ 0).obj K') :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (transferPullback f K))) ≅
      (singleFunctor _ 0).obj (transferPullback f K')) := by
  have hf := isHolonomicDModule_transferPullback f hK
  obtain ⟨N, -, ⟨i⟩⟩ := exists_isHolonomicDModule_iso_duality hf
  let ι := {r : ℤ // relativeDimensionPart f r ≠ ⊥}
  have : Finite ι := finite_relativeDimensionPart_ne_bot f
  have hU (a : ι) := isClosed_relativeDimensionPart f a.1
  have hc : ⨆ a : ι, relativeDimensionPart f a.1 = ⊤ := eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hx)
    exact Opens.mem_iSup.2 ⟨⟨r, (Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩⟩, hr⟩
  have hd : Pairwise fun a b : ι => relativeDimensionPart f a.1 ⊓ relativeDimensionPart f b.1 = ⊥ :=
    (pairwise_disjoint_relativeDimensionPart f).comp_of_injective Subtype.val_injective
  have key (a : ι) : Nonempty
      ((extendFromOpen (relativeDimensionPart f a.1) (differentialOperatorSheaf X)).obj N ≅
        (extendFromOpen (relativeDimensionPart f a.1) (differentialOperatorSheaf X)).obj
          (transferPullback f K')) := by
    obtain ⟨r, hr⟩ := a
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 fun h =>
      hr (relativeDimensionPart_eq_bot_of_neg f h))
    let U := relativeDimensionPart f (d : ℤ)
    let j : Over.mk (U.ι ≫ X.hom) ⟶ X := Over.homMk U.ι rfl
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
    have hjU : j.left.opensRange = U := U.opensRange_ι
    have : Smooth (Over.mk (U.ι ≫ X.hom)).hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
    have : SmoothOfRelativeDimension d (j ≫ f).left :=
      smoothOfRelativeDimension_relativeDimensionPart f d
    obtain ⟨E⟩ := nonempty_extendFromOpen_opensRange_iso j (by rw [hjU]; exact hU ⟨_, hr⟩)
    obtain ⟨α⟩ := nonempty_duality_transferPullback_iso j 0 hf i
    obtain ⟨β⟩ := nonempty_duality_transferPullback_iso (j ≫ f) d hK e
    rw [hjU] at E
    let γ : transferPullback j N ≅ transferPullback j (transferPullback f K') :=
      (singleFunctor _ 0).preimageIso (α.symm ≪≫ (duality _).mapIso ((singleFunctor _ 0).mapIso
        ((transferPullbackCompIso j f).app K).symm).op ≪≫ β ≪≫
          (singleFunctor _ 0).mapIso ((transferPullbackCompIso j f).app K').symm)
    exact ⟨E.app N ≪≫ (pushforwardDModules j).mapIso (((sheafTensorTransferIso j).app N).symm ≪≫
      γ ≪≫ (sheafTensorTransferIso j).app _) ≪≫ (E.app _).symm⟩
  obtain ⟨p⟩ := nonempty_parts_biproduct_iso hU hd hc N
  obtain ⟨q⟩ := nonempty_parts_biproduct_iso hU hd hc (transferPullback f K')
  exact ⟨i ≪≫ (singleFunctor _ 0).mapIso (p.symm ≪≫ biproduct.mapIso (fun a => (key a).some) ≪≫ q)⟩

/-- **To an inverse image there are no maps below the codimension** from a module with a bound for
the direct image of its dual. -/
theorem eq_zero_of_isGE_directImage_dual (hM : IsHolonomicDModule M) (hK : IsHolonomicDModule K)
    (e : (duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M')
    {r δ : ℤ} (hr : ∀ V, Disjoint V (relativeDimensionPart f r) → IsZeroOn M V)
    [((directImage f).obj ((singleFunctor _ 0).obj M')).IsGE (-δ)] {j : ℤ} (hj : j < r - δ)
    (g : (singleFunctor _ 0).obj M ⟶ ((singleFunctor _ 0).obj (transferPullback f K))⟦j⟧) :
    g = 0 := by
  obtain ⟨K', -, ⟨i⟩⟩ := exists_isHolonomicDModule_iso_duality hK
  obtain ⟨i'⟩ := nonempty_duality_transferPullback_iso_of_smooth f hK i
  exact eq_zero_of_iso_duality (isHolonomicDModule_transferPullback f hK) e i'
    (eq_zero_of_isGE_directImage f (fun V hV => isZeroOn_of_iso_duality hM e (hr V hV)) hj) g

end Modules

section Graphs

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_prod smooth_graphComp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  (hG : HopfAlgebra.IsReductive k H) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)

include hG hab hbc

/-- **Below the codimension there are no maps to an inverse image along the composition of
graphs** from a module whose dual is a product of two lifts. -/
theorem eq_zero_of_dual_windows
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
    (hM : IsHolonomicDModule M)
    (e : (duality _).obj (op ((singleFunctor _ 0).obj M)) ≅
      (singleFunctor _ 0).obj (liftProduct ρ a b c A B)) {r : ℤ}
    (hr : ∀ V, Disjoint V (relativeDimensionPart (graphComp ρ a b c) r) → IsZeroOn M V) {j : ℤ}
    (hj : j < r - jetsDimension k H (2 * b))
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
    (hK : IsHolonomicDModule K)
    (g : (singleFunctor _ 0).obj M ⟶
      ((singleFunctor _ 0).obj (transferPullback (graphComp ρ a b c) K))⟦j⟧) : g = 0 := by
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  have := isGE_directImage_graphComp_windows hG hab hbc hA hB
  exact eq_zero_of_isGE_directImage_dual _ hM hK e hr hj g

/-- The same along two compositions, from a module whose dual is a product of three lifts. -/
theorem eq_zero_of_dual_threefold {d : ℕ} (hcd : c ≤ d)
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient d k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P c d A) (hB : windowModules ρ P b c B) (hC : windowModules ρ P a b C)
    {M : SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b))}
    (hM : IsHolonomicDModule M)
    (e : (duality _).obj (op ((singleFunctor _ 0).obj M)) ≅
      (singleFunctor _ 0).obj (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
        ((graphLift ρ a b).obj C))) {r : ℤ}
    (hr : ∀ V, Disjoint V (relativeDimensionPart
      (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d) r) →
        IsZeroOn M V) {j : ℤ}
    (hj : j < r - (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)))
    {K : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a d))}
    (hK : IsHolonomicDModule K)
    (g : (singleFunctor _ 0).obj M ⟶ ((singleFunctor _ 0).obj (transferPullback
      (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d) K))⟦j⟧) :
    g = 0 := by
  have := compactSpace_prod (graphAmbient ρ c d) (graphAmbient ρ b c)
  have := compactSpace_prod (graphAmbient ρ c d ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)
  have := fun Z : Over (Spec (CommRingCat.of k)) =>
    isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z)
  have h := isGE_directImage_composite_windows hG hab hbc hcd hA hB hC
    (nonempty_homology_parts_map_id (smoothSeparated_prod (smoothSeparated_graphAmbient ρ c d)
      (smoothSeparated_graphAmbient ρ b c)) (smoothSeparated_graphAmbient ρ b d)
      (smoothSeparated_graphAmbient ρ a b) (graphComp ρ b c d)
      (isQuasicoherent_of_isHolonomic (isHolonomicDModule_liftProduct ρ hA.1.1 hB.1.1))
      (isQuasicoherent_of_isHolonomic (isHolonomicDModule_graphLift ρ hC.1.1)))
  rw [← neg_add] at h
  have : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip (smooth_graphComp ρ b c d)
  have : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d).left :=
    MorphismProperty.comp_mem @Smooth _ _ this (smooth_graphComp ρ a b d)
  exact eq_zero_of_isGE_directImage_dual _ hM hK e hr hj g

end Graphs

end SatakeTheory

end
