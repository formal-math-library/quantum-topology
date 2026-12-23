import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.KernelPoint

/-!
# Skyscrapers whose unit does not split

Let `W` be `U × O` for a derived point `O`, and let `l` be a functor out of sheaves on `W` which,
followed by pullback to `A`, is the functor of an invertible kernel on `(U × O) × A`.  The triangle
of a skyscraper on `W` gives a map killed by pushforward to `U`, and `l` keeps it non-zero as soon
as the kernel at the point is not pulled back from `A`.  So the image under `l` of the unit does not
split over the shifts of the skyscrapers of `U`.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.exists_map_pushforward_eq_zero`
* `LanglandsSpectral.RankOne.DerivedPoint.exists_not_isSplitMono_unit`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open _root_.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves
  preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap InfinityCat.TwoCells.homCategoryQCat

/-- A functor commuting with shifts kills a map iff it kills its shifts. -/
theorem map_shift_eq_zero_iff {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] (F : C ⥤ D)
    [F.CommShift ℤ] {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    F.map (f⟦n⟧' ) = 0 ↔ F.map f = 0 := by
  have h := (F.commShiftIso n).hom.naturality f
  simp only [Functor.comp_map] at h
  rw [← cancel_mono ((F.commShiftIso n).hom.app Y), zero_comp, h]
  exact ⟨fun h' => (shiftFunctor D n).map_injective (by
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).hom.app X), comp_zero]
    exact h'), fun h' => by rw [h', Functor.map_zero, comp_zero]⟩

/-- The unit of an adjunction in the homotopy 2-category is that of the adjunction of homotopy
categories. -/
theorem toHo_map_unit_app {C D : SSet.QCat.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (adj : Bicategory.Adjunction L R) (x : C.obj _⦋0⦌) :
    (TwoCells.toHo.map adj.unit).app (Truncated.HomotopyCategory.mk x) =
      (TwoCells.homotopyAdjunction adj).unit.app (Truncated.HomotopyCategory.mk x) :=
  (congrArg (fun θ => (TwoCells.toHo.map θ).app _)
    (TwoCells.exists_twoCell_eq adj.unit).choose_spec.choose_spec.choose_spec.symm).trans
    (TwoCells.toHo_twoCell_app _ _ _ x)

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

include D in
/-- **A map that only the transform sees**: over every shift of a skyscraper on `U` some object of
`U × O` receives a map killed by pushforward to `U` and kept non-zero by a functor that, followed
by pullback to `A`, is that of an invertible kernel not pulled back from `A` at the point. -/
theorem DerivedPoint.exists_map_pushforward_eq_zero {U A E W : Prestack k}
    (hU : HasAffineDiagonal U.proj) (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    (hO : IsPerfectArtinStack O) (hOp : InfinityCat.IsPresentable.{u} (QCoh O : SSet.{u + 1}))
    (hWd : HasAffineDiagonal (Prestack.prod U O).proj)
    (hWp : InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod U O) : SSet.{u + 1}))
    (hW : InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}))
    (ψ : Prestack.prod U O ⟶ W) [IsIso ψ] {p : W ⟶ U} (hψ : ψ ≫ p = Prestack.prod.fst U O)
    {S : underlyingQCat (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)) ⟶
      underlyingQCat (qcohMonoidal hm A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm A)
      (D := qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A))
      (isSymMonFunctor_pullback hm (Prestack.prod.snd (Prestack.prod U O) A))) S)
    {T : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⊗
       (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1})}
    (hT : (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)).IsTensorProduct T)
    (K : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) _⦋0⦌)
    {N : ColoursQCoh hm (Prestack.prod (Prestack.prod U O) A)}
    (hKN : (hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj (hoObj K) ⊗ N ≅ 𝟙_ _)
    (hneg : ∀ f : (𝟙_ (ColoursQCoh hm A))⟦(1 : ℤ)⟧ ⟶ 𝟙_ _, f = 0)
    (hend : ∀ f : 𝟙_ (ColoursQCoh hm A) ⟶ 𝟙_ _, f ≠ 0 → IsIso f)
    (h₀ : ¬IsZero (𝟙_ (ColoursQCoh hm A))) (t : A ⟶ E)
    {l : (QCoh W : SSet.{u + 1}) ⟶ (QCoh E : SSet.{u + 1})}
    (hl : SSet.PreservesSmallColimits.{u} l)
    (hlK : AreNaturallyEquivalent (l ≫ underlyingPullback t) (underlyingPullback ψ ≫
      underlyingPullback (Prestack.prod.fst (Prestack.prod U O) A) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (σ : Prestack.point k ⟶ U)
    (hK : ∀ Y, IsEmpty ((pullbackColourMap hm (Prestack.prod.snd O A)).obj Y ≅
      (pullbackColourMap hm (Prestack.prod.lift (Prestack.prod.fst O A ≫
        Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O))
        (Prestack.prod.snd O A))).obj ((hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj
        (hoObj K))))
    {G : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1})}
    (adjG : hoPullback p ⊣ G) {s : (QCoh U : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s)
    (m : ℤ) : ∃ (a d : hoFunctor.obj (QCoh W : SSet.{u + 1})) (φ : a ⟶ d),
      Nonempty (G.obj d ≅ (hoObj s)⟦m⟧) ∧ G.map φ = 0 ∧
        (hoFunctor.map l).toFunctor.map φ ≠ 0 := by
  obtain ⟨b, hb⟩ := D.exists_point_base
  let j₀ : O ⟶ Prestack.prod U O := Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O)
  obtain ⟨Δ, hΔ, ⟨r₂⟩, ⟨r₃⟩, ⟨e₁⟩, hGΔ⟩ := D.exists_pointTriangle hW hOp (j₀ ≫ ψ) hb
  obtain ⟨hGφ, ⟨rG⟩⟩ := hGΔ hUp p σ
    (by rw [Category.assoc, hψ, Prestack.prod.lift_fst]) adjG
  obtain ⟨o, ho, hso⟩ := hs
  obtain ⟨rs⟩ := hso.nonempty_representableBy
  obtain ⟨io⟩ := nonempty_iso_of_isTensorOf_nil ho
    ((congrArg (fun v => IsTensorOf (qcohProj (Prestack.point k)) v _)
      (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf (Prestack.point k)).isTensorOf_const
        (isSymmetricMonoidal_qcohProj hm _).isCoCartesianFibration 0))
  let eG : G.obj Δ.obj₃ ≅ hoObj s :=
    rG.uniqueUpToIso (rs.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso io)))
  obtain ⟨_, _⟩ := RK1.exists_isTriangulated_hoPullback p
  let := adjG.rightAdjointCommShift ℤ
  refine ⟨Δ.obj₃⟦m - 2⟧, (Δ.obj₁⟦(1 : ℤ)⟧)⟦m - 2⟧, Δ.mor₃⟦m - 2⟧' , ⟨G.mapIso
    ((shiftFunctor _ (m - 2)).mapIso ((shiftFunctor _ (1 : ℤ)).mapIso e₁ ≪≫
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _) ≪≫
      (shiftFunctorAdd' _ (2 : ℤ) (m - 2) m (by omega)).symm.app _) ≪≫
      (G.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso eG⟩,
    (map_shift_eq_zero_iff G _ _).2 hGφ, fun hzero => ?_⟩
  let F : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh E : SSet.{u + 1}) :=
    (hoFunctor.map l).toFunctor
  obtain ⟨_, _⟩ : ∃ h : F.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ F h _ _ _ _ _ _ _ _ :=
    exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
      (C := (QCoh W : SSet.{u + 1})) (D := (QCoh E : SSet.{u + 1})) (F := l) hl
      (isStableCategory_qcoh E).exists_zero (suspensionShiftIso (isStableCategory_qcoh W))
      (suspensionShiftIso (isStableCategory_qcoh E)) (isStableCategory_qcoh W).exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W) fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  obtain ⟨_, _⟩ := RK1.exists_isTriangulated_hoPullback t
  let Ft := F ⋙ hoPullback t
  -- the image of the triangle splits
  have hF : F.map Δ.mor₃ = 0 := (map_shift_eq_zero_iff F _ _).1 hzero
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (Ft.map_distinguished _ hΔ) (by
    change (hoPullback t).map (F.map Δ.mor₃) ≫ _ = 0
    rw [hF, Functor.map_zero, zero_comp])
  -- on the product
  have : InfinityCat.IsEquivalence (underlyingPullback ψ) := by
    have : IsIso (underlyingPullback ψ) := ⟨underlyingPullback (inv ψ),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso _
  have := isEquivalence_hoFunctor_map this
  obtain ⟨r₂'⟩ := Functor.RepresentableBy.nonempty_of_square (A := hoPullback ψ)
    (B := 𝟭 (hoFunctor.obj (QCoh O : SSet.{u + 1}))) (G' := hoPullback j₀)
    (eqToIso (hoPullback_comp j₀ ψ).symm ≪≫ (Functor.rightUnitor _).symm) r₂
  obtain ⟨r₃'⟩ := Functor.RepresentableBy.nonempty_of_square (A := hoPullback ψ)
    (B := 𝟭 (hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})))
    (G' := hoPullback (b ≫ D.baseIncl ≫ j₀))
    (eqToIso (by rw [← hoPullback_comp, Category.assoc, Category.assoc]) ≪≫
      (Functor.rightUnitor _).symm) r₃
  obtain ⟨γ₀⟩ := hlK.nonempty_iso_hoFunctor
  let Kf : hoFunctor.obj (QCoh (Prestack.prod U O) : SSet.{u + 1}) ⥤ hoFunctor.obj
    (QCoh A : SSet.{u + 1}) :=
    (hoFunctor.map (underlyingPullback (Prestack.prod.fst (Prestack.prod U O) A) ≫
      (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)).toFunctor
  let γ : Ft ≅ hoPullback ψ ⋙ Kf := eqToIso (by
      simp only [Ft, F, hoPullback, Functor.map_comp]
      rfl) ≪≫ γ₀ ≪≫ eqToIso (by
      simp only [Kf, hoPullback, Functor.map_comp]
      rfl)
  let i : Ft.obj Δ.obj₁ ≅ (Kf.obj ((hoPullback ψ).obj Δ.obj₃))⟦(1 : ℤ)⟧ :=
    Ft.mapIso e₁ ≪≫ (Ft.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (γ.app _)
  obtain ⟨Y, ⟨eY⟩⟩ := D.exists_iso_pullback_of_split hU hUp hO hWd hWp σ
    (z := G.obj Δ.obj₃) rG r₂' r₃' adjS hT K hKN hneg hend h₀
    ⟨(γ.app Δ.obj₂).symm ≪≫ e ≪≫ biprod.mapIso i (γ.app _)⟩
  exact (hK Y).false eY

include D in
/-- **The unit does not split over the skyscrapers**, as asked of one component of the transform. -/
theorem DerivedPoint.exists_not_isSplitMono_unit {U A E W : Prestack k}
    (hU : HasAffineDiagonal U.proj) (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    (hO : IsPerfectArtinStack O) (hOp : InfinityCat.IsPresentable.{u} (QCoh O : SSet.{u + 1}))
    (hWd : HasAffineDiagonal (Prestack.prod U O).proj)
    (hWp : InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod U O) : SSet.{u + 1}))
    (hW : InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}))
    (ψ : Prestack.prod U O ⟶ W) [IsIso ψ] {p : W ⟶ U} (hψ : ψ ≫ p = Prestack.prod.fst U O)
    {S : underlyingQCat (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)) ⟶
      underlyingQCat (qcohMonoidal hm A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm A)
      (D := qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A))
      (isSymMonFunctor_pullback hm (Prestack.prod.snd (Prestack.prod U O) A))) S)
    {T : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⊗
       (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1})}
    (hT : (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)).IsTensorProduct T)
    (K : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) _⦋0⦌)
    {N : ColoursQCoh hm (Prestack.prod (Prestack.prod U O) A)}
    (hKN : (hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj (hoObj K) ⊗ N ≅ 𝟙_ _)
    (hneg : ∀ f : (𝟙_ (ColoursQCoh hm A))⟦(1 : ℤ)⟧ ⟶ 𝟙_ _, f = 0)
    (hend : ∀ f : 𝟙_ (ColoursQCoh hm A) ⟶ 𝟙_ _, f ≠ 0 → IsIso f)
    (h₀ : ¬IsZero (𝟙_ (ColoursQCoh hm A))) (t : A ⟶ E)
    {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})} {hD₀ : Quasicategory (QCoh W : SSet.{u + 1})}
    {hE₀ : Quasicategory (QCoh E : SSet.{u + 1})}
    {l : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE₀⟩} (hl : SSet.PreservesSmallColimits.{u} l.hom)
    (hlK : AreNaturallyEquivalent (l.hom ≫ underlyingPullback t) (underlyingPullback ψ ≫
      underlyingPullback (Prestack.prod.fst (Prestack.prod U O) A) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (hK : ∀ (σ : Prestack.point k ⟶ U) Y, IsEmpty
      ((pullbackColourMap hm (Prestack.prod.snd O A)).obj Y ≅
      (pullbackColourMap hm (Prestack.prod.lift (Prestack.prod.fst O A ≫
        Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O))
        (Prestack.prod.snd O A))).obj ((hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj
        (hoObj K))))
    {G : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hC₀⟩}
    (adj₀ : Bicategory.Adjunction (a := (⟨_, hC₀⟩ : SSet.QCat.{u + 1}))
      (b := (⟨_, hD₀⟩ : SSet.QCat.{u + 1})) (ObjectProperty.homMk (underlyingPullback p)) G)
    (R : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hD₀⟩) (adj₁ : Bicategory.Adjunction G R)
    (σ : Prestack.point k ⟶ U) (s : (QCoh U : SSet.{u + 1}) _⦋0⦌) (hs : IsSkyscraper σ s)
    (m : ℤ) (z : (QCoh U : SSet.{u + 1}) _⦋0⦌)
    (hz : IsShift (QCoh U : SSet.{u + 1}) m s z) :
    ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj z) ∧
      ¬IsSplitMono ((InfinityCat.HoCat.functor l).map
        ((TwoCells.toHo.map adj₁.unit).app (Truncated.HomotopyCategory.mk d))) := by
  let G' : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1}) :=
    (hoFunctor.map G.hom).toFunctor
  let adjG : hoPullback p ⊣ G' := TwoCells.homotopyAdjunction adj₀
  obtain ⟨a, d, φ, ⟨ed⟩, hφ, hlφ⟩ := D.exists_map_pushforward_eq_zero hU hUp hO hOp hWd hWp hW ψ
    hψ adjS hT K hKN hneg hend h₀ t hl hlK σ (hK σ) adjG hs m
  obtain ⟨d, rfl⟩ := Truncated.HomotopyCategory.mk_surjective d
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨ez⟩ := (isShift_iff (suspensionShiftIso (isStableCategory_qcoh U))
    (isStableCategory_qcoh U) m s z).1 hz
  refine ⟨d, ⟨ed ≪≫ ez⟩, ?_⟩
  let R' : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1}) :=
    (hoFunctor.map R.hom).toFunctor
  let adjR : G' ⊣ R' := TwoCells.homotopyAdjunction adj₁
  obtain ⟨_, _⟩ := RK1.exists_isTriangulated_hoPullback p
  have : G'.Additive := adjG.right_adjoint_additive
  have : R'.Additive := adjR.right_adjoint_additive
  let L : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh E : SSet.{u + 1}) :=
    (hoFunctor.map l.hom).toFunctor
  obtain ⟨_, _⟩ : ∃ h : L.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ L h _ _ _ _ _ _ _ _ :=
    exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
      (C := (QCoh W : SSet.{u + 1})) (D := (QCoh E : SSet.{u + 1})) (F := l.hom) hl
      (isStableCategory_qcoh E).exists_zero (suspensionShiftIso (isStableCategory_qcoh W))
      (suspensionShiftIso (isStableCategory_qcoh E)) (isStableCategory_qcoh W).exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W) fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  rw [toHo_map_unit_app adj₁ d]
  exact not_isSplitMono_map_unit adjR L φ hφ hlφ

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
