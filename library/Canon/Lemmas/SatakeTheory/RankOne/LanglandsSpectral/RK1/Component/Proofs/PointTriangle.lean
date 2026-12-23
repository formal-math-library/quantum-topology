import Canon.Lemmas.LanglandsSpectral.RK1.Component.NonSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.BasePoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPresentable

/-!
# The triangle of the skyscraper on a derived point

For a map `j : O ⟶ W` from a derived point the pushforward of the triangle on the unit of `O` is a
triangle whose middle is the pushforward of the unit and whose cofibre is the skyscraper `s₀` at
the closed point, the fibre being its shift by one.  If `j` lies over a point `σ` of `U`, the
connecting map dies in the sheaves on `U`, a map from `k` to its shift by two on the point.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.exists_pointTriangle`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
  InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves
  preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

/-- The value of a right adjoint at a value of a right adjoint is that of the composite. -/
theorem nonempty_representableBy_map_rightAdjoint {A B C : Type*} [Category.{u + 1} A]
    [Category.{u + 1} B] [Category.{u + 1} C] {F : A ⥤ B} {R : B ⥤ A} (adj : F ⊣ R) {G : B ⥤ C}
    {w : B} {o : C} (e : (G.op ⋙ yoneda.obj o).RepresentableBy w) {g : A ⥤ C} (γ : F ⋙ G ≅ g) :
    Nonempty ((g.op ⋙ yoneda.obj o).RepresentableBy (R.obj w)) :=
  ⟨{ homEquiv := fun {X} => (adj.homEquiv X w).symm.trans
        (e.homEquiv.trans (γ.app X).homFromEquiv)
     homEquiv_comp := fun {X X'} f h => by
        have h₂ := e.homEquiv_comp (F.map f) ((adj.homEquiv _ _).symm h)
        simp only [Functor.comp_map, Functor.op_map, yoneda_obj_map] at h₂
        have h₃ := γ.inv.naturality f
        simp only [Functor.comp_map] at h₃
        simp [adj.homEquiv_naturality_left_symm, h₂, reassoc_of% h₃] }⟩

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

include hm in
/-- Pullback to a prestack with small mapping spaces has a right adjoint on homotopy categories
when the sheaves it pulls back are presentable. -/
theorem exists_hoPullback_adjunction {X Y : Prestack k} (f : X ⟶ Y)
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}))
    (hX : InfinityCat.IsPresentable.{u} (QCoh X : SSet.{u + 1})) :
    ∃ R, Nonempty (hoPullback f ⊣ R) := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
    (underlyingFunctor (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)) fun c =>
    exists_isStronglyFinal_overObjects hY (hasSmallFillers_of_locallySmall hX.2.1) _
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_underlyingPullback_field f)) c
  exact ⟨_, ⟨InfinityCat.Adjunction.homotopyCategoryAdjunction adj⟩⟩

include hm in
/-- The structure sheaf is the unit of the monoidal homotopy category. -/
theorem nonempty_objColour_structureSheaf_iso (Z : Prestack k) :
    Nonempty ((hoToColours hm Z).obj (hoObj (structureSheaf Z)) ≅ 𝟙_ (ColoursQCoh hm Z)) :=
  nonempty_objColour_iso_unit (C := qcohMonoidal hm Z)
    ((isUnitVertex_structureSheaf Z).isUnitObject (isSymmetricMonoidal_qcohProj hm Z))

variable {hm} {O : Prestack k} (D : DerivedPoint hm O)

/-- **The triangle of the skyscraper on a derived point.** -/
theorem DerivedPoint.exists_pointTriangle {W : Prestack k}
    (hW : InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}))
    (hO : InfinityCat.IsPresentable.{u} (QCoh O : SSet.{u + 1})) (j : O ⟶ W)
    {s : Prestack.point k ⟶ D.base} (hs : InfinityCat.IsEquivalence (underlyingPullback s)) :
    ∃ T : Triangle (hoFunctor.obj (QCoh W : SSet.{u + 1})), T ∈ distTriang _ ∧
      Nonempty (((hoPullback j).op ⋙ yoneda.obj (unitSheaf O)).RepresentableBy T.obj₂) ∧
      Nonempty (((hoPullback (s ≫ D.baseIncl ≫ j)).op ⋙
        yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy T.obj₃) ∧
      Nonempty (T.obj₁ ≅ T.obj₃⟦(1 : ℤ)⟧) ∧
      ∀ {U : Prestack k}, InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}) →
        ∀ (p : W ⟶ U) (σ : Prestack.point k ⟶ U), j ≫ p = toPoint O ≫ σ →
        ∀ {G : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh U : SSet.{u + 1})}
          (_ : hoPullback p ⊣ G), G.map T.mor₃ = 0 ∧
          Nonempty (((hoPullback σ).op ⋙
            yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy (G.obj T.obj₃)) := by
  let LO : hoFunctor.obj (QCoh O : SSet.{u + 1}) ⥤ ColoursQCoh hm O := hoToColours hm O
  let LB : hoFunctor.obj (QCoh D.base : SSet.{u + 1}) ⥤ ColoursQCoh hm D.base :=
    hoToColours hm D.base
  have : LO.IsEquivalence := isEquivalence_underlyingToColours _
  have : LB.IsEquivalence := isEquivalence_underlyingToColours _
  let : LO.CommShift ℤ := (chosenColours hm O).commShift
  have : LO.IsTriangulated := (chosenColours hm O).isTriangulated
  obtain ⟨uB⟩ := nonempty_objColour_structureSheaf_iso hm D.base
  obtain ⟨uO⟩ := nonempty_objColour_structureSheaf_iso hm O
  let T₀ := D.baseTriangle
  let B := D.basePush.obj (𝟙_ _)
  let := D.baseAdj.rightAdjointCommShift ℤ
  -- the triangle on the homotopy category
  let g : unitSheaf O ⟶ LO.objPreimage B :=
    LO.preimage (uO.hom ≫ D.baseAdj.homEquiv _ _ (η (pullbackColourMap hm D.baseIncl)) ≫
      (LO.objObjPreimageIso B).inv)
  obtain ⟨f₁, i, δ, hΔ⟩ := distinguished_cocone_triangle₁ g
  have hΔ' := LO.map_distinguished _ hΔ
  obtain ⟨eF⟩ : Nonempty ((LO.obj f₁)⟦(1 : ℤ)⟧ ≅ T₀.fibre⟦(1 : ℤ)⟧) := by
    refine ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ hΔ')
      (rot_of_distTriang _ T₀.mem) uO (LO.objObjPreimageIso B) ?_)⟩
    change LO.map g ≫ _ = uO.hom ≫ _
    rw [LO.map_preimage]
    exact (Category.assoc _ _ _).trans (congrArg (uO.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))))
  obtain ⟨δ₂⟩ := D.nonempty_degree_iso
  let f₂ : (LO.obj f₁)⟦(1 : ℤ)⟧ ≅ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    eF ≪≫ T₀.cofibreIso ≪≫ D.basePush.mapIso δ₂ ≪≫
      (D.basePush.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).app B
  let eX : f₁ ≅ (LO.objPreimage B)⟦(1 : ℤ)⟧ := LO.preimageIso
    ((shiftFunctor _ (1 : ℤ)).preimageIso f₂ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (LO.objObjPreimageIso B).symm ≪≫
      ((LO.commShiftIso (1 : ℤ)).app _).symm)
  -- the value of the cofibre
  obtain ⟨eB⟩ : Nonempty (((hoPullback D.baseIncl).op ⋙
      yoneda.obj (unitSheaf D.base)).RepresentableBy (LO.objPreimage B)) := by
    let e : ((pullbackColourMap hm D.baseIncl).op ⋙
        yoneda.obj (LB.obj (unitSheaf D.base))).RepresentableBy (LO.obj (LO.objPreimage B)) :=
      ({ homEquiv := fun {X} => (D.baseAdj.homEquiv X (𝟙_ _)).symm
         homEquiv_comp := fun f h => D.baseAdj.homEquiv_naturality_left_symm f h } :
        ((pullbackColourMap hm D.baseIncl).op ⋙ yoneda.obj (𝟙_ _)).RepresentableBy B).ofIsoObj
          (LO.objObjPreimageIso B) |>.ofIso
          (Functor.isoWhiskerLeft _ (yoneda.mapIso uB.symm))
    exact Functor.RepresentableBy.nonempty_of_square' (A := LO) (B := LB)
      (underlyingToColoursIso (C := qcohMonoidal hm O) (D := qcohMonoidal hm D.base)
        (isSymMonFunctor_pullback hm D.baseIncl)) e
  have := isEquivalence_hoFunctor_map hs
  obtain ⟨eP⟩ : Nonempty (((hoPullback (s ≫ D.baseIncl)).op ⋙
      yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy (LO.objPreimage B)) := by
    obtain ⟨e⟩ := Functor.RepresentableBy.nonempty_of_square (A := 𝟭 _) (B := hoPullback s)
      (G' := hoPullback (s ≫ D.baseIncl))
      (Functor.leftUnitor _ ≪≫ eqToIso (hoPullback_comp s D.baseIncl)) eB
    exact ⟨e.ofIso (Functor.isoWhiskerLeft _
      (yoneda.mapIso (eqToIso (hoPullback_obj_unitSheaf s))))⟩
  obtain ⟨J, ⟨adjJ⟩⟩ := exists_hoPullback_adjunction hm j hW hO
  obtain ⟨hc, ht⟩ := RK1.exists_isTriangulated_hoPullback j
  let := hc
  have := ht
  let := adjJ.rightAdjointCommShift ℤ
  have := adjJ.commShift_of_leftAdjoint ℤ
  have : J.IsTriangulated := adjJ.isTriangulated_rightAdjoint
  refine ⟨_, J.map_distinguished _ hΔ,
    ⟨{ homEquiv := fun {X} => (adjJ.homEquiv X (unitSheaf O)).symm
       homEquiv_comp := fun f h => adjJ.homEquiv_naturality_left_symm f h }⟩,
    nonempty_representableBy_map_rightAdjoint adjJ eP
      (eqToIso (by rw [← hoPullback_comp, Category.assoc])),
    ⟨J.mapIso eX ≪≫ (J.commShiftIso (1 : ℤ)).app _⟩, fun {U} hU p σ hp {G} adjG => ?_⟩
  -- on `U`
  have hpt := isPresentable_qcoh_point (k := k) inferInstance
  obtain ⟨S, ⟨adjS⟩⟩ := exists_hoPullback_adjunction hm σ hU hpt
  obtain ⟨Q, ⟨adjQ⟩⟩ := exists_hoPullback_adjunction hm (toPoint O) hpt hO
  let γ : J ⋙ G ≅ Q ⋙ S := ((adjG.comp adjJ).ofNatIsoLeft (eqToIso (by
    rw [← hoPullback_comp, hp, hoPullback_comp]))).rightAdjointUniq (adjS.comp adjQ)
  obtain ⟨hc', ht'⟩ := RK1.exists_isTriangulated_hoPullback (toPoint O)
  let := hc'
  have := ht'
  let := adjQ.rightAdjointCommShift ℤ
  have := adjQ.right_adjoint_additive
  obtain ⟨hc'', ht''⟩ := RK1.exists_isTriangulated_hoPullback σ
  let := hc''
  have := ht''
  have := adjS.right_adjoint_additive
  -- pushforward to the point
  let r : Prestack.point k ⟶ Prestack.point k := (s ≫ D.baseIncl) ≫ toPoint O
  have hr : r = 𝟙 _ := toPoint_ext _ _
  obtain ⟨eQ⟩ := nonempty_representableBy_map_rightAdjoint adjQ eP
    (g := 𝟭 (hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})))
    (eqToIso (by
      rw [← hoPullback_comp, toPoint_ext ((s ≫ D.baseIncl) ≫ toPoint O) (𝟙 _)]
      simp [hoPullback, underlyingPullback_id, hoFunctor.map_id]))
  let q₃ : Q.obj (LO.objPreimage B) ≅ unitSheaf (Prestack.point k) :=
    eQ.uniqueUpToIso (Functor.RepresentableBy.yoneda _)
  let q₁ : Q.obj (f₁⟦(1 : ℤ)⟧) ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧ :=
    Q.mapIso ((shiftFunctor _ (1 : ℤ)).mapIso eX ≪≫
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _) ≪≫
      (Q.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso q₃
  have hδ : Q.map δ = 0 := by
    rw [← cancel_epi q₃.inv, ← cancel_mono q₁.hom, comp_zero, zero_comp, Category.assoc]
    exact RK1.eq_zero_of_hom_unit_shift_point k 2 (by norm_num) _
  constructor
  · obtain ⟨hcp, htp⟩ := RK1.exists_isTriangulated_hoPullback p
    let := hcp
    have := htp
    have := adjG.right_adjoint_additive
    change G.map (J.map δ ≫ (J.commShiftIso (1 : ℤ)).hom.app f₁) = 0
    have h : G.map (J.map δ) = 0 := by
      rw [← cancel_mono (γ.hom.app _), zero_comp]
      refine (γ.hom.naturality δ).trans ?_
      rw [Functor.comp_map, hδ, Functor.map_zero, comp_zero]
    rw [G.map_comp, h, zero_comp]
  · exact ⟨({ homEquiv := fun {X} => (adjS.homEquiv X (unitSheaf (Prestack.point k))).symm
              homEquiv_comp := fun f h => adjS.homEquiv_naturality_left_symm f h } :
      ((hoPullback σ).op ⋙ yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy
        (S.obj (unitSheaf (Prestack.point k)))).ofIsoObj
          (γ.app (LO.objPreimage B) ≪≫ S.mapIso q₃)⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
