import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.OuterCrossings
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.UnitInclusions

/-!
# The structure isomorphisms of an iterated composite on pairs

When the projection of triples to an iterated composite factors monoidally through pairs of an
object of `C` and one of `Q`, the middle isomorphism over `B` and the two outer central structures
give monoidal isomorphisms on such pairs, crossing them by the half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)
  (γQ : CentralAlgebraComposition D G Q)

/-- The projection of the first factor of triples. -/
noncomputable def tripleFirstIso :
    (inclLeft C.carrier D.carrier ⋙ γP.proj) ⋙ inclLeft P.carrier G.carrier ⋙ γT.proj ≅
      inclLeft C.carrier (D.carrier × G.carrier) ⋙ tripleProj γP γT :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inclFirstIso (G := G.carrier) γP.proj).symm γT.proj ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)

/-- The identification of the projection of the first factor of triples is monoidal. -/
instance tripleFirstIso_isMonoidal : NatTrans.IsMonoidal (tripleFirstIso γP γT).hom := by
  unfold tripleFirstIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The projection of the second factor of triples. -/
noncomputable def tripleSecondIso :
    (inclRight C.carrier D.carrier ⋙ γP.proj) ⋙ inclLeft P.carrier G.carrier ⋙ γT.proj ≅
      inclLeft D.carrier G.carrier ⋙ inclRight C.carrier (D.carrier × G.carrier) ⋙
        tripleProj γP γT :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inclSecondIso (G := G.carrier) γP.proj).symm γT.proj ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
        Functor.associator _ _ _

/-- The identification of the projection of the second factor of triples is monoidal. -/
instance tripleSecondIso_isMonoidal : NatTrans.IsMonoidal (tripleSecondIso γP γT).hom := by
  unfold tripleSecondIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  repeat' apply +allowSynthFailures NatTrans.IsMonoidal.comp

/-- The projection of the last factor of triples. -/
noncomputable def tripleThirdIso :
    inclRight P.carrier G.carrier ⋙ γT.proj ≅
      inclRight D.carrier G.carrier ⋙ inclRight C.carrier (D.carrier × G.carrier) ⋙
        tripleProj γP γT :=
  Functor.isoWhiskerRight (inclThirdIso γP.proj) γT.proj ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
      Functor.associator _ _ _

/-- The identification of the projection of the last factor of triples is monoidal. -/
instance tripleThirdIso_isMonoidal : NatTrans.IsMonoidal (tripleThirdIso γP γT).hom := by
  unfold tripleThirdIso
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

variable {K : C.carrier × Q.carrier ⥤ T.carrier} [K.Monoidal]
  (α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT)

/-- A factorisation of the projection of triples, on the first factor. -/
noncomputable def firstJunctionIso :
    inclLeft C.carrier Q.carrier ⋙ K ≅
      inclLeft C.carrier (D.carrier × G.carrier) ⋙ tripleProj γP γT :=
  Functor.isoWhiskerRight (inclLeftProdIso γQ.proj) K ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ α

/-- A factorisation of the projection of triples, on the last two factors. -/
noncomputable def restJunctionIso :
    inclRight C.carrier (D.carrier × G.carrier) ⋙ tripleProj γP γT ≅
      γQ.proj ⋙ inclRight C.carrier Q.carrier ⋙ K :=
  Functor.isoWhiskerLeft _ α.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (inclRightProdIso γQ.proj) K ≪≫ Functor.associator _ _ _

variable [NatTrans.IsMonoidal α.hom]

/-- The factorisation on the first factor is monoidal. -/
instance firstJunctionIso_isMonoidal :
    NatTrans.IsMonoidal (firstJunctionIso γP γT γQ α).hom := by
  unfold firstJunctionIso
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The factorisation on the last two factors is monoidal. -/
instance restJunctionIso_isMonoidal :
    NatTrans.IsMonoidal (restJunctionIso γP γT γQ α).hom := by
  unfold restJunctionIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

omit [NatTrans.IsMonoidal α.hom] in
/-- The middle isomorphism over `B` on pairs of objects of `C` and `Q`. -/
noncomputable def compositeMiddle :
    C.rightFunctor ⋙ inclLeft C.carrier Q.carrier ⋙ K ≅
      Q.leftFunctor ⋙ inclRight C.carrier Q.carrier ⋙ K :=
  Functor.isoWhiskerLeft _ (firstJunctionIso γP γT γQ α ≪≫ (tripleFirstIso γP γT).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γP.middle _ ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (tripleSecondIso γP γT ≪≫
          Functor.isoWhiskerLeft _ (restJunctionIso γP γT γQ α) ≪≫
            (Functor.associator _ _ _).symm) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γQ.leftIso.symm _

/-- The middle isomorphism on pairs respects tensor products. -/
theorem compositeMiddle_isMonoidal :
    NatTrans.IsMonoidal (compositeMiddle γP γT γQ α).hom := by
  have := γP.middle_isMonoidal
  have := γQ.leftIso_isMonoidal
  unfold compositeMiddle
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  repeat' apply +allowSynthFailures NatTrans.IsMonoidal.comp

omit [NatTrans.IsMonoidal α.hom] in
/-- The central structure for `A` on pairs of objects of `C` and `Q`. -/
noncomputable def compositeLeftIso :
    T.leftFunctor ≅ C.leftFunctor ⋙ inclLeft C.carrier Q.carrier ⋙ K :=
  γT.leftIso ≪≫ Functor.isoWhiskerRight γP.leftIso _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (tripleFirstIso γP γT ≪≫ (firstJunctionIso γP γT γQ α).symm)

/-- The central structure for `A` on pairs respects tensor products. -/
theorem compositeLeftIso_isMonoidal :
    NatTrans.IsMonoidal (compositeLeftIso γP γT γQ α).hom := by
  have := γP.leftIso_isMonoidal
  have := γT.leftIso_isMonoidal
  unfold compositeLeftIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

omit [NatTrans.IsMonoidal α.hom] in
/-- The central structure for `F` on pairs of objects of `C` and `Q`. -/
noncomputable def compositeRightIso :
    T.rightFunctor ≅ Q.rightFunctor ⋙ inclRight C.carrier Q.carrier ⋙ K :=
  γT.rightIso ≪≫ Functor.isoWhiskerLeft _ (tripleThirdIso γP γT ≪≫
      Functor.isoWhiskerLeft _ (restJunctionIso γP γT γQ α) ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γQ.rightIso.symm _

/-- The central structure for `F` on pairs respects tensor products. -/
theorem compositeRightIso_isMonoidal :
    NatTrans.IsMonoidal (compositeRightIso γP γT γQ α).hom := by
  have := γT.rightIso_isMonoidal
  have := γQ.rightIso_isMonoidal
  unfold compositeRightIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  repeat' apply +allowSynthFailures NatTrans.IsMonoidal.comp

omit [NatTrans.IsMonoidal α.hom] [K.Monoidal] in
/-- The middle isomorphism on pairs is the one of triples. -/
theorem compositeMiddle_junction (b : B.carrier) :
    (compositeMiddle γP γT γQ α).hom.app b ≫
        K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) ≫ α.hom.app (rightB b) =
      K.map (𝟙 (C.rightFunctor.obj b) ×ₘ ε γQ.proj) ≫ α.hom.app (leftB b) ≫
        tripleMiddleB γP γT b := by
  simp only [compositeMiddle, firstJunctionIso, restJunctionIso, tripleFirstIso, tripleSecondIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc]
  change K.map (𝟙 (C.rightFunctor.obj b) ×ₘ ε γQ.proj) ≫ α.hom.app (leftB b) ≫ 𝟙 _ ≫
      γT.proj.map (𝟙 (γP.proj.obj (C.rightFunctor.obj b, 𝟙_ D.carrier)) ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
          γT.proj.map
              (𝟙 (γP.proj.obj (𝟙_ C.carrier, D.leftFunctor.obj b)) ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
            𝟙 _ ≫ α.inv.app (rightB b) ≫
              K.map (𝟙 (𝟙_ C.carrier) ×ₘ
                  𝟙 (γQ.proj.obj (D.leftFunctor.obj b, 𝟙_ G.carrier))) ≫
                K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.inv.app b) ≫
                  K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) ≫ α.hom.app (rightB b) = _
  have hK : K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.inv.app b) ≫
      K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (Prod.ext (Category.id_comp _)
      (γQ.leftIso.inv_hom_id_app b))).trans (K.map_id _))
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  erw [reassoc_of% hK]
  erw [γT.proj.map_id, γT.proj.map_id, K.map_id]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
    α.inv_hom_id_app, Category.comp_id]
  rfl

omit [NatTrans.IsMonoidal α.hom] [K.Monoidal] in
/-- The central structure for `A` on pairs is the one on triples. -/
theorem compositeLeftIso_junction (a : A.carrier) :
    (compositeLeftIso γP γT γQ α).hom.app a ≫
        K.map (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj) ≫
          α.hom.app (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier)) =
      tripleLeft γP γT a := by
  simp only [compositeLeftIso, firstJunctionIso, tripleFirstIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc]
  change γT.leftIso.hom.app a ≫ γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
      γT.proj.map (𝟙 (γP.proj.obj (C.leftFunctor.obj a, 𝟙_ D.carrier)) ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        𝟙 _ ≫ α.inv.app (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier)) ≫
          K.map (𝟙 (C.leftFunctor.obj a) ×ₘ η γQ.proj) ≫
            K.map (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj) ≫
              α.hom.app (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier)) = _
  have hK : K.map (𝟙 (C.leftFunctor.obj a) ×ₘ η γQ.proj) ≫
      K.map (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj) = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (Prod.ext (Category.id_comp _)
      (Functor.Monoidal.η_ε γQ.proj))).trans (K.map_id _))
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _))
  erw [reassoc_of% hK, γT.proj.map_id]
  erw [Category.id_comp, Category.id_comp, α.inv_hom_id_app]
  rfl

omit [NatTrans.IsMonoidal α.hom] [K.Monoidal] in
/-- The central structure for `F` on pairs is the one on triples. -/
theorem compositeRightIso_junction (x : F.carrier) :
    (compositeRightIso γP γT γQ α).hom.app x ≫
        K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) ≫
          α.hom.app (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x)) =
      tripleRight γP γT x := by
  simp only [compositeRightIso, restJunctionIso, tripleThirdIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc]
  change γT.rightIso.hom.app x ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.rightFunctor.obj x)) ≫
      𝟙 _ ≫ α.inv.app (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x)) ≫
        K.map (𝟙 (𝟙_ C.carrier) ×ₘ 𝟙 (γQ.proj.obj (𝟙_ D.carrier, G.rightFunctor.obj x))) ≫
          K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x) ≫
            K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) ≫
              α.hom.app (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x)) = _
  have hK : K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x) ≫
      K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (Prod.ext (Category.id_comp _)
      (γQ.rightIso.inv_hom_id_app x))).trans (K.map_id _))
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _))
  erw [reassoc_of% hK, K.map_id]
  erw [Category.id_comp, Category.id_comp, α.inv_hom_id_app]
  rfl

section Crossings

variable (hK : ∀ c, IsCocontinuousLinear k ((Functor.curry.obj K).obj c))

include hK in
/-- The middle isomorphism on pairs crosses pairs by the half-braidings. -/
theorem compositeMiddle_crossing (b : B.carrier) (p : C.carrier × Q.carrier) :
    pairCrossing K (C.central.right.obj b) (𝟙_ _) p ≫
        K.obj p ◁ (compositeMiddle γP γT γQ α).hom.app b =
      (compositeMiddle γP γT γQ α).hom.app b ▷ K.obj p ≫
        pairCrossing K (𝟙_ _) (Q.central.left.obj b) p := by
  refine crossing_ext γQ hK ((compositeMiddle γP γT γQ α).hom.app b)
    (fun p ↦ pairCrossing K (C.central.right.obj b) (𝟙_ _) p)
    (fun p ↦ pairCrossing K (𝟙_ _) (Q.central.left.obj b) p)
    (fun f ↦ pairCrossing_naturality_pair K (C.central.right.obj b) (𝟙_ _) f)
    (fun f ↦ pairCrossing_naturality_pair K (𝟙_ _) (Q.central.left.obj b) f) (fun y ↦ ?_) p
  have : IsIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) ≫ α.hom.app (rightB b)) :=
    (K.mapIso (asIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b)) ≪≫ α.app (rightB b)).isIso_hom
  exact crossing_transfer
    (jl := K.map (𝟙 (C.rightFunctor.obj b) ×ₘ ε γQ.proj) ≫ α.hom.app (leftB b))
    this ((compositeMiddle_junction γP γT γQ α b).trans (Category.assoc _ _ _).symm)
    (pairCrossing_junction γP γT γQ α (C.central.right.obj b) (𝟙_ _) (𝟙_ _) (𝟙_ _) (ε γQ.proj) y
      (crossing_ε γQ.proj y.2))
    (pairCrossing_junction γP γT γQ α (𝟙_ _) (Q.central.left.obj b) (D.central.left.obj b) (𝟙_ _)
      (γQ.leftIso.hom.app b) y (γQ.leftIso_crossing b y.2))
    (tripleMiddleB_crossing γP γT b y)

include hK in
/-- The central structure for `A` on pairs crosses pairs by the half-braidings. -/
theorem compositeLeftIso_crossing (a : A.carrier) (p : C.carrier × Q.carrier) :
    ((T.central.left.obj a).2.β (K.obj p)).hom ≫
        K.obj p ◁ (compositeLeftIso γP γT γQ α).hom.app a =
      (compositeLeftIso γP γT γQ α).hom.app a ▷ K.obj p ≫
        pairCrossing K (C.central.left.obj a) (𝟙_ _) p := by
  refine crossing_ext γQ hK ((compositeLeftIso γP γT γQ α).hom.app a)
    (fun p ↦ ((T.central.left.obj a).2.β (K.obj p)).hom)
    (fun p ↦ pairCrossing K (C.central.left.obj a) (𝟙_ _) p)
    (fun f ↦ (T.central.left.obj a).2.naturality (K.map f))
    (fun f ↦ pairCrossing_naturality_pair K (C.central.left.obj a) (𝟙_ _) f) (fun y ↦ ?_) p
  have : IsIso (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (K.map (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj) ≫
      α.hom.app (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier))) :=
    (K.mapIso (asIso (𝟙 (C.leftFunctor.obj a) ×ₘ ε γQ.proj)) ≪≫
      α.app (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier))).isIso_hom
  refine crossing_transfer (jl := 𝟙 _) this
    ((compositeLeftIso_junction γP γT γQ α a).trans (Category.id_comp _).symm) ?_
    (pairCrossing_junction γP γT γQ α (C.central.left.obj a) (𝟙_ _) (𝟙_ _) (𝟙_ _) (ε γQ.proj) y
      (crossing_ε γQ.proj y.2))
    (tripleLeft_crossing γP γT a y)
  rw [tensorHom_id, id_tensorHom]
  exact ((T.central.left.obj a).2.naturality (α.hom.app y)).symm

include hK in
/-- The central structure for `F` on pairs crosses pairs by the half-braidings. -/
theorem compositeRightIso_crossing (x : F.carrier) (p : C.carrier × Q.carrier) :
    ((T.central.right.obj x).2.β (K.obj p)).hom ≫
        K.obj p ◁ (compositeRightIso γP γT γQ α).hom.app x =
      (compositeRightIso γP γT γQ α).hom.app x ▷ K.obj p ≫
        pairCrossing K (𝟙_ _) (Q.central.right.obj x) p := by
  refine crossing_ext γQ hK ((compositeRightIso γP γT γQ α).hom.app x)
    (fun p ↦ ((T.central.right.obj x).2.β (K.obj p)).hom)
    (fun p ↦ pairCrossing K (𝟙_ _) (Q.central.right.obj x) p)
    (fun f ↦ (T.central.right.obj x).2.naturality (K.map f))
    (fun f ↦ pairCrossing_naturality_pair K (𝟙_ _) (Q.central.right.obj x) f) (fun y ↦ ?_) p
  have : IsIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) ≫
      α.hom.app (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x))) :=
    (K.mapIso (asIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x)) ≪≫
      α.app (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x))).isIso_hom
  refine crossing_transfer (jl := 𝟙 _) this
    ((compositeRightIso_junction γP γT γQ α x).trans (Category.id_comp _).symm) ?_
    (pairCrossing_junction γP γT γQ α (𝟙_ _) (Q.central.right.obj x) (𝟙_ _)
      (G.central.right.obj x) (γQ.rightIso.hom.app x) y (γQ.rightIso_crossing x y.2))
    (tripleRight_crossing γP γT x y)
  rw [tensorHom_id, id_tensorHom]
  exact ((T.central.right.obj x).2.naturality (α.hom.app y)).symm

end Crossings

end CentralAlgebraComposition

end Canon
