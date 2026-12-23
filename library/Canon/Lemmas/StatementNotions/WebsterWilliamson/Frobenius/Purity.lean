import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Splitting
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.OperatorLift

/-!
# Operators on weight pieces

If the maps of a list of closed sets are injective and surjective on hypercohomology, the operator
on the hypercohomology of the graded pieces is a scalar as soon as it is on the hypercohomology of
the complex of sheaves.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Square

variable {C : Type*} [Category* C] {A B A' B' : C} (a : A ≅ A') (b : B ≅ B') {f : A ⟶ B}
  {g : A' ⟶ B'} (h : f ≫ b.hom = a.hom ≫ g)

include h

theorem mono_of_square (hg : Mono g) : Mono f := by
  rw [(Iso.eq_comp_inv b).2 h]
  infer_instance

theorem epi_of_square (hg : Epi g) : Epi f := by
  rw [(Iso.eq_comp_inv b).2 h]
  infer_instance

end Square

section Scalar

variable {C : Type*} [Category* C] {G : C ⥤ ModuleCat.{0} ℂ} {T : G ⟶ G} {μ : ℂ} {A B E : C}

theorem app_eq_smul_of_mono (f : A ⟶ B) (hf : Mono (G.map f)) (h : T.app B = μ • 𝟙 _) :
    T.app A = μ • 𝟙 _ := by
  rw [← cancel_mono (G.map f), ← T.naturality, h]
  simp

theorem app_eq_smul_of_epi (f : A ⟶ B) (hf : Epi (G.map f)) (h : T.app A = μ • 𝟙 _) :
    T.app B = μ • 𝟙 _ := by
  rw [← cancel_epi (G.map f), T.naturality, h]
  simp

theorem app_mappingCone_eq_smul [Preadditive C] [HasBinaryBiproducts C] [G.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) {c c' : ℤ} (hc : c + 1 = c')
    (hK : T.app (K.X c') = μ • 𝟙 _) (hL : T.app (L.X c) = μ • 𝟙 _) :
    T.app ((CochainComplex.mappingCone f).X c) = μ • 𝟙 _ := by
  rw [← Category.id_comp (T.app _), ← G.map_id, ← CochainComplex.mappingCone.id_X f c c' hc,
    G.map_add, Preadditive.add_comp, G.map_comp, G.map_comp, Category.assoc, Category.assoc,
    T.naturality, T.naturality, hK, hL]
  simp

end Scalar

namespace FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} (φ : X ⟶ X)

/-- The operator on hypercohomology in degree `t`. -/
def hypercohomologyOperator (t : ℤ) : hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _ ⟶
    hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _ :=
  Functor.whiskerLeft (hypercohomology φ t) (StatementNotions.EndofunctorCoalgebra.structureMap _)

variable {φ} {t : ℤ}

/-- The hypercohomology of the graded pieces, without its operator. -/
theorem exists_pieceGroup_iso (L : List (InvariantClosed φ × Bool)) (c : ℤ) :
    Nonempty ((localComplex L ⋙ HomologicalComplex.eval _ _ c) ⋙ hypercohomology φ t ⋙
      Endofunctor.Coalgebra.forget _ ≅
        forgetPlus φ ⋙ pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c) :=
  (nonempty_operatorLift φ L t).map fun x ↦
    Functor.isoWhiskerRight x.iso (HomologicalComplex.eval _ _ c)

variable {E : DerivedCategory.Plus (FrobeniusSheaf φ)} (Z : InvariantClosed φ)
  (L : List (InvariantClosed φ × Bool)) (c : ℤ)

theorem mono_map_supported
    (h : Mono ((pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c).map
      ((supportPlusMap ℂ Z.1).app ((forgetPlus φ).obj E)))) :
    Mono ((hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _).map
      (((localComplex L).map ((derivedMap (kernel.ι (restriction Z.compl))).app E)).f c)) := by
  obtain ⟨x, hx⟩ := exists_supportLift Z
  obtain ⟨i⟩ := exists_pieceGroup_iso (t := t) L c
  let F := pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c
  exact mono_of_square (i.app _) (i.app _) (i.hom.naturality _)
    (mono_of_square (F.mapIso (x.iso.app E)) (F.mapIso (idLift.iso.app E))
      ((F.map_comp _ _).symm.trans ((congrArg F.map (hx.iso E)).trans (F.map_comp _ _))) h)

theorem epi_map_restricted
    (h : Epi ((pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c).map
      ((cutClosedPlusMap ℂ Z.1).app ((forgetPlus φ).obj E)))) :
    Epi ((hypercohomology φ t ⋙ Endofunctor.Coalgebra.forget _).map
      (((localComplex L).map ((derivedMap (restriction Z.toSet)).app E)).f c)) := by
  obtain ⟨x, hx⟩ := exists_restrictLift Z
  obtain ⟨i⟩ := exists_pieceGroup_iso (t := t) L c
  let F := pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c
  exact epi_of_square (i.app _) (i.app _) (i.hom.naturality _)
    (epi_of_square (F.mapIso (idLift.iso.app E)) (F.mapIso (x.iso.app E))
      ((F.map_comp _ _).symm.trans ((congrArg F.map (hx.iso E)).trans (F.map_comp _ _))) h)

variable {Z L} {μ : ℂ}

theorem hypercohomologyOperator_rightDerivedId
    (h : ∀ c, (hypercohomologyOperator φ t).app (((localComplex L).obj E).X c) = μ • 𝟙 _) :
    (hypercohomologyOperator φ t).app
      (((localComplex L).obj ((𝟭 _).rightDerivedFunctorPlus.obj E)).X c) = μ • 𝟙 _ :=
  app_eq_smul_of_mono (((localComplex L).map ((rightDerivedIdIso _).hom.app E)).f c) inferInstance
    (h c)

theorem hypercohomologyOperator_cons_true
    (h : ∀ c, (hypercohomologyOperator φ t).app (((localComplex L).obj E).X c) = μ • 𝟙 _)
    (h' : ∀ c, Mono ((pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c).map
      ((supportPlusMap ℂ Z.1).app ((forgetPlus φ).obj E)))) :
    (hypercohomologyOperator φ t).app (((localComplex ((Z, true) :: L)).obj E).X c) = μ • 𝟙 _ :=
  app_mappingCone_eq_smul
    ((localComplex L).map ((derivedMap (kernel.ι (restriction Z.compl))).app E)) rfl
    (app_eq_smul_of_mono _ (mono_map_supported Z L _ (h' _))
      (hypercohomologyOperator_rightDerivedId _ h)) (hypercohomologyOperator_rightDerivedId _ h)

theorem hypercohomologyOperator_cons_false
    (h : ∀ c, (hypercohomologyOperator φ t).app (((localComplex L).obj E).X c) = μ • 𝟙 _)
    (h' : ∀ c, Epi ((pieceGroup t (L.map fun Z ↦ (Z.1.1, Z.2)) c).map
      ((cutClosedPlusMap ℂ Z.1).app ((forgetPlus φ).obj E)))) :
    (hypercohomologyOperator φ t).app (((localComplex ((Z, false) :: L)).obj E).X c) = μ • 𝟙 _ :=
  app_mappingCone_eq_smul ((localComplex L).map ((derivedMap (restriction Z.toSet)).app E)) rfl
    (hypercohomologyOperator_rightDerivedId _ h) (app_eq_smul_of_epi _
      (epi_map_restricted Z L _ (h' _)) (hypercohomologyOperator_rightDerivedId _ h))

variable (L) in
/-- The operator on the hypercohomology of the graded pieces is a scalar. -/
theorem hypercohomologyOperator_localComplex
    (hE : (hypercohomologyOperator φ t).app E = μ • 𝟙 _)
    (hL : Splits t ((forgetPlus φ).obj E) (L.map fun Z ↦ (Z.1.1, Z.2))) (c : ℤ) :
    (hypercohomologyOperator φ t).app (((localComplex L).obj E).X c) = μ • 𝟙 _ := by
  induction L generalizing c with
  | nil =>
    by_cases hc : c = 0
    · subst hc
      change (hypercohomologyOperator φ t).app
        (((HomologicalComplex.single _ (.up ℤ) 0).obj E).X 0) = _
      exact app_eq_smul_of_mono (HomologicalComplex.singleObjXSelf _ 0 E).hom inferInstance hE
    · exact (Functor.map_isZero _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hc)).eq_of_src _ _
  | cons Z L ih =>
    obtain ⟨Z, _ | _⟩ := Z
    · obtain _ | _ | ⟨hL, h⟩ := hL
      exact hypercohomologyOperator_cons_false c (ih hL) h
    · obtain _ | ⟨hL, h⟩ := hL
      exact hypercohomologyOperator_cons_true c (ih hL) h

end FrobeniusSheaf

end WebsterWilliamson
