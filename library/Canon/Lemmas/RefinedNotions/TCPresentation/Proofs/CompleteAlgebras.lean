import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.UpleSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompleteSegal

/-!
# Algebras in complete rows are complete

The algebras in the rows of a symmetric monoidal ∞-category form a homotopy monomorphism to the maps
with values in these rows.  So they form complete Segal spaces if the rows do.

## Main results

* `RefinedNotions.rowAlgFunctor`: the algebras in the rows, as a functor.
* `RefinedNotions.isCompleteSegalSpace_rowAlgFunctor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open InfinityCat hiding sliceFunctor
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace RefinedNotions

/-- A homotopy monomorphism to the fibre of a Kan fibration gives one to the homotopy fibre. -/
theorem isHomotopyPullback_diag_lift {A F S N D : SSet.{u}} [A.KanComplex] [F.KanComplex]
    [S.KanComplex] [N.KanComplex] [D.KanComplex] {t : A ⟶ F} {i : F ⟶ S} {d : F ⟶ D} {p : S ⟶ N}
    {w : D ⟶ N} [Fibration p] (sq : IsPullback i d p w) (ht : IsHomotopyPullback (𝟙 A) (𝟙 A) t t)
    {a : A ⟶ S} {b : A ⟶ D} (ha : t ≫ i = a) (hb : t ≫ d = b) (h : a ≫ p = b ≫ w) :
    IsHomotopyPullback (𝟙 A) (𝟙 A) (hoPullback.lift h) (hoPullback.lift h) := by
  subst ha hb
  have := kanComplex_hoPullback p w
  have e : hoPullback.lift h = t ≫ hoPullback.lift sq.w := (hoPullback.comp_lift _ _).symm
  rw [e]
  exact isHomotopyPullback_diag_comp ht (isHomotopyPullback_diag_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq))

/-- The cores of the maps out of `J` to the maps out of `O`. -/
noncomputable def coreMapsTensorIso (O J : SSet.{u}) : ihom O ⋙ coreMaps J ≅ coreMaps (O ⊗ J) :=
  NatIso.ofComponents (fun V =>
    { hom := InfinityCat.coreMap ((ihomTensorIso O J).hom.app V)
      inv := InfinityCat.coreMap ((ihomTensorIso O J).inv.app V)
      hom_inv_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).hom_inv_id_app V)).trans
          (InfinityCat.coreMap_id _))
      inv_hom_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).inv_hom_id_app V)).trans
          (InfinityCat.coreMap_id _)) })
    fun f => (InfinityCat.coreMap_comp _ _).symm.trans
      ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).hom.naturality f)).trans
        (InfinityCat.coreMap_comp _ _))

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma) (I : Fin n → SimplexCategory)
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

/-- The algebras of the rows. -/
noncomputable def rowAlgFunctor : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj l := (rowAlg π n k I l.unop : SSet.{u})
  map w := rowAlgShift k I hπ hdeg w.unop
  map_id l := rowAlgShift_id k I hπ hdeg l.unop
  map_comp w w' := (rowAlgShift_comp k I hπ hdeg w'.unop w.unop).symm

/-- The values of the algebras of the rows. -/
noncomputable def rowAlgFunctorValue :
    rowAlgFunctor k I hπ hdeg ⟶ 𝒱 ⋙ ihom (NDelta.over.{u} I) where
  app l := rowAlgValue π k I l.unop ≫ valueIncl π k I l.unop
  naturality l l' w := by
    show rowAlgShift k I hπ hdeg w.unop ≫ rowAlgValue π k I l'.unop ≫ valueIncl π k I l'.unop = _
    rw [← Category.assoc, rowAlgShift_value, Category.assoc, valueMap_incl, ← Category.assoc]
    rfl

/-- The values over the base. -/
theorem isPullback_valueIncl (himg : ∀ l, IsIso ((imageRowIncl 𝒱).app l))
    (l : Fin m → SimplexCategory) :
    IsPullback (valueIncl π k I l) (toNervePoint _)
      ((ihom (NDelta.over.{u} I)).map (Y := NFin.{u}) (π.app (op l)))
      (SSet.const (homVertexEquiv _ NFin.{u} (valueBase k I))) := by
  have := himg (op l)
  refine IsPullback.of_iso (isPullback_fibre_toPoint ((ihom (NDelta.over.{u} I)).map
    ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u}))
      (homVertexEquiv _ NFin.{u} (valueBase k I))) (Iso.refl _)
        (asIso ((ihom (NDelta.over.{u} I)).map ((imageRowIncl 𝒱).app (op l)))) (Iso.refl _)
          (Iso.refl _) (Category.id_comp _).symm rfl ?_ rfl
  exact (Category.comp_id _).trans ((ihom _).map_comp _ _)

include hπ in
/-- The algebras of the rows form complete Segal spaces if the rows do. -/
theorem isCompleteSegalSpace_rowAlgFunctor (himg : ∀ l, IsIso ((imageRowIncl 𝒱).app l))
    (J : SSet.{u}) (s : SimplexCategory ⥤ (Fin m → SimplexCategory))
    (hs : IsCompleteSegalSpace (s.op ⋙ 𝒱 ⋙ coreMaps (NDelta.over.{u} I ⊗ J)))
    (hT : IsSegalSpace (s.op ⋙ rowAlgFunctor k I hπ hdeg ⋙ coreMaps J)) :
    IsCompleteSegalSpace (s.op ⋙ rowAlgFunctor k I hπ hdeg ⋙ coreMaps J) := by
  let O := NDelta.over.{u} I
  let F : SSet.{u} ⥤ SSet.{u} := ihom O ⋙ coreMaps J
  let v := homVertexEquiv O NFin.{u} (valueBase k I)
  let D := (coreMaps J).obj (nerve (DeltaN.{u} 0))
  let S : SimplicialObject SSet.{u} := s.op ⋙ 𝒱 ⋙ F
  let p : S ⟶ (Functor.const _).obj (F.obj NFin.{u}) :=
    { app a := F.map (π.app (s.op.obj a))
      naturality a b f := by
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact (F.map_comp _ _).symm.trans (congrArg F.map ((π.naturality _).trans
          (Category.comp_id _))) }
  let w : (Functor.const SimplexCategoryᵒᵖ).obj D ⟶ (Functor.const _).obj (F.obj NFin.{u}) :=
    (Functor.const _).map ((coreMaps J).map (SSet.const v))
  let a : s.op ⋙ rowAlgFunctor k I hπ hdeg ⋙ coreMaps J ⟶ S :=
    Functor.whiskerLeft s.op (Functor.whiskerRight (rowAlgFunctorValue k I hπ hdeg) (coreMaps J))
  let b : s.op ⋙ rowAlgFunctor k I hπ hdeg ⋙ coreMaps J ⟶ (Functor.const _).obj D :=
    { app _ := (coreMaps J).map (toNervePoint _)
      naturality _ _ _ := by
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact ((coreMaps J).map_comp _ _).symm }
  have hab : a ≫ p = b ≫ w := by
    refine NatTrans.ext (funext fun c => ?_)
    refine ((coreMaps J).map_comp _ _).symm.trans (Eq.trans (congrArg (coreMaps J).map ?_)
      ((coreMaps J).map_comp _ _))
    refine (Category.assoc _ _ _).trans ((congrArg _ (isPullback_valueIncl k I himg _).w).trans ?_)
    rfl
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have kK (Q : SSet.{u}) [Quasicategory Q] : SSet.KanComplex ((coreMaps J).obj Q) :=
    InfinityCat.kanComplex_core ((ihom J).obj Q)
  have hS : IsCompleteSegalSpace S :=
    hs.of_iso (Functor.isoWhiskerLeft s.op (Functor.isoWhiskerLeft 𝒱 (coreMapsTensorIso O J).symm))
  have hD := (isCompleteSegalSpace_const_iff D).2 (kK _)
  have hN := (isCompleteSegalSpace_const_iff (F.obj NFin.{u})).2 (kK _)
  have key (c : SimplexCategoryᵒᵖ) : IsHomotopyPullback (𝟙 _) (𝟙 _)
      ((hoPullbackFunctor.lift hab).app c) ((hoPullbackFunctor.lift hab).app c) := by
    let l := s.obj c.unop
    have hl := (hπ (op l)).1
    have := hl.1
    have : Quasicategory (𝒱.obj (op l)) :=
      quasicategory_of_innerFibration (Y := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
    have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
    have := quasicategory_rowAlg (n := n) hπ k I l
    let q : 𝒱.obj (op l) ⟶ NFin.{u} := π.app (op l)
    have hf : Fibration (InfinityCat.coreMap ((ihom J).map ((ihom O).map q))) := by
      have := InfinityCat.fibration_coreMap_ihom_map q hl.exists_lift_equivalence (O ⊗ J)
      have e : (ihom O ⋙ coreMaps J).map q = (coreMapsTensorIso O J).hom.app _ ≫
          (coreMaps (O ⊗ J)).map q ≫ (coreMapsTensorIso O J).inv.app _ :=
        (NatIso.naturality_1 (coreMapsTensorIso O J).symm q).symm
      have : Fibration ((coreMaps (O ⊗ J)).map q) := this
      have h : Fibration ((ihom O ⋙ coreMaps J).map q) := by
        rw [e]
        infer_instance
      exact h
    have sq := (InfinityCat.isPullback_coreMap
      (((isPullback_valueIncl (π := π) k I himg l).map (ihom J)).flip)).flip
    have hv := (isHomotopyPullback_coreMap_iff_sset (a := (ihom J).map (𝟙 _))
      (b := (ihom J).map (𝟙 _)) (f := (ihom J).map (rowAlgValue π k I l))
      (g := (ihom J).map (rowAlgValue π k I l)) rfl).2 (by
        rw [CategoryTheory.Functor.map_id, SSet.coreMap_id]
        exact isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    rw [CategoryTheory.Functor.map_id, InfinityCat.coreMap_id] at hv
    have := fun (Q : SSet.{u}) [Quasicategory Q] => InfinityCat.kanComplex_core ((ihom J).obj Q)
    exact isHomotopyPullback_diag_lift sq hv ((coreMaps J).map_comp _ _).symm
      ((coreMaps J).map_comp _ _).symm (NatTrans.congr_app hab c)
  exact isCompleteSegalSpace_of_diag_app hT (isCompleteSegalSpace_hoPullbackFunctor p w hS hN hD)
    (hoPullbackFunctor.lift hab) (key _) (key _)

end RefinedNotions
