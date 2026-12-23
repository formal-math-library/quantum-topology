import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.SuperModels
import Canon.Lemmas.ShortProofs.WittVertices.Comparison
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Names

/-!
# Names as morphisms from words

Let `A` be a category equivalent to super vector spaces.  The words in `A` form a linear Gray monoid
over super vector spaces.  The morphisms from it to another one are the names for the values of its
central functor at the objects of `A`.

## Main definitions

* `StatementNotions.letterNames A`: the words of one letter, as names.
* `StatementNotions.frame N`: the morphism from words given by names.

## Main results

* `StatementNotions.existsUnique_map_letterNames`: the universal property.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (precompIso)
open ShortProofs.HigherFusion.WittVertices

section Equivalence

variable {B C D : Type*} [Category B] [Category C] [Category D] {F F' : C ⥤ D} (e : B ≌ C)
  {G : B ⥤ D}

/-- A functor composed with an equivalence, in terms of the functor composed with its inverse. -/
def postcompIso (φ : e.inverse ⋙ G ≅ F) : e.functor ⋙ F ≅ G :=
  Functor.isoWhiskerLeft e.functor φ.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm G ≪≫ G.leftUnitor

/-- The two constructions are inverse to each other. -/
theorem precompIso_postcompIso (φ : e.inverse ⋙ G ≅ F) : precompIso F e (postcompIso e φ) = φ := by
  ext c
  have h := φ.hom.naturality (e.counitIso.hom.app c)
  have h' := e.unit_inverse_comp c
  dsimp at h h'
  simp only [precompIso, postcompIso]
  simp [← h, ← Functor.map_comp_assoc, h']

/-- Values at the image of an object. -/
theorem precompIso_app (i : e.functor ⋙ F ≅ G) (b : B) :
    (precompIso F e i).hom.app (e.functor.obj b) ≫ i.hom.app b = G.map (e.unitIso.inv.app b) := by
  have h := i.hom.naturality (e.unitIso.inv.app b)
  have h' : e.counitIso.hom.app (e.functor.obj b) = e.functor.map (e.unitIso.inv.app b) :=
    e.counit_app_functor b
  dsimp at h
  simp [precompIso, h', h]

/-- Isomorphic functors give isomorphic composites. -/
theorem precompIso_trans (θ : F ≅ F') (i : e.functor ⋙ F' ≅ G) :
    precompIso F e (Functor.isoWhiskerLeft e.functor θ ≪≫ i) ≪≫ θ = precompIso F' e i := by
  ext c
  simp [precompIso]

variable [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D] [e.functor.Monoidal]
  [e.inverse.Monoidal] [e.IsMonoidal] [F.Monoidal] [G.Monoidal]

instance isMonoidal_precompIso (i : e.functor ⋙ F ≅ G) [NatTrans.IsMonoidal i.hom] :
    NatTrans.IsMonoidal (precompIso F e i).hom := by
  simp only [precompIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

instance isMonoidal_postcompIso (φ : e.inverse ⋙ G ≅ F) [NatTrans.IsMonoidal φ.hom] :
    NatTrans.IsMonoidal (postcompIso e φ).hom := by
  simp only [postcompIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

end Equivalence

variable {k : Type u} [Field k] (A : SVectNondegenerate k) [A.embedding.IsEquivalence]

/-- The equivalence of super vector spaces with `A`. -/
noncomputable def superEquiv : (SuperVec k).1 ≌ A.carrier := A.embedding.asEquivalence

instance : (superEquiv A).functor.Additive := A.embedding_linear.1

instance : (superEquiv A).functor.Linear k := A.embedding_linear.2.1

noncomputable instance : (superEquiv A).functor.Braided := A.braided

instance : (superEquiv A).inverse.Additive := (superEquiv A).inverse_additive

instance : (superEquiv A).inverse.Linear k := (superEquiv A).inverseLinear k

noncomputable instance : (superEquiv A).inverse.Braided := inverseBraided (superEquiv A)

instance : (superEquiv A).IsMonoidal := isMonoidal_inverseMonoidal (superEquiv A)

/-- The words of one letter, as names for the values of the central functor. -/
noncomputable def letterNames :
    VertexNames (positiveContext A).1 0 (superEquiv A).inverse.obj where
  name a := (single A.carrier).obj a
  iso a := (single A.carrier).mapIso ((superEquiv A).counitIso.app a)

variable {A} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

section Unique

variable (Φ Ψ : (positiveContext A).1 ⟶ Y)

/-- The strict functor of a morphism from words. -/
noncomputable def ofWords : positiveGray A.carrier k ⟶ Y.toGrayCat := Φ.functor

/-- The compatibility of a morphism from words with the central functors. -/
noncomputable def ofWordsIso :
    (((superEquiv A).functor ⋙ single A.carrier) ⋙ positiveToEndUnit k A.carrier 0) ⋙
      LinearGrayCat.Functor.endMap (ofWords Φ) 0 ≅ Y.central.fn 0 :=
  Φ.compat.iso 0

instance : NatTrans.IsMonoidal (ofWordsIso Φ).hom := Φ.compat.isMonoidal 0

/-- The compatibility at words of one letter. -/
noncomputable def ofLettersIso :
    (superEquiv A).functor ⋙ single A.carrier ⋙ onWords (ofWords Φ) ≅ Y.central.fn 0 :=
  (Functor.associator _ (single A.carrier) _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    ofWordsIso Φ

instance : NatTrans.IsMonoidal (ofLettersIso Φ).hom := by
  simp only [ofLettersIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The compatibility at words of one letter is that of the morphism. -/
theorem ofLettersIso_app (e : (SuperVec k).1) :
    (ofLettersIso Φ).hom.app e = (Φ.compat.iso 0).hom.app e :=
  (Category.id_comp _).trans (Category.id_comp _)

/-- The values at letters are those of the central functor. -/
noncomputable def lettersIso :
    (superEquiv A).inverse ⋙ Y.central.fn 0 ≅ single A.carrier ⋙ onWords (ofWords Φ) :=
  precompIso _ (superEquiv A) (ofLettersIso Φ)

instance : NatTrans.IsMonoidal (lettersIso Φ).hom :=
  isMonoidal_precompIso (superEquiv A) (ofLettersIso Φ)

/-- It consists of the images of the letters. -/
theorem lettersIso_app (a : A.carrier) :
    (lettersIso Φ).app a = ((letterNames A).map Φ).iso a := by
  refine Iso.ext ?_
  have h : (ofLettersIso Φ).inv.app ((superEquiv A).inverse.obj a) =
      (compatIso Φ 0 ((superEquiv A).inverse.obj a)).inv :=
    (Iso.inv_eq_inv ((ofLettersIso Φ).app _) (compatIso Φ 0 _)).2 (ofLettersIso_app Φ _)
  change ((ofLettersIso Φ).inv.app _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) = _
  rw [h, Category.id_comp, Category.comp_id]
  rfl

variable {Φ Ψ}

/-- Morphisms from words are determined by the images of the letters. -/
theorem eq_of_map_letterNames (h : (letterNames A).map Φ = (letterNames A).map Ψ) : Φ = Ψ := by
  let θ := (lettersIso Φ).symm ≪≫ lettersIso Ψ
  have : NatTrans.IsMonoidal θ.hom := by
    simp only [θ, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hθ (a : A.carrier) : ∃ p, θ.hom.app a = eqToHom p := by
    have (N M : VertexNames Y 0 (superEquiv A).inverse.obj) (h : N = M) :
        ∃ p, (N.iso a).inv ≫ (M.iso a).hom = eqToHom p := by
      subst h
      exact ⟨rfl, Iso.inv_hom_id _⟩
    have := this _ _ h
    rw [← lettersIso_app, ← lettersIso_app] at this
    exact this
  have hend : LinearGrayCat.Functor.endMap (ofWords Φ) 0 =
      LinearGrayCat.Functor.endMap (ofWords Ψ) 0 := endMap_eq_of_single θ hθ
  refine CentralCat.Hom.ext' (functor_eq_of_endMap_eq hend) fun i e => ?_
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain ⟨p, hp⟩ := hθ ((superEquiv A).functor.obj e)
  have he : θ.hom.app _ ≫ (ofLettersIso Ψ).hom.app e = (ofLettersIso Φ).hom.app e := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (precompIso_app (superEquiv A) (ofLettersIso Ψ) e)).trans ?_)
    exact (Iso.inv_comp_eq ((lettersIso Φ).app _)).2
      (precompIso_app (superEquiv A) (ofLettersIso Φ) e).symm
  rw [hp, ofLettersIso_app, ofLettersIso_app] at he
  exact (heq_of_eq he.symm).trans (eqToHom_comp_heq _ _)

end Unique

section Existence

variable (N : VertexNames Y 0 (superEquiv A).inverse.obj)

/-- Names as a functor. -/
noncomputable def nameFunctor : A.carrier ⥤ Y.toGrayCat.EndUnit 0 :=
  ((superEquiv A).inverse ⋙ Y.central.fn 0).copyObj N.name N.iso

/-- The values of this functor are those of the central functor. -/
noncomputable def nameIso : (superEquiv A).inverse ⋙ Y.central.fn 0 ≅ nameFunctor N :=
  ((superEquiv A).inverse ⋙ Y.central.fn 0).isoCopyObj N.name N.iso

noncomputable instance : (nameFunctor N).Monoidal := Functor.Monoidal.transport (nameIso N)

instance : NatTrans.IsMonoidal (nameIso N).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (nameIso N)

noncomputable instance : (nameFunctor N).Braided where
  braided := (Functor.LaxBraided.ofNatIso (nameIso N)).braided

instance : (nameFunctor N).Additive :=
  have := (Y.central.linear 0).1
  Functor.additive_of_iso (nameIso N)

instance : (nameFunctor N).Linear k :=
  have := (Y.central.linear 0).1
  have := (Y.central.linear 0).2
  Functor.linear_of_iso k (nameIso N)

/-- The compatibility of the morphism given by names with the central functors. -/
noncomputable def frameIso :
    (((superEquiv A).functor ⋙ single A.carrier) ⋙ positiveToEndUnit k A.carrier 0) ⋙
      (extendPositive (nameFunctor N)).endMap 0 ≅ Y.central.fn 0 :=
  Functor.associator _ _ _ ≪≫ Functor.associator _ (single A.carrier) _ ≪≫
    Functor.isoWhiskerLeft (superEquiv A).functor
      ((Functor.associator _ _ _).symm ≪≫ singleExtendIso (nameFunctor N)) ≪≫
      postcompIso (superEquiv A) (nameIso N)

instance : NatTrans.IsMonoidal (frameIso N).hom := by
  simp only [frameIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The morphism from words given by names. -/
noncomputable def frame : (positiveContext A).1 ⟶ Y where
  functor := extendPositive (nameFunctor N)
  compat :=
    { iso := fun i => match i with
        | 0 => frameIso N
      isMonoidal := fun i => match i with
        | 0 => inferInstanceAs (NatTrans.IsMonoidal (frameIso N).hom)
      halfBraiding := fun e {i j} _ => match i, j with
        | 0, 0 => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (halfBraiding_unit_square Y.central e 0 _ _ _) }

/-- The values of the morphism given by names at letters. -/
noncomputable def frameLettersIso :
    single A.carrier ⋙ onWords (ofWords (frame N)) ≅ nameFunctor N :=
  (Functor.associator _ _ _).symm ≪≫ singleExtendIso (nameFunctor N)

/-- The compatibility of the morphism given by names, at words of one letter. -/
theorem ofLettersIso_frame : ofLettersIso (frame N) =
    Functor.isoWhiskerLeft (superEquiv A).functor (frameLettersIso N) ≪≫
      postcompIso (superEquiv A) (nameIso N) := by
  ext e
  rw [ofLettersIso_app]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The morphism given by names sends the letters to the names. -/
theorem map_letterNames_frame : (letterNames A).map (frame N) = N := by
  have h : lettersIso (frame N) ≪≫ frameLettersIso N = nameIso N := by
    rw [lettersIso, ofLettersIso_frame, precompIso_trans, precompIso_postcompIso]
  refine VertexNames.ext_cell (singleExtend_obj (nameFunctor N)) fun a => ?_
  have ha : (frameLettersIso N).hom.app a = eqToHom (singleExtend_obj (nameFunctor N) a) :=
    (Category.id_comp _).trans (singleExtendIso_app (nameFunctor N) a)
  rw [← lettersIso_app]
  have h' : (lettersIso (frame N)).hom.app a ≫ (frameLettersIso N).hom.app a = (N.iso a).hom :=
    congrArg (fun φ : _ ≅ nameFunctor N => φ.hom.app a) h
  refine Eq.trans ?_ ((cell_comp _ _).symm.trans (congrArg cell h'))
  exact (mul_one _).symm.trans (congrArg (_ * ·) ((congrArg cell ha).trans (cell_eqToHom _)).symm)

end Existence

/-- **Names are morphisms from words.** -/
theorem existsUnique_map_letterNames (N : VertexNames Y 0 (superEquiv A).inverse.obj) :
    ∃! Φ : (positiveContext A).1 ⟶ Y, (letterNames A).map Φ = N :=
  ⟨frame N, map_letterNames_frame N, fun _ h =>
    eq_of_map_letterNames (h.trans (map_letterNames_frame N).symm)⟩

end StatementNotions
