import Canon.Lemmas.ShortProofs.WittVertices.PositiveContext

/-!
# Morphisms over a braided category out of a delooping

Let `C` be a braided multifusion category over a braided category `E`: a braided linear functor
leads from `E` to the transparent objects of `C`.  The delooping of `C` is a linear Gray monoid over
`E`.  The morphisms over `E` out of it are the braided functors over `E` from `C` to the
endomorphisms of the unit.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.deloopingOver j hj`: the delooping of `C` over `E`.
* `ShortProofs.HigherFusion.WittVertices.IsRestriction`: the restriction of a morphism to `C`.

## Main results

* `ShortProofs.HigherFusion.WittVertices.exists_isRestriction`: every morphism out of the delooping
  has a restriction.
* `ShortProofs.HigherFusion.WittVertices.existsUnique_isRestriction`: it is the only morphism with
  this restriction, and every braided functor over `E` is a restriction.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory MonoidalCategory HigherFusion TensorCat HigherFusion.LinearTwoCat

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] [BraidedCategory C]
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (j : E ⥤ C) [j.Braided]

section Compatibility

variable {j} {D : LinearGrayCat.{w, u} k (Fin 1)} {J : D.CentralFunctor E} (F : C ⥤ D.EndUnit 0)
  [F.Braided] [F.Additive] [F.Linear k] (θ : j ⋙ F ≅ J.fn 0)

/-- The compatibility of the extension of a functor over `E`. -/
noncomputable def overCompatIso : ((j ⋙ single C) ⋙ positiveToEndUnit k C 0) ⋙
    (extendPositive F).endMap 0 ≅ J.fn 0 :=
  Functor.associator _ _ _ ≪≫ Functor.associator j (single C) _ ≪≫
    Functor.isoWhiskerLeft j ((Functor.associator _ _ _).symm ≪≫ singleExtendIso F) ≪≫ θ

/-- The compatibility of the extension is monoidal. -/
theorem overCompatIso_isMonoidal [NatTrans.IsMonoidal θ.hom] :
    NatTrans.IsMonoidal (overCompatIso F θ).hom := by
  change NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    (Functor.associator j (single C) _).hom ≫
    Functor.whiskerLeft j ((Functor.associator _ _ _).inv ≫ (singleExtendIso F).hom) ≫ θ.hom)
  infer_instance

omit [j.Braided] in
/-- The components of the compatibility. -/
theorem overCompatIso_app (e : E) : (overCompatIso F θ).hom.app e =
    (singleExtendIso F).hom.app (j.obj e) ≫ θ.hom.app e := by
  change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ (singleExtendIso F).hom.app (j.obj e)) ≫ θ.hom.app e = _
  simp only [Category.id_comp]

end Compatibility

variable [j.Additive] [j.Linear k] (hj : ∀ e, mugerCenter C (j.obj e))

/-- The delooping, on positive words, of a braided category `C` over `E`, a linear Gray monoid over
`E`. -/
noncomputable abbrev deloopingOver : CentralCat.{w, u} k (Fin 1) E where
  toGrayCat := positiveGray C k
  central := positiveCentralFunctor (j ⋙ single C) fun e =>
    mugerCenter_map_of_essSurj (single C) (hj e)

variable {j hj} {X : CentralCat.{w, u} k (Fin 1) E}

/-- The functor `F` over `E`, with its isomorphism `θ`, is the restriction of the morphism `f` to
`C`, the words of one letter. -/
def IsRestriction (f : CentralCat.Hom (deloopingOver j hj) X) (F : C ⥤ X.toGrayCat.EndUnit 0)
    [F.Braided] (θ : j ⋙ F ≅ X.central.fn 0) : Prop :=
  ∃ γ : (single C ⋙ positiveToEndUnit k C 0) ⋙ LinearGrayCat.Functor.endMap f.functor 0 ≅ F,
    NatTrans.IsMonoidal γ.hom ∧ (∀ a, ∃ p, γ.hom.app a = eqToHom p) ∧
      ∀ e, (f.compat.iso 0).hom.app e = γ.hom.app (j.obj e) ≫ θ.hom.app e

/-- Every morphism over `E` out of the delooping restricts to a braided functor over `E`. -/
theorem exists_isRestriction (f : CentralCat.Hom (deloopingOver j hj) X) :
    ∃ (F : C ⥤ X.toGrayCat.EndUnit 0) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (θ : j ⋙ F ≅ X.central.fn 0), NatTrans.IsMonoidal θ.hom ∧ IsRestriction f F θ := by
  have : (positiveToEndUnit k C 0).Additive := inferInstanceAs (𝟭 (PositiveWord C)).Additive
  have : (positiveToEndUnit k C 0).Linear k := inferInstanceAs ((𝟭 (PositiveWord C)).Linear k)
  let θ : ((j ⋙ single C) ⋙ positiveToEndUnit k C 0) ⋙
    LinearGrayCat.Functor.endMap f.functor 0 ≅ X.central.fn 0 := f.compat.iso 0
  have : NatTrans.IsMonoidal θ.hom := f.compat.isMonoidal 0
  refine ⟨(single C ⋙ positiveToEndUnit k C 0) ⋙ LinearGrayCat.Functor.endMap f.functor 0,
    inferInstance, inferInstance, inferInstance, (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator j (single C) _).symm _ ≪≫ θ, ?_, Iso.refl _,
    NatTrans.IsMonoidal.id, fun _ => ⟨rfl, rfl⟩, fun e => ?_⟩
  · change NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.associator j (single C) _).inv _ ≫ θ.hom)
    infer_instance
  · refine Eq.symm ((Category.id_comp _).trans ((Category.id_comp _).trans ?_))
    exact (congrArg (· ≫ _) ((LinearGrayCat.Functor.endMap f.functor 0).map_id _)).trans
      (Category.id_comp _)

/-- A braided functor over `E` from `C` to the endomorphisms of the unit is the restriction of
exactly one morphism over `E`. -/
theorem existsUnique_isRestriction (F : C ⥤ X.toGrayCat.EndUnit 0) [F.Braided] [F.Additive]
    [F.Linear k] (θ : j ⋙ F ≅ X.central.fn 0) [NatTrans.IsMonoidal θ.hom] :
    ∃! f : CentralCat.Hom (deloopingOver j hj) X, IsRestriction f F θ := by
  refine ⟨⟨extendPositive F, fun i => match i with
      | 0 => overCompatIso F θ, fun i => match i with
      | 0 => overCompatIso_isMonoidal F θ, fun e {i j} _ => match i, j with
      | 0, 0 => (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (halfBraiding_unit_square X.central e 0 _ _ _)⟩,
    ⟨singleExtendIso F, singleExtendIso_isMonoidal F, fun a => ⟨_, singleExtendIso_app F a⟩,
      overCompatIso_app F θ⟩, ?_⟩
  rintro f ⟨γ, hγ, happ, hiso⟩
  let Φ : positiveGray C k ⟶ X.toGrayCat := f.functor
  let θ₀ : single C ⋙ onWords Φ ≅ single C ⋙ onWords (extendPositive F) :=
    (Functor.associator _ _ _).symm ≪≫ γ ≪≫ (singleExtendIso F).symm ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal θ₀.hom := by
    simp only [θ₀, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hend : LinearGrayCat.Functor.endMap Φ 0 =
      LinearGrayCat.Functor.endMap (extendPositive F) 0 := by
    refine endMap_eq_of_single θ₀ fun a => ?_
    obtain ⟨p, hp⟩ := happ a
    have hq : (singleExtendIso F).inv.app a = eqToHom (singleExtend_obj F a).symm := by
      rw [← cancel_epi ((singleExtendIso F).hom.app a), Iso.hom_inv_id_app, singleExtendIso_app,
        eqToHom_trans, eqToHom_refl]
    refine ⟨p.trans (singleExtend_obj F a).symm, ?_⟩
    change 𝟙 _ ≫ γ.hom.app a ≫ (singleExtendIso F).inv.app a ≫ 𝟙 _ = _
    rw [hp, hq, Category.id_comp, Category.comp_id, eqToHom_trans]
  refine CentralCat.Hom.ext' (functor_eq_of_endMap_eq hend) fun i e => ?_
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain ⟨p, hp⟩ := happ (j.obj e)
  refine (heq_of_eq (hiso e)).trans ?_
  rw [hp]
  refine (eqToHom_comp_heq _ _).trans (HEq.symm ((heq_of_eq (overCompatIso_app F θ e)).trans ?_))
  rw [singleExtendIso_app]
  exact eqToHom_comp_heq _ _

end ShortProofs.HigherFusion.WittVertices
