import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageProductExists

/-!
# Bases in a level diagram of the Morita 3-category

A Deligne product of coded finite categories has its pairs as an extension base, so every product
of a level diagram of the Morita 3-category has.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k]

/-- A base followed by a linear equivalence is a base. -/
theorem IsExtensionBase.comp_equivalence {E : Type*} [Category E] {X Y : Type w}
    [Category.{w} X] [Abelian X] [Linear k X] [Category.{w} Y] [Abelian Y] [Linear k Y]
    {b : E ⥤ X} (hb : IsExtensionBase k b) (G : X ⥤ Y) [G.IsEquivalence]
    (hG : IsRightExactLinear k G) : IsExtensionBase k (b ⋙ G) where
  bijective A _ _ _ H H' hH hH' :=
    (hb.bijective A (G ⋙ H) (G ⋙ H') (hG.comp hH) (hG.comp hH')).comp
      ((Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft X Y A).obj G)).map_bijective
        H H')
  presentation Z := by
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation (G.objPreimage Z)
    have hw' : G.map g ≫ G.map π ≫ (G.objObjPreimageIso Z).hom = 0 := by
      rw [← Category.assoc, ← G.map_comp, hw, G.map_zero, zero_comp]
    exact ⟨x, y, G.map g, G.map π ≫ (G.objObjPreimageIso Z).hom, hw',
      ⟨IsColimit.ofIsoColimit (CokernelCofork.mapIsColimit _ hc G)
        (Cofork.ext (G.objObjPreimageIso Z) rfl)⟩⟩

/-- The pairs of a Deligne product of coded categories form an extension base. -/
theorem IsDeligneProduct.isExtensionBase_codePair {A B X : FiniteCode k}
    {F : A.Obj ⥤ B.Obj ⥤ X.Obj} (hF : IsDeligneProduct k F) :
    IsExtensionBase k (Functor.uncurry.obj F) := by
  have bij : ∀ (L : Type w) [Category.{w} L] [Abelian L] [Linear k L] (S S' : X.Obj ⥤ L),
      IsRightExactLinear k S → IsRightExactLinear k S' →
      Function.Bijective fun η : S ⟶ S' ↦ Functor.whiskerLeft (Functor.uncurry.obj F) η := by
    intro L _ _ _ S S' hS hS'
    refine ⟨fun η θ h ↦ (hF.map_bijective L S S' hS hS').1
      (NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun b ↦ congr_app h (a, b)))),
      fun θ ↦ ?_⟩
    obtain ⟨η, hη⟩ := (hF.map_bijective L S S' hS hS').2
      { app := fun a ↦
          { app := fun b ↦ θ.app (a, b)
            naturality := fun b b' g ↦ by
              simpa using θ.naturality ((𝟙 a, g) : (a, b) ⟶ (a, b')) }
        naturality := fun a a' f ↦ NatTrans.ext (funext fun b ↦ by
          simpa using θ.naturality ((f, 𝟙 b) : (a, b) ⟶ (a', b))) }
    exact ⟨η, NatTrans.ext (funext fun x ↦ congr_app (congr_app hη x.1) x.2)⟩
  obtain ⟨C, q, hq, hqb, -⟩ := FiniteCode.exists_deligneProduct A B
  obtain ⟨G, hG, ⟨i⟩⟩ := hq.exists_iso X.Obj F hF.isRightExactBilinear
  obtain ⟨H, hH, ⟨j⟩⟩ := hF.exists_iso C.Obj _ hq.isRightExactBilinear
  have hone : ∀ Y : FiniteCode k, IsRightExactLinear k (𝟭 Y.Obj) := fun Y ↦
    ⟨inferInstance, inferInstance, inferInstance⟩
  let i' : q ⋙ G ≅ Functor.uncurry.obj F :=
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by simp [← Functor.map_comp]) :
      q ⋙ G ≅ Functor.uncurry.obj
        (Functor.curry.obj q ⋙ (Functor.whiskeringRight B.Obj C.Obj X.Obj).obj G)) ≪≫
      Functor.uncurry.mapIso i
  let j' : Functor.uncurry.obj F ⋙ H ≅ q :=
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by simp) :
      Functor.uncurry.obj F ⋙ H ≅ Functor.uncurry.obj
        (F ⋙ (Functor.whiskeringRight B.Obj X.Obj C.Obj).obj H)) ≪≫
      Functor.uncurry.mapIso j ≪≫ Functor.currying.counitIso.app q
  obtain ⟨u, -⟩ := hqb.exists_natIso (hone C) (hG.comp hH)
    (q.rightUnitor ≪≫ j'.symm ≪≫ Functor.isoWhiskerRight i'.symm H ≪≫ Functor.associator _ _ _)
  let θ : Functor.uncurry.obj F ⋙ H ⋙ G ≅ Functor.uncurry.obj F ⋙ 𝟭 X.Obj :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j' G ≪≫ i' ≪≫
      (Functor.rightUnitor _).symm
  obtain ⟨v, hv⟩ := (bij X.Obj (H ⋙ G) (𝟭 X.Obj) (hH.comp hG) (hone X)).2 θ.hom
  obtain ⟨v', hv'⟩ := (bij X.Obj (𝟭 X.Obj) (H ⋙ G) (hone X) (hH.comp hG)).2 θ.inv
  let e : H ⋙ G ≅ 𝟭 X.Obj :=
    { hom := v
      inv := v'
      hom_inv_id := (bij X.Obj _ _ (hH.comp hG) (hH.comp hG)).1 (by
        simp only [Functor.whiskerLeft_comp, hv, hv', Iso.hom_inv_id, Functor.whiskerLeft_id'])
      inv_hom_id := (bij X.Obj _ _ (hone X) (hone X)).1 (by
        simp only [Functor.whiskerLeft_comp, hv, hv', Iso.inv_hom_id, Functor.whiskerLeft_id']) }
  have : G.IsEquivalence := (CategoryTheory.Equivalence.mk G H u e).isEquivalence_functor
  exact (hqb.comp_equivalence G hG).of_iso i'

namespace LevelData

variable {m : ℕ} {P : Type} [Preorder P] {L : LevelData k m P}

/-- Every product of a level diagram of the Morita 3-category has its pairs as bases. -/
theorem IsMoritaLevel.isExtensionBase_pairs (hL : L.IsMoritaLevel) {T U W : Fin m → Bool}
    (s : IsColourSum T U W) (i j : P) (h : i ≤ j) :
    IsExtensionBase k ((L.prod s).pairs i j h) :=
  (hL.isDeligneProduct s i j h).isExtensionBase_codePair

end LevelData

end Canon
