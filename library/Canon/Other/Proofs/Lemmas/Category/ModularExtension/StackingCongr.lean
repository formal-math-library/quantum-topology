import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Lemmas.Category.Braided.Equivalence
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Swap
import Canon.Other.Proofs.Lemmas.Category.Fusion.Tensor
import Canon.Other.Proofs.Lemmas.Category.Modular.MapTwist
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive

/-!
# Stacking respects equivalences

A ribbon Deligne product may be read through braided linear equivalences of factors with positive
dimensions, which preserve twists, and a condensation may be read at an isomorphic object. Hence
stacking only sees the equivalence classes of the two extensions that are stacked.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

section Deligne

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [Linear k C']
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]

/-- A bifunctor that exhibits a Deligne product still does so after an equivalence in the first
variable, and so does any bifunctor isomorphic to the composite. -/
theorem IsDeligneProduct.precomp {B : C ⥤ D ⥤ P} (h : IsDeligneProduct k B) (H : C' ⥤ C)
    [H.IsEquivalence] [H.Additive] [H.Linear k] {B' : C' ⥤ D ⥤ P} (e : H ⋙ B ≅ B') :
    IsDeligneProduct k B' := by
  let c := H.asEquivalence
  have : c.functor.Additive := inferInstanceAs H.Additive
  have : c.functor.Linear k := inferInstanceAs (H.Linear k)
  refine ⟨⟨fun X => (h.isRightExactBilinear.rightExactLinear_left (H.obj X)).of_iso (e.app X),
    fun Y => IsRightExactLinear.of_iso (((Functor.whiskeringRight C' _ _).obj
      ((evaluation D P).obj Y)).mapIso e)
          ?_⟩, fun A _ _ _ F hF => ?_, fun A _ _ _ G G' hG hG' => ?_⟩
  · obtain ⟨_, _, _⟩ := h.isRightExactBilinear.rightExactLinear_right Y
    exact ⟨inferInstanceAs (H ⋙ B.flip.obj Y).Additive,
      inferInstanceAs ((H ⋙ B.flip.obj Y).Linear k),
      comp_preservesFiniteColimits H (B.flip.obj Y)⟩
  · obtain ⟨G, hG, ⟨φ⟩⟩ := h.exists_iso A (c.inverse ⋙ F)
      ⟨fun X => hF.rightExactLinear_left _, fun Y => by
        obtain ⟨_, _, _⟩ := hF.rightExactLinear_right Y
        exact ⟨inferInstanceAs (c.inverse ⋙ F.flip.obj Y).Additive,
          inferInstanceAs ((c.inverse ⋙ F.flip.obj Y).Linear k),
          comp_preservesFiniteColimits c.inverse (F.flip.obj Y)⟩⟩
    exact ⟨G, hG, ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator H B _ ≪≫
      Functor.isoWhiskerLeft H φ ≪≫ (Functor.associator H c.inverse F).symm ≪≫
      Functor.isoWhiskerRight c.unitIso.symm F ≪≫ F.leftUnitor⟩⟩
  · let W := Functor.whiskeringRight D P A
    let i : ∀ K : P ⥤ A, H ⋙ B ⋙ W.obj K ≅ B' ⋙ W.obj K := fun K =>
      (Functor.associator H B _).symm ≪≫ Functor.isoWhiskerRight e (W.obj K)
    have hm : ∀ η : G ⟶ G', Functor.whiskerLeft B' (W.map η) = (i G).inv ≫
        Functor.whiskerLeft H (Functor.whiskerLeft B (W.map η)) ≫ (i G').hom := fun η => by
      rw [Iso.eq_inv_comp]
      ext X Y
      simp [i, W, η.naturality]
    have hH : Function.Bijective fun t : B ⋙ W.obj G ⟶ B ⋙ W.obj G' =>
        Functor.whiskerLeft H t :=
      ⟨(c.congrLeft (E := D ⥤ A)).inverse.map_injective,
        (c.congrLeft (E := D ⥤ A)).inverse.map_surjective⟩
    refine Function.Bijective.of_comp_iff'
        ((Iso.homCongr (i G).symm (i G').symm).bijective) _ |>.1 ?_
    convert hH.comp (h.map_bijective A G G' hG hG') using 1
    funext η
    simp [hm, W]

end Deligne

section RibbonDeligne

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C'] [RigidCategory C'] [BraidedCategory C']
  [RibbonCategory C']
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [RigidCategory P] [BraidedCategory P]
  [RibbonCategory P]

/-- A ribbon Deligne product read through a braided equivalence of the first factor that keeps
twists is a ribbon Deligne product. -/
theorem IsRibbonDeligneProduct.precomp {G : C × D ⥤ P} [G.Monoidal]
    (h : IsRibbonDeligneProduct k G) (H : C' ⥤ C) [H.IsEquivalence] [H.Braided] [H.Additive]
    [H.Linear k] (hC' : IsTensorCategory k C')
    (hH : ∀ X, H.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (H.obj X)).hom) :
    IsRibbonDeligneProduct k (H.prod (𝟭 D) ⋙ G) where
  isDeligneProduct := by
    exact h.isDeligneProduct.precomp H
      (NatIso.ofComponents fun X => NatIso.ofComponents fun Y => Iso.refl _)
  map_braiding X Y := by
    have hb := h.map_braiding (H.obj X.1, X.2) (H.obj Y.1, Y.2)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc]
    change μ G (H.obj X.1, X.2) (H.obj Y.1, Y.2) ≫ _ =
      (β_ (G.obj (H.obj X.1, X.2)) (G.obj (H.obj Y.1, Y.2))).hom ≫
        μ G (H.obj Y.1, Y.2) (H.obj X.1, X.2) ≫ _
    rw [← reassoc_of% hb, ← G.map_comp, ← G.map_comp]
    congr 2
    ext
    · simp [Functor.LaxBraided.braided]
    · simp
  map_twist X := by
    refine Eq.trans ?_ (h.map_twist (H.obj X.1, X.2))
    exact congrArg G.map (Prod.ext (hH X.1) rfl)
  isTensorCategory_left := hC'
  isTensorCategory_right := h.isTensorCategory_right
  isTensorCategory_target := h.isTensorCategory_target

/-- A ribbon Deligne product read through a braided equivalence of the second factor that keeps
twists is a ribbon Deligne product. -/
theorem IsRibbonDeligneProduct.precomp_right {G : D × C ⥤ P} [G.Monoidal]
    (h : IsRibbonDeligneProduct k G) (H : C' ⥤ C) [H.IsEquivalence] [H.Braided] [H.Additive]
    [H.Linear k] (hC' : IsTensorCategory k C')
    (hH : ∀ X, H.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (H.obj X)).hom) :
    IsRibbonDeligneProduct k ((𝟭 D).prod H ⋙ G) where
  isDeligneProduct := by
    have h₁ := (h.isDeligneProduct.swap.precomp H
      (B' := Functor.curry.obj (H.prod (𝟭 D) ⋙ CategoryTheory.Prod.swap C D ⋙ G))
      (NatIso.ofComponents fun X => NatIso.ofComponents fun Y => Iso.refl _)).swap
    exact h₁.precomp (𝟭 D) (NatIso.ofComponents fun X => NatIso.ofComponents fun Y => Iso.refl _)
  map_braiding X Y := by
    have hb := h.map_braiding (X.1, H.obj X.2) (Y.1, H.obj Y.2)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc]
    change μ G (X.1, H.obj X.2) (Y.1, H.obj Y.2) ≫ _ =
      (β_ (G.obj (X.1, H.obj X.2)) (G.obj (Y.1, H.obj Y.2))).hom ≫
        μ G (Y.1, H.obj Y.2) (X.1, H.obj X.2) ≫ _
    rw [← reassoc_of% hb, ← G.map_comp, ← G.map_comp]
    congr 2
    ext
    · simp
    · simp [Functor.LaxBraided.braided]
  map_twist X := by
    refine Eq.trans ?_ (h.map_twist (X.1, H.obj X.2))
    exact congrArg G.map (Prod.ext rfl (hH X.2))
  isTensorCategory_left := h.isTensorCategory_left
  isTensorCategory_right := hC'
  isTensorCategory_target := h.isTensorCategory_target

end RibbonDeligne

section Condensation

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {Q : Type u₁} [Category.{v₁} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [IsFusionCategory ℂ Q]
  {P : Type u₂} [Category.{v₂} P] [Abelian P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] [RigidCategory P] [BraidedCategory P]
  [IsFusionCategory ℂ P]

/-- A condensation with an embedding may be read at an isomorphic condensed object and through an
isomorphic monoidal functor. -/
theorem exists_condensation_of_iso {φ φ' : Q} (e : φ ≅ φ') {T T' : B ⥤ Q} [T.Monoidal]
    [T'.Monoidal] (t : T ≅ T') [NatTrans.IsMonoidal t.hom] {I : B ⥤ P} [I.Monoidal]
    (F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ P) [F.Braided] [F.Additive]
    [F.Linear ℂ] (hF : IsCondensation ℂ φ F)
    (J : B ⥤ (centralizer (ObjectProperty.singleton φ)).FullSubcategory) [J.Monoidal]
    (i : J ⋙ (centralizer _).ι ≅ T) (j : J ⋙ F ≅ I) [NatTrans.IsMonoidal i.hom]
    [NatTrans.IsMonoidal j.hom] :
    ∃ (F' : (centralizer (ObjectProperty.singleton φ')).FullSubcategory ⥤ P) (_ : F'.Braided)
      (_ : F'.Additive) (_ : F'.Linear ℂ), IsCondensation ℂ φ' F' ∧
      ∃ (J' : B ⥤ (centralizer (ObjectProperty.singleton φ')).FullSubcategory) (_ : J'.Monoidal)
        (i' : J' ⋙ (centralizer _).ι ≅ T') (j' : J' ⋙ F' ≅ I),
        NatTrans.IsMonoidal i'.hom ∧ NatTrans.IsMonoidal j'.hom := by
  have hK : centralizer (ObjectProperty.singleton φ) =
      centralizer (ObjectProperty.singleton φ') := by
    ext X
    constructor <;> intro h Y hY <;> obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
    · exact (h φ ((ObjectProperty.singleton_iff _ _).2 rfl)).of_iso_right e
    · exact (h φ' ((ObjectProperty.singleton_iff _ _).2 rfl)).of_iso_right e.symm
  obtain ⟨⟨u⟩, hr, R, ⟨adj⟩, ⟨eR⟩⟩ := hF
  have key : ∀ (K' : ObjectProperty Q) [K'.IsMonoidal],
      centralizer (ObjectProperty.singleton φ) = K' →
      ∃ (F' : K'.FullSubcategory ⥤ P) (_ : F'.Braided) (_ : F'.Additive) (_ : F'.Linear ℂ),
        ((∀ Y : P, ∃ X, Nonempty (Retract Y (F'.obj X))) ∧ ∃ R' : P ⥤ K'.FullSubcategory,
          Nonempty (F' ⊣ R') ∧ Nonempty ((R'.obj (𝟙_ P)).obj ≅ 𝟙_ Q ⊞ φ')) ∧
        ∃ (J' : B ⥤ K'.FullSubcategory) (_ : J'.Monoidal) (i' : J' ⋙ K'.ι ≅ T')
          (j' : J' ⋙ F' ≅ I), NatTrans.IsMonoidal i'.hom ∧ NatTrans.IsMonoidal j'.hom := by
    rintro K' _ rfl
    exact ⟨F, inferInstance, inferInstance, inferInstance,
      ⟨hr, R, ⟨adj⟩, ⟨eR ≪≫ biprod.mapIso (Iso.refl _) e⟩⟩, J, inferInstance, i ≪≫ t, j,
      by rw [Iso.trans_hom]; infer_instance, inferInstance⟩
  obtain ⟨F', b, a, l, hF', h'⟩ := key _ hK
  exact ⟨F', b, a, l, ⟨⟨(e.symm ⊗ᵢ e.symm) ≪≫ u⟩, hF'⟩, h'⟩

end Condensation

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E]

set_option backward.isDefEq.respectTransparency false in
/-- Stacking only sees the class of the result. -/
theorem IsStacking.of_isEquivalent {M : MinimalModularExtension B} {N : MinimalModularExtension E}
    {P P' : MinimalModularExtension B} (h : M.IsStacking N P) (h' : P.IsEquivalent P') :
    M.IsStacking N P' := by
  obtain ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, _, _, _, _, _, _, _, hQ, _, _, G, hGm, hG, F, _, _, _,
    ⟨ht, hr, R, ⟨adj⟩, ⟨eR⟩⟩, J, _, i, j, hi, hj⟩ := h
  obtain ⟨H, _, _, _, _, k, hk⟩ := h'
  refine ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hQ, inferInstance, inferInstance,
    G, hGm, hG,
    F ⋙ H, inferInstance, inferInstance, inferInstance,
    ⟨ht, fun Y => ?_, H.asEquivalence.inverse ⋙ R,
      ⟨adj.comp H.asEquivalence.toAdjunction⟩, ⟨?_⟩⟩,
    J, inferInstance, i,
    (Functor.associator J F H).symm ≪≫ Functor.isoWhiskerRight j H ≪≫ k, hi, ?_⟩
  · obtain ⟨X, ⟨r⟩⟩ := hr (H.asEquivalence.inverse.obj Y)
    exact ⟨X, ⟨(Retract.ofIso (H.asEquivalence.counitIso.app Y).symm).trans (r.map H)⟩⟩
  · exact (centralizer _).ι.mapIso (R.mapIso (H.asEquivalence.inverse.mapIso
      (Functor.Monoidal.εIso H) ≪≫ (H.asEquivalence.unitIso.app _).symm)) ≪≫ eR
  · exact inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator J F H).inv ≫ Functor.whiskerRight j.hom H ≫ k.hom))

/-- Stacking depends only on the class of the first extension, among extensions with positive
dimensions. -/
theorem IsStacking.of_isEquivalent_left {M M' : MinimalModularExtension B}
    {N : MinimalModularExtension E} {P : MinimalModularExtension B} (h : M.IsStacking N P)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier) (he : M.IsEquivalent M') :
    M'.IsStacking N P := by
  let := M.ribbon
  let := M'.ribbon
  let := N.ribbon
  obtain ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, _, _, _, _, _, _, _, hQ, _, _, G, hGm, hG, F, _, _, _,
    hF, J, _, i, j, hi, hj⟩ := h
  obtain ⟨H, _, _, _, _, k, hk⟩ := he.symm
  have hC' : IsTensorCategory ℂ M'.carrier := IsFusionCategory.isTensorCategory ℂ M'.carrier
  have hH := map_twist_of_braided hM' hM H
  let G' : M'.carrier × N.carrier ⥤ Q := H.prod (𝟭 N.carrier) ⋙ G
  let s : firstFactor M'.carrier N.carrier ⋙ H.prod (𝟭 N.carrier) ≅
      H ⋙ firstFactor M.carrier N.carrier :=
    NatIso.ofComponents (fun X => Iso.refl _) fun f => by ext <;> simp [firstFactor]
  have hε : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
      ε (firstFactor C N.carrier) = 𝟙 _ := fun C _ _ => rfl
  have hμ : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X Y : C),
      μ (firstFactor C N.carrier) X Y = (𝟙 (X ⊗ Y), (λ_ (𝟙_ N.carrier)).hom) := fun C _ _ X Y => rfl
  have : NatTrans.IsMonoidal s.hom :=
    { unit := by
        simp only [s, NatIso.ofComponents_hom_app, Iso.refl_hom, comp_ε, hε]
        ext <;> simp [firstFactor]
      tensor := fun X Y => by
        simp only [s, NatIso.ofComponents_hom_app, Iso.refl_hom, comp_μ, hμ]
        ext <;> simp [firstFactor] }
  let t : M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G ≅
      M'.incl ⋙ firstFactor M'.carrier N.carrier ⋙ G' :=
    Functor.isoWhiskerRight k.symm (firstFactor M.carrier N.carrier ⋙ G) ≪≫
      Functor.associator M'.incl H _ ≪≫
      Functor.isoWhiskerLeft M'.incl ((Functor.associator H _ G).symm ≪≫
        Functor.isoWhiskerRight s.symm G ≪≫ Functor.associator _ _ G)
  have : NatTrans.IsMonoidal t.hom := by
    simp only [t, Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom]
    infer_instance
  obtain ⟨F', hb, ha, hl, hF', J', hJ', i', j', hi', hj'⟩ :=
    exists_condensation_of_iso (φ' := G'.obj (M'.incl.obj f, N.incl.obj g))
      (G.mapIso (Iso.prod (k.app f).symm (Iso.refl (N.incl.obj g)))) t F hF J i j
  exact ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hQ, inferInstance, inferInstance,
    G', inferInstance, hG.precomp H hC' hH, F', hb, ha, hl, hF', J', hJ', i', j', hi', hj'⟩

/-- Stacking depends only on the class of the second extension, among extensions with positive
dimensions. -/
theorem IsStacking.of_isEquivalent_right {M : MinimalModularExtension B}
    {N N' : MinimalModularExtension E} {P : MinimalModularExtension B} (h : M.IsStacking N P)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier)
    (hN' : letI := N'.ribbon; HasPositiveDimensions N'.carrier) (he : N.IsEquivalent N') :
    M.IsStacking N' P := by
  let := M.ribbon
  let := N.ribbon
  let := N'.ribbon
  obtain ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, _, _, _, _, _, _, _, hQ, _, _, G, hGm, hG, F, _, _, _,
    hF, J, _, i, j, hi, hj⟩ := h
  obtain ⟨H, _, _, _, _, k, hk⟩ := he.symm
  have hC' : IsTensorCategory ℂ N'.carrier := IsFusionCategory.isTensorCategory ℂ N'.carrier
  have hH := map_twist_of_braided hN' hN H
  let G' : M.carrier × N'.carrier ⥤ Q := (𝟭 M.carrier).prod H ⋙ G
  let s : firstFactor M.carrier N'.carrier ⋙ (𝟭 M.carrier).prod H ≅
      firstFactor M.carrier N.carrier :=
    NatIso.ofComponents (fun X => Iso.prod (Iso.refl X) (Functor.Monoidal.εIso H).symm)
      fun f => by ext <;> simp [firstFactor]
  have hε : ∀ (D : Type u') [Category.{v'} D] [MonoidalCategory D],
      ε (firstFactor M.carrier D) = 𝟙 _ := fun D _ _ => rfl
  have hμ : ∀ (D : Type u') [Category.{v'} D] [MonoidalCategory D] (X Y : M.carrier),
      μ (firstFactor M.carrier D) X Y = (𝟙 (X ⊗ Y), (λ_ (𝟙_ D)).hom) := fun D _ _ X Y => rfl
  have : NatTrans.IsMonoidal s.hom :=
    { unit := by
        simp only [s, NatIso.ofComponents_hom_app, comp_ε, hε]
        ext <;> simp [firstFactor]
      tensor := fun X Y => by
        simp only [s, NatIso.ofComponents_hom_app, comp_μ, hμ]
        ext
        · simp [firstFactor]
        · simp [firstFactor, ← cancel_epi (ε H ⊗ₘ ε H), tensorHom_def, ← whisker_exchange_assoc] }
  let t : M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G ≅
      M.incl ⋙ firstFactor M.carrier N'.carrier ⋙ G' :=
    Functor.isoWhiskerLeft M.incl
      (Functor.isoWhiskerRight s.symm G ≪≫ Functor.associator _ _ G)
  have : NatTrans.IsMonoidal t.hom := by
    simp only [t, Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom]
    infer_instance
  obtain ⟨F', hb, ha, hl, hF', J', hJ', i', j', hi', hj'⟩ :=
    exists_condensation_of_iso (φ' := G'.obj (M.incl.obj f, N'.incl.obj g))
      (G.mapIso (Iso.prod (Iso.refl (M.incl.obj f)) (k.app g).symm)) t F hF J i j
  exact ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hQ, inferInstance, inferInstance,
    G', inferInstance, hG.precomp_right H hC' hH, F', hb, ha, hl, hF', J', hJ', i', j', hi', hj'⟩

end MinimalModularExtension

end Canon
