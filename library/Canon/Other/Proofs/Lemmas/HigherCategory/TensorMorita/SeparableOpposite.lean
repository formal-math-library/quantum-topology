import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Swap
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.Equivalence
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCongr
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeAbelian
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple.OfProjective
import Canon.Other.Proofs.HigherCategory.TensorMorita.Separable

/-!
# The monoidal opposite of a separable tensor category

The monoidal opposite of a finite tensor category is a finite tensor category. It is separable if
the category is: exchanging the factors of the Deligne product of a category with its monoidal
opposite gives the one for the opposite, and the regular bimodule category flips to the same
module category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

attribute [local instance] mopPreadditive mopLinear mopAbelian mopRigidCategory swapMonoidal
  BimoduleCategory.regular

variable {k : Type w} [Field k]

/-- A finite tensor category with the order of the tensor product reversed. -/
noncomputable def FiniteTensorCat.reversed (C : FiniteTensorCat.{w, v, u} k) :
    FiniteTensorCat.{w, v, u} k :=
  haveI : MonoidalPreadditive C.carrierᴹᵒᵖ :=
    { whiskerLeft_zero := hom_ext MonoidalPreadditive.zero_whiskerRight
      zero_whiskerRight := hom_ext MonoidalPreadditive.whiskerLeft_zero
      whiskerLeft_add := fun _ _ ↦ hom_ext (MonoidalPreadditive.add_whiskerRight _ _)
      add_whiskerRight := fun _ _ ↦ hom_ext (MonoidalPreadditive.whiskerLeft_add _ _) }
  haveI : MonoidalLinear k C.carrierᴹᵒᵖ :=
    { whiskerLeft_smul := fun _ _ _ r _ ↦ hom_ext (MonoidalLinear.smul_whiskerRight r _ _)
      smul_whiskerRight := fun r _ _ _ _ ↦ hom_ext (MonoidalLinear.whiskerLeft_smul _ r _) }
  haveI : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  haveI : (unmopFunctor C.carrier).Additive := ⟨rfl⟩
  haveI : (unmopFunctor C.carrier).Linear k := ⟨fun _ _ ↦ rfl⟩
  haveI : IsFiniteCategory k C.carrierᴹᵒᵖ :=
    isFiniteCategory_of_equivalence (unmopFunctor C.carrier)
  { carrier := C.carrierᴹᵒᵖ }

variable {C P : FiniteTensorCat.{w, w, w + 1} k}

/-- A functor on pairs of objects of `C` and of its monoidal opposite, read as one on pairs for
the monoidal opposite. -/
noncomputable def reversedBox (box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier) :
    C.reversed.carrier × C.reversed.carrierᴹᵒᵖ ⥤ P.carrier :=
  CategoryTheory.Prod.swap C.carrierᴹᵒᵖ C.carrierᴹᵒᵖᴹᵒᵖ ⋙
    (MonoidalOpposite.mopMopEquivalence C.carrier).functor.prod (𝟭 C.carrierᴹᵒᵖ) ⋙ box

noncomputable instance (box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier) [box.Monoidal] :
    (reversedBox box).Monoidal :=
  inferInstanceAs (CategoryTheory.Prod.swap C.carrierᴹᵒᵖ C.carrierᴹᵒᵖᴹᵒᵖ ⋙
    (MonoidalOpposite.mopMopEquivalence C.carrier).functor.prod (𝟭 C.carrierᴹᵒᵖ) ⋙ box).Monoidal

/-- The exchanged functor of pairs of a Deligne product is a Deligne product. -/
theorem isDeligneProduct_reversedBox {box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier}
    (h : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor C.carrier) ⋙ box))) :
    IsDeligneProduct k (Functor.curry.obj
      ((𝟭 C.reversed.carrier).prod (mopFunctor C.reversed.carrier) ⋙ reversedBox box)) := by
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  have : (unmopFunctor C.carrier).Additive := ⟨rfl⟩
  have : (unmopFunctor C.carrier).Linear k := ⟨fun _ _ ↦ rfl⟩
  have h₁ : IsDeligneProduct k (Functor.curry.obj
      ((unmopFunctor C.carrier).prod (mopFunctor C.carrier) ⋙ box)) :=
    h.precomp (unmopFunctor C.carrier) (NatIso.ofComponents
      (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
  exact h₁.swap.precomp (unmopFunctor C.carrier) (NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- A flip of the regular bimodule category of `C` is one of the regular bimodule category of its
monoidal opposite. -/
theorem isFlipToLeft_reversedBox (box : C.carrier × C.carrierᴹᵒᵖ ⥤ P.carrier) [box.Monoidal]
    {M : FiniteBimoduleCat.{w, w, w + 1} k P.carrier (FiniteTensorCat.vect k).carrier}
    (h : IsFlipToLeft box (FiniteTensorCat.regularBimodule k C) M) :
    IsFlipToLeft (reversedBox box) (FiniteTensorCat.regularBimodule k C.reversed) M := by
  obtain ⟨e, iso, h₁, h₂, h₃, h₄, h₅⟩ := h
  let E : C.carrier ≌ M.carrier := e
  let Ψ (a b x : C.carrier) :
      E.functor.obj ((a ⊗ x) ⊗ b) ≅ box.obj (a, mop b) ⊙ₗ E.functor.obj x := iso a b x
  have Ψ₃ : ∀ (a b : C.carrier) {x x' : C.carrier} (f : x ⟶ x'),
      (Ψ a b x).hom ≫ box.obj (a, mop b) ⊴ₗ E.functor.map f =
        E.functor.map ((a ◁ f) ▷ b) ≫ (Ψ a b x').hom := fun a b _ _ f ↦ (h₃ a b f).symm
  refine ⟨(MonoidalOpposite.unmopEquiv C.carrier).trans E,
    fun c d m ↦ E.functor.mapIso (α_ d.unmop m.unmop c.unmop).symm ≪≫ Ψ d.unmop c.unmop m.unmop,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro c c' f d m
    change E.functor.map (d.unmop ◁ (m.unmop ◁ f.unmop)) ≫
        E.functor.map (α_ d.unmop m.unmop c'.unmop).inv ≫ (Ψ d.unmop c'.unmop m.unmop).hom =
      (E.functor.map (α_ d.unmop m.unmop c.unmop).inv ≫ (Ψ d.unmop c.unmop m.unmop).hom) ≫
        box.map ((𝟙 d.unmop, f.unmop.mop) : (d.unmop, c) ⟶ (d.unmop, c')) ⊵ₗ E.functor.obj m.unmop
    refine Eq.trans ?_ ((congrArg (E.functor.map _ ≫ ·) (h₂ d.unmop f.unmop m.unmop)).trans
      (Category.assoc _ _ _).symm)
    exact (E.functor.map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ E.functor.map t ≫ _) (associator_inv_naturality_right _ _ _)).trans
        (E.functor.map_comp_assoc _ _ _))
  · intro c d d' g m
    change E.functor.map (g.unmop ▷ (m.unmop ⊗ c.unmop)) ≫
        E.functor.map (α_ d'.unmop m.unmop c.unmop).inv ≫ (Ψ d'.unmop c.unmop m.unmop).hom =
      (E.functor.map (α_ d.unmop m.unmop c.unmop).inv ≫ (Ψ d.unmop c.unmop m.unmop).hom) ≫
        box.map ((g.unmop, 𝟙 c) : (d.unmop, c) ⟶ (d'.unmop, c)) ⊵ₗ E.functor.obj m.unmop
    refine Eq.trans ?_ ((congrArg (E.functor.map _ ≫ ·) (h₁ g.unmop c.unmop m.unmop)).trans
      (Category.assoc _ _ _).symm)
    exact (E.functor.map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ E.functor.map t ≫ _) (associator_inv_naturality_left _ _ _)).trans
        (E.functor.map_comp_assoc _ _ _))
  · intro c d m m' f
    change E.functor.map (d.unmop ◁ (f.unmop ▷ c.unmop)) ≫
        E.functor.map (α_ d.unmop m'.unmop c.unmop).inv ≫ (Ψ d.unmop c.unmop m'.unmop).hom =
      (E.functor.map (α_ d.unmop m.unmop c.unmop).inv ≫ (Ψ d.unmop c.unmop m.unmop).hom) ≫
        box.obj (d.unmop, c) ⊴ₗ E.functor.map f.unmop
    refine Eq.trans ?_ ((congrArg (E.functor.map _ ≫ ·) (h₃ d.unmop c.unmop f.unmop)).trans
      (Category.assoc _ _ _).symm)
    exact (E.functor.map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ E.functor.map t ≫ _) (associator_inv_naturality_middle _ _ _)).trans
        (E.functor.map_comp_assoc _ _ _))
  · rintro ⟨a⟩ ⟨a'⟩ ⟨b⟩ ⟨b'⟩ ⟨x⟩
    have h := h₄ b b' a a' x
    change (Ψ (b ⊗ b') (a' ⊗ a) x).hom ≫
        (Functor.Monoidal.μIso box (b, mop a) (b', mop a')).inv ⊵ₗ E.functor.obj x ≫
          (αₗ _ _ (E.functor.obj x)).hom =
      E.functor.map ((α_ ((b ⊗ b') ⊗ x) a' a).inv ≫
          ((α_ b b' x).hom ▷ a' ≫ (α_ b (b' ⊗ x) a').hom) ▷ a) ≫
        (Ψ b a ((b' ⊗ x) ⊗ a')).hom ≫ box.obj (b, mop a) ⊴ₗ (Ψ b' a' x).hom at h
    change (E.functor.map (α_ (b ⊗ b') x (a' ⊗ a)).inv ≫ (Ψ (b ⊗ b') (a' ⊗ a) x).hom) ≫
        (Functor.Monoidal.μIso (reversedBox box) (mop a, mop (mop b))
          (mop a', mop (mop b'))).inv ⊵ₗ E.functor.obj x ≫
          (αₗ (box.obj (b, mop a)) (box.obj (b', mop a')) (E.functor.obj x)).hom =
      E.functor.map ((α_ b b' (x ⊗ (a' ⊗ a))).hom ≫
          b ◁ (b' ◁ (α_ x a' a).inv ≫ (α_ b' (x ⊗ a') a).inv)) ≫
        (E.functor.map (α_ b (b' ⊗ (x ⊗ a')) a).inv ≫ (Ψ b a (b' ⊗ (x ⊗ a'))).hom) ≫
          box.obj (b, mop a) ⊴ₗ (E.functor.map (α_ b' x a').inv ≫ (Ψ b' a' x).hom)
    have hμ : (Functor.Monoidal.μIso (reversedBox box) (mop a, mop (mop b))
          (mop a', mop (mop b'))).inv =
        (Functor.Monoidal.μIso box (b, mop a) (b', mop a')).inv := by
      change box.map _ ≫ box.map _ ≫ _ = _
      rw [← box.map_comp_assoc]
      refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      refine (congrArg box.map ?_).trans (box.map_id _)
      exact Prod.ext (Category.id_comp _) (Category.id_comp _)
    rw [hμ, Category.assoc]
    refine (congrArg (E.functor.map _ ≫ ·) h).trans ?_
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% Ψ₃]
    simp only [← E.functor.map_comp_assoc]
    congr 2
    monoidal
  · rintro ⟨x⟩
    have h := h₅ x
    change (Ψ (𝟙_ _) (𝟙_ _) x).hom ≫
        (Functor.Monoidal.εIso box).inv ⊵ₗ E.functor.obj x ≫ (λₗ (E.functor.obj x)).hom =
      E.functor.map ((ρ_ (𝟙_ C.carrier ⊗ x)).hom ≫ (λ_ x).hom) at h
    change (E.functor.map (α_ (𝟙_ C.carrier) x (𝟙_ C.carrier)).inv ≫
        (Ψ (𝟙_ _) (𝟙_ _) x).hom) ≫
        (Functor.Monoidal.εIso (reversedBox box)).inv ⊵ₗ E.functor.obj x ≫
          (λₗ (E.functor.obj x)).hom =
      E.functor.map ((λ_ (x ⊗ 𝟙_ C.carrier)).hom ≫ (ρ_ x).hom)
    have hε : (Functor.Monoidal.εIso (reversedBox box)).inv =
        (Functor.Monoidal.εIso box).inv := by
      change box.map _ ≫ box.map _ ≫ _ = _
      rw [← box.map_comp_assoc]
      refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      refine (congrArg box.map ?_).trans (box.map_id _)
      exact Prod.ext (Category.id_comp _) (Category.id_comp _)
    rw [hε, Category.assoc]
    refine (congrArg (E.functor.map _ ≫ ·) h).trans ((E.functor.map_comp _ _).symm.trans ?_)
    congr 1
    monoidal

/-- The monoidal opposite of a separable tensor category is separable. -/
theorem IsSeparableTensorCategory.reversed (hC : IsSeparableTensorCategory C) :
    IsSeparableTensorCategory C.reversed := by
  obtain ⟨hss, P, box, hbox, hP, M, hflip, hM⟩ := hC
  have := C.reversed.isFiniteCategory.finiteDimensional_hom
  exact ⟨isSemisimpleCategory_of_forall_projective k fun X ↦
      (MonoidalOpposite.mopEquiv C.carrier).toAdjunction.map_projective _
        (projective_of_isSemisimpleCategory X.unmop),
    P, reversedBox box, inferInstance, isDeligneProduct_reversedBox hP, M,
    isFlipToLeft_reversedBox box hflip, hM⟩

/-- The monoidal opposite of a separable tensor category is monoidally and linearly equivalent to
a separable tensor category. -/
theorem IsSeparableTensorCategory.exists_equivalence_mop (hC : IsSeparableTensorCategory C) :
    ∃ (E : FiniteTensorCat.{w, w, w + 1} k) (e : E.carrier ⥤ C.carrierᴹᵒᵖ) (_ : e.Monoidal),
      IsSeparableTensorCategory E ∧ e.IsEquivalence ∧
        IsRightExactLinear k (e ⋙ unmopFunctor C.carrier) := by
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  exact ⟨C.reversed, 𝟭 C.carrierᴹᵒᵖ, (inferInstance : (𝟭 C.carrierᴹᵒᵖ).Monoidal), hC.reversed,
    inferInstanceAs (𝟭 C.carrierᴹᵒᵖ).IsEquivalence,
    ⟨⟨rfl⟩, ⟨fun _ _ ↦ rfl⟩,
      (inferInstance : PreservesFiniteColimits (unmopFunctor C.carrier))⟩⟩

end Canon
