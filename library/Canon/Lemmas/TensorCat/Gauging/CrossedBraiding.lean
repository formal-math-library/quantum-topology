/-
The crossed braiding of a de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleGrading
import Canon.Lemmas.CategoryTheory.FiberCategory.TranslationAction

/-!
# The crossed braiding on relative tensor products

Let `T` be a central functor from the representations of a finite group given by the braiding of
`D`, and let the modules over its algebra carry a relative tensor product.  For `M` of degree `g`
and any module `N` the braiding of `D` induces an isomorphism of modules
`M ⊗_A N ≅ T_g N ⊗_A M`.  It is natural, satisfies both twisted hexagons, and commutes with the
translations, all read through the projections from the tensor products of `D`.

## Main definitions

* `TensorCat.Gauging.crossedBraiding`: the isomorphism.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits

universe v₁ u₁ u

namespace TensorCat.Gauging

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of a twisted module carries the action on the second factor of `M ⊗ N` to the
action on the second factor of `N ⊗ M`, up to balancing. -/
theorem IsBalanced.act_braiding {A M N X : C} {a : M ⊗ A ⟶ M} {b : N ⊗ A ⟶ N} {σ τ : A ⟶ A}
    (hτ : τ ≫ σ = 𝟙 A) (ha : IsTwisted σ a) {f : N ⊗ M ⟶ X} (h : IsBalanced (N ◁ σ ≫ b) a f) :
    (α_ M N A).hom ≫ M ◁ b ≫ (β_ M N).hom ≫ f =
      (β_ M N).hom ▷ A ≫ (α_ N M A).hom ≫ N ◁ a ≫ f := by
  have hm : (β_ M A).hom ≫ (β_ A M).hom ≫ M ◁ τ ≫ a = a := by
    have h1 : Pivotal.monodromy M A ≫ M ◁ τ ≫ a = M ◁ τ ≫ monodromyAct a := by
      rw [monodromyAct, ← Category.assoc, ← Category.assoc, Pivotal.monodromy_naturality_right]
    have h2 : M ◁ τ ≫ monodromyAct a = a := by
      rw [ha, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    exact ((Category.assoc _ _ _).symm.trans h1).trans h2
  have hb : b ▷ M ≫ f = (α_ N A M).hom ≫ N ◁ ((β_ A M).hom ≫ M ◁ τ ≫ a) ≫ f := by
    have h1 : b ▷ M = (N ◁ τ) ▷ M ≫ (N ◁ σ ≫ b) ▷ M := by
      rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [h1, Category.assoc, h, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← braiding_naturality_left_assoc]
  rw [braiding_naturality_right_assoc, hb, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc N (β_ M A).hom, hm]

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D}
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

/-- In an idempotent complete category the projections to a relative tensor product split. -/
theorem isSplitEpi_proj [IsIdempotentComplete D]
    (h : T.IsRelativeTensor inferInstance inferInstance) (M N : Mod D T.regularAlgebra.X) :
    IsSplitEpi (proj T M N) :=
  let t : (CentralFunctor.𝔸 T).TargetData ‹_› :=
    { mu := Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
      eps := Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X)
      μ_natural_left := Functor.LaxMonoidal.μ_natural_left (Mod.forget (D := D) T.regularAlgebra.X)
      μ_natural_right :=
        Functor.LaxMonoidal.μ_natural_right (Mod.forget (D := D) T.regularAlgebra.X)
      associativity := Functor.LaxMonoidal.associativity (Mod.forget (D := D) T.regularAlgebra.X)
      left_unitality := Functor.LaxMonoidal.left_unitality (Mod.forget (D := D) T.regularAlgebra.X)
      right_unitality :=
        Functor.LaxMonoidal.right_unitality (Mod.forget (D := D) T.regularAlgebra.X)
      unitIso := h.1.choose
      one_unitIso := h.1.choose_spec.symm
      condition := fun M N => (h.2.2 M N).choose
      isColimit := fun M N => (h.2.2 M N).choose_spec.some
      smul_μ := h.2.1 }
  T.isSplitEpi_mu t M N

/-- In an idempotent complete category the projections stay epimorphisms under right whiskering. -/
theorem epi_proj_whiskerRight [IsIdempotentComplete D]
    (h : T.IsRelativeTensor inferInstance inferInstance) (M N : Mod D T.regularAlgebra.X) (Z : D) :
    Epi (proj T M N ▷ Z) :=
  have := isSplitEpi_proj h M N
  @IsSplitEpi.epi _ _ _ _ _ ⟨⟨⟨section_ (proj T M N) ▷ Z, by
    rw [← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight]⟩⟩⟩

/-- In an idempotent complete category the projections stay epimorphisms under left whiskering. -/
theorem epi_proj_whiskerLeft [IsIdempotentComplete D]
    (h : T.IsRelativeTensor inferInstance inferInstance) (Z : D) (M N : Mod D T.regularAlgebra.X) :
    Epi (Z ◁ proj T M N) :=
  have := isSplitEpi_proj h M N
  @IsSplitEpi.epi _ _ _ _ _ ⟨⟨⟨Z ◁ section_ (proj T M N), by
    rw [← MonoidalCategory.whiskerLeft_comp, IsSplitEpi.id, MonoidalCategory.whiskerLeft_id]⟩⟩⟩

variable (T) in
/-- The projection to `T_g N ⊗_A M`, out of `N ⊗ M`: translating does not change objects. -/
noncomputable def tproj (g : G) (N M : Mod D T.regularAlgebra.X) :
    N.X ⊗ M.X ⟶ ((T.translationFunctor g).obj N ⊗ M).X :=
  proj T ((T.translationFunctor g).obj N) M

variable (T) in
/-- The projection to `T_a N ⊗_A T_a P`, out of `N ⊗ P`. -/
noncomputable def tproj₂ (a : G) (N P : Mod D T.regularAlgebra.X) :
    N.X ⊗ P.X ⟶ ((T.translationFunctor a).obj N ⊗ (T.translationFunctor a).obj P).X :=
  proj T ((T.translationFunctor a).obj N) ((T.translationFunctor a).obj P)

/-- The projection to `T_g N ⊗_A M` is natural. -/
theorem tproj_naturality (g : G) {N N' M M' : Mod D T.regularAlgebra.X} (f' : N ⟶ N')
    (f : M ⟶ M') :
    (f'.hom ⊗ₘ f.hom) ≫ tproj T g N' M' =
      tproj T g N M ≫ ((T.translationFunctor g).map f' ⊗ₘ f).hom :=
  proj_naturality ((T.translationFunctor g).map f') f

variable (T) in
/-- The projection to `M ⊗_A T_h N`, out of `M ⊗ N`. -/
noncomputable def tprojR (h : G) (M N : Mod D T.regularAlgebra.X) :
    M.X ⊗ N.X ⟶ (M ⊗ (T.translationFunctor h).obj N).X :=
  proj T M ((T.translationFunctor h).obj N)

variable (T) in
/-- The projection to `T_g T_h N ⊗_A M`, out of `N ⊗ M`. -/
noncomputable def tproj₃ (g h : G) (N M : Mod D T.regularAlgebra.X) :
    N.X ⊗ M.X ⟶ ((T.translationFunctor g).obj ((T.translationFunctor h).obj N) ⊗ M).X :=
  proj T ((T.translationFunctor g).obj ((T.translationFunctor h).obj N)) M

variable (T) in
/-- The projection to `T_g N ⊗_A T_a M`, out of `N ⊗ M`. -/
noncomputable def tprojB (g a : G) (N M : Mod D T.regularAlgebra.X) :
    N.X ⊗ M.X ⟶ ((T.translationFunctor g).obj N ⊗ (T.translationFunctor a).obj M).X :=
  proj T ((T.translationFunctor g).obj N) ((T.translationFunctor a).obj M)

/-- A morphism of modules whiskered on the right, at the projections. -/
theorem proj_whiskerRight {M M' : Mod D T.regularAlgebra.X} (f : M ⟶ M')
    (N : Mod D T.regularAlgebra.X) : proj T M N ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ proj T M' N :=
  (Functor.LaxMonoidal.μ_natural_left (Mod.forget (D := D) T.regularAlgebra.X) f N).symm

/-- A morphism of modules whiskered on the left, at the projections. -/
theorem proj_whiskerLeft (M : Mod D T.regularAlgebra.X) {N N' : Mod D T.regularAlgebra.X}
    (f : N ⟶ N') : proj T M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ proj T M N' :=
  (Functor.LaxMonoidal.μ_natural_right (Mod.forget (D := D) T.regularAlgebra.X) M f).symm

/-- The projections and the inverse associators. -/
theorem proj_associativity_inv (M N P : Mod D T.regularAlgebra.X) :
    M.X ◁ proj T N P ≫ proj T M (N ⊗ P) ≫ (α_ M N P).inv.hom =
      (α_ M.X N.X P.X).inv ≫ proj T M N ▷ P.X ≫ proj T (M ⊗ N) P := by
  have e : (α_ M N P).hom.hom ≫ (α_ M N P).inv.hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (α_ M N P).hom_inv_id
  rw [Iso.eq_inv_comp, ← reassoc_of% (proj_associativity (T := T) M N P), e, Category.comp_id]

/-- The comparison of composite translations is the identity at the projections. -/
theorem tproj_translationComp_inv (g h : G) (N M : Mod D T.regularAlgebra.X) :
    tproj T (g * h) N M ≫ ((T.translationComp g h).inv.app N ▷ M).hom = tproj₃ T g h N M :=
  (proj_whiskerRight ((T.translationComp g h).inv.app N) M).trans
    ((congrArg (· ≫ tproj₃ T g h N M) (id_whiskerRight N.X M.X)).trans (Category.id_comp _))

/-- The comparison of composite translations is the identity at the projections. -/
theorem tproj₃_translationComp (g h : G) (N M : Mod D T.regularAlgebra.X) :
    tproj₃ T g h N M ≫ ((T.translationComp g h).hom.app N ▷ M).hom = tproj T (g * h) N M :=
  (proj_whiskerRight ((T.translationComp g h).hom.app N) M).trans
    ((congrArg (· ≫ tproj T (g * h) N M) (id_whiskerRight N.X M.X)).trans (Category.id_comp _))

/-- Equal translations have equal projections. -/
theorem tproj_eqToHom {g g' : G} (e : g = g') (N M : Mod D T.regularAlgebra.X) :
    tproj T g N M ≫
        (eqToHom (congrArg (fun m => (T.translationFunctor m).obj N) e) ▷ M).hom =
      tproj T g' N M := by
  subst e
  simp

variable [IsIdempotentComplete D] [BraidedCategory D]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  (h : T.IsRelativeTensor inferInstance inferInstance)
  {g : G} {M : Mod D T.regularAlgebra.X}
  (hM : IsTwisted (translationEnd T g) (T.regularRightAction M))

omit [IsIdempotentComplete D] in
include hβ h in
/-- The projection of `T_g N` and `M` is balanced for the translated action. -/
theorem isBalanced_proj_translation (g : G) (M N : Mod D T.regularAlgebra.X) :
    IsBalanced (N.X ◁ translationEnd T g ≫ T.regularRightAction N) (T.regularRightAction M)
      (tproj T g N M) := by
  have e := isBalanced_proj hβ h ((T.translationFunctor g).obj N) M
  rw [regularRightAction_translationFunctor hβ] at e
  exact e

include hβ h hM in
/-- The braiding of a module of degree `g` descends to an isomorphism of relative tensor
products. -/
theorem exists_crossedBraiding (N : Mod D T.regularAlgebra.X) :
    ∃ c : M ⊗ N ≅ (T.translationFunctor g).obj N ⊗ M,
      proj T M N ≫ c.hom.hom = (β_ M.X N.X).hom ≫ tproj T g N M := by
  have hτ : translationEnd T g⁻¹ ≫ translationEnd T g = 𝟙 T.regularAlgebra.X := by
    rw [translationEnd_comp, inv_mul_cancel, translationEnd_one]
  have hb := isBalanced_proj_translation hβ h g M N
  obtain ⟨c, hc⟩ := exists_proj_desc hβ h M N (hb.braiding hτ hM)
  obtain ⟨d, hd⟩ : ∃ d : (((T.translationFunctor g).obj N) ⊗ M).X ⟶ (M ⊗ N).X,
      tproj T g N M ≫ d = (β_ M.X N.X).inv ≫ proj T M N := by
    have e := (isBalanced_proj hβ h M N).braiding_inv hM
    refine exists_proj_desc hβ h ((T.translationFunctor g).obj N) M ?_
    rw [regularRightAction_translationFunctor hβ]
    exact e
  have hlin : T.regularRightAction (M ⊗ N) ≫ c =
      c ▷ T.regularAlgebra.X ≫ T.regularRightAction ((T.translationFunctor g).obj N ⊗ M) := by
    have := epi_proj_whiskerRight h M N T.regularAlgebra.X
    rw [← cancel_epi (proj T M N ▷ T.regularAlgebra.X), ← Category.assoc,
      proj_regularRightAction hβ h M N, ← comp_whiskerRight_assoc, hc, comp_whiskerRight,
      Category.assoc]
    rw [Category.assoc, Category.assoc, hc, hb.act_braiding hτ hM]
    exact congrArg _ (proj_regularRightAction hβ h ((T.translationFunctor g).obj N) M).symm
  have hcd : c ≫ d = 𝟙 _ := by
    refine proj_hom_ext h M N ?_
    rw [reassoc_of% hc]
    rw [hd, Iso.hom_inv_id_assoc, Category.comp_id]
  have hdc : d ≫ c = 𝟙 _ := by
    refine proj_hom_ext h _ M ?_
    change tproj T g N M ≫ d ≫ c = tproj T g N M ≫ 𝟙 _
    rw [reassoc_of% hd, hc, Category.comp_id, Iso.inv_hom_id_assoc]
  let f : M ⊗ N ⟶ (T.translationFunctor g).obj N ⊗ M :=
    Mod.Hom.mk' c (smul_comp_of_regularRightAction hβ c hlin)
  have hlin' : T.regularRightAction ((T.translationFunctor g).obj N ⊗ M) ≫ d =
      d ▷ T.regularAlgebra.X ≫ T.regularRightAction (M ⊗ N) := by
    calc
      _ = (d ▷ T.regularAlgebra.X ≫ c ▷ T.regularAlgebra.X) ≫
            T.regularRightAction ((T.translationFunctor g).obj N ⊗ M) ≫ d := by
        rw [← comp_whiskerRight, hdc, id_whiskerRight, Category.id_comp]
      _ = _ := by rw [Category.assoc, ← reassoc_of% hlin, hcd, Category.comp_id]
  exact ⟨⟨f, Mod.Hom.mk' d (smul_comp_of_regularRightAction hβ d hlin'), Mod.hom_ext _ _ hcd,
    Mod.hom_ext _ _ hdc⟩, hc⟩

/-- The crossed braiding of a module of degree `g` with any module. -/
noncomputable def crossedBraiding (N : Mod D T.regularAlgebra.X) :
    M ⊗ N ≅ (T.translationFunctor g).obj N ⊗ M :=
  (exists_crossedBraiding hβ h hM N).choose

/-- The crossed braiding lies over the braiding of `D`. -/
theorem proj_crossedBraiding (N : Mod D T.regularAlgebra.X) :
    proj T M N ≫ (crossedBraiding hβ h hM N).hom.hom =
      (β_ M.X N.X).hom ≫ tproj T g N M :=
  (exists_crossedBraiding hβ h hM N).choose_spec

/-- The crossed braiding is natural in both arguments. -/
theorem crossedBraiding_naturality {M' : Mod D T.regularAlgebra.X}
    (hM' : IsTwisted (translationEnd T g) (T.regularRightAction M')) (f : M ⟶ M')
    {N N' : Mod D T.regularAlgebra.X} (f' : N ⟶ N') :
    (f ⊗ₘ f') ≫ (crossedBraiding hβ h hM' N').hom =
      (crossedBraiding hβ h hM N).hom ≫ ((T.translationFunctor g).map f' ⊗ₘ f) := by
  refine Mod.hom_ext _ _ (proj_hom_ext h _ _ ?_)
  simp only [Mod.comp_hom']
  rw [← Category.assoc, ← proj_naturality, Category.assoc, proj_crossedBraiding,
    reassoc_of% (proj_crossedBraiding hβ h hM N), ← tproj_naturality, ← Category.assoc,
    braiding_naturality, Category.assoc]

section Action

variable [∀ a : G, (T.translationFunctor a).Monoidal]
  (hs : ∀ a : G, T.IsTranslationMonoidal inferInstance inferInstance a inferInstance)

omit [IsIdempotentComplete D] [BraidedCategory D] in
include hs in
/-- The tensor comparison of a translation lies over the identity. -/
theorem proj_μ (a : G) (N P : Mod D T.regularAlgebra.X) :
    proj T ((T.translationFunctor a).obj N) ((T.translationFunctor a).obj P) ≫
        (Functor.LaxMonoidal.μ (T.translationFunctor a) N P).hom =
      proj T N P :=
  (hs a).2 N P

omit [IsIdempotentComplete D] [BraidedCategory D] in
include hs in
/-- The inverse tensor comparison of a translation lies over the identity. -/
theorem proj_δ (a : G) (N P : Mod D T.regularAlgebra.X) :
    proj T N P ≫ (Functor.OplaxMonoidal.δ (T.translationFunctor a) N P).hom = tproj₂ T a N P := by
  have e : (Functor.LaxMonoidal.μ (T.translationFunctor a) N P).hom ≫
      (Functor.OplaxMonoidal.δ (T.translationFunctor a) N P).hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (Functor.Monoidal.μ_δ (T.translationFunctor a) N P)
  exact (congrArg (· ≫ _) (proj_μ hs a N P).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg _ e).trans (Category.comp_id _)))

include hs in
/-- The first twisted hexagon of the crossed braiding. -/
theorem crossedBraiding_hexagon_forward (N P : Mod D T.regularAlgebra.X) :
    (α_ M N P).hom ≫ (crossedBraiding hβ h hM (N ⊗ P)).hom ≫
        Functor.OplaxMonoidal.δ (T.translationFunctor g) N P ▷ M ≫
          (α_ ((T.translationFunctor g).obj N) ((T.translationFunctor g).obj P) M).hom =
      (crossedBraiding hβ h hM N).hom ▷ P ≫ (α_ ((T.translationFunctor g).obj N) M P).hom ≫
        (T.translationFunctor g).obj N ◁ (crossedBraiding hβ h hM P).hom := by
  have := epi_proj_whiskerRight h M N P.X
  have e1 : proj T N P ▷ M.X ≫ tproj T g (N ⊗ P) M ≫
      (Functor.OplaxMonoidal.δ (T.translationFunctor g) N P ▷ M).hom =
        tproj₂ T g N P ▷ M.X ≫
          proj T ((T.translationFunctor g).obj N ⊗ (T.translationFunctor g).obj P) M :=
    (congrArg _ (proj_whiskerRight (Functor.OplaxMonoidal.δ (T.translationFunctor g) N P) M)).trans
      ((comp_whiskerRight_assoc _ _ _ _).symm.trans
        (congrArg (fun f => f ▷ M.X ≫ proj T _ M) (proj_δ hs g N P)))
  have e2 : tproj₂ T g N P ▷ M.X ≫
      proj T ((T.translationFunctor g).obj N ⊗ (T.translationFunctor g).obj P) M ≫
        (α_ ((T.translationFunctor g).obj N) ((T.translationFunctor g).obj P) M).hom.hom =
      (α_ N.X P.X M.X).hom ≫ N.X ◁ tproj T g P M ≫
        tproj T g N ((T.translationFunctor g).obj P ⊗ M) :=
    proj_associativity _ _ M
  have e3 : tproj T g N M ▷ P.X ≫ proj T ((T.translationFunctor g).obj N ⊗ M) P ≫
        (α_ ((T.translationFunctor g).obj N) M P).hom.hom =
      (α_ N.X M.X P.X).hom ≫ N.X ◁ proj T M P ≫ tproj T g N (M ⊗ P) :=
    proj_associativity _ M P
  have e4 : tproj T g N (M ⊗ P) ≫
        ((T.translationFunctor g).obj N ◁ (crossedBraiding hβ h hM P).hom).hom =
      N.X ◁ (crossedBraiding hβ h hM P).hom.hom ≫
        tproj T g N ((T.translationFunctor g).obj P ⊗ M) :=
    proj_whiskerLeft _ _
  refine Mod.hom_ext _ _ (proj_hom_ext h _ _ ((cancel_epi (proj T M N ▷ P.X)).1 ?_))
  simp only [Mod.comp_hom']
  rw [reassoc_of% (proj_associativity (T := T) M N P),
    reassoc_of% (proj_crossedBraiding hβ h hM (N ⊗ P)), braiding_naturality_right_assoc,
    reassoc_of% e1, e2, reassoc_of% (proj_whiskerRight (crossedBraiding hβ h hM N).hom P),
    ← comp_whiskerRight_assoc, proj_crossedBraiding, comp_whiskerRight_assoc, reassoc_of% e3, e4,
    ← MonoidalCategory.whiskerLeft_comp_assoc N.X (proj T M P), proj_crossedBraiding,
    braiding_tensor_right_hom]
  simp

omit [∀ a : G, (T.translationFunctor a).Monoidal] in
/-- The second twisted hexagon of the crossed braiding. -/
theorem crossedBraiding_hexagon_reverse {g' : G} {N : Mod D T.regularAlgebra.X}
    (hN : IsTwisted (translationEnd T g') (T.regularRightAction N))
    (hMN : IsTwisted (translationEnd T (g * g')) (T.regularRightAction (M ⊗ N)))
    (P : Mod D T.regularAlgebra.X) :
    (α_ M N P).inv ≫ (crossedBraiding hβ h hMN P).hom ≫
        (T.translationComp g g').inv.app P ▷ (M ⊗ N) ≫
        (α_ ((T.translationFunctor g).obj ((T.translationFunctor g').obj P)) M N).inv =
      M ◁ (crossedBraiding hβ h hN P).hom ≫
        (α_ M ((T.translationFunctor g').obj P) N).inv ≫
        (crossedBraiding hβ h hM ((T.translationFunctor g').obj P)).hom ▷ N := by
  have := epi_proj_whiskerLeft h M.X N P
  have e2 : P.X ◁ proj T M N ≫ tproj₃ T g g' P (M ⊗ N) ≫
        (α_ ((T.translationFunctor g).obj ((T.translationFunctor g').obj P)) M N).inv.hom =
      (α_ P.X M.X N.X).inv ≫ tproj₃ T g g' P M ▷ N.X ≫
        proj T ((T.translationFunctor g).obj ((T.translationFunctor g').obj P) ⊗ M) N :=
    proj_associativity_inv ((T.translationFunctor g).obj ((T.translationFunctor g').obj P)) M N
  have e3 : M.X ◁ tproj T g' P N ≫ proj T M ((T.translationFunctor g').obj P ⊗ N) ≫
        (α_ M ((T.translationFunctor g').obj P) N).inv.hom =
      (α_ M.X P.X N.X).inv ≫ tprojR T g' M P ▷ N.X ≫
        proj T (M ⊗ (T.translationFunctor g').obj P) N :=
    proj_associativity_inv M ((T.translationFunctor g').obj P) N
  have e4 : tprojR T g' M P ≫
        (crossedBraiding hβ h hM ((T.translationFunctor g').obj P)).hom.hom =
      (β_ M.X P.X).hom ≫ tproj₃ T g g' P M :=
    proj_crossedBraiding hβ h hM _
  refine Mod.hom_ext _ _ (proj_hom_ext h _ _ ((cancel_epi (M.X ◁ proj T N P)).1 ?_))
  simp only [Mod.comp_hom']
  rw [reassoc_of% (proj_associativity_inv (T := T) M N P),
    reassoc_of% (proj_crossedBraiding hβ h hMN P), braiding_naturality_left_assoc,
    reassoc_of% (tproj_translationComp_inv g g' P (M ⊗ N)), e2,
    reassoc_of% (proj_whiskerLeft M (crossedBraiding hβ h hN P).hom),
    ← MonoidalCategory.whiskerLeft_comp_assoc M.X (proj T N P), proj_crossedBraiding,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% e3,
    proj_whiskerRight (crossedBraiding hβ h hM ((T.translationFunctor g').obj P)).hom N,
    ← comp_whiskerRight_assoc, e4, comp_whiskerRight_assoc, braiding_tensor_left_hom]
  simp

include hs in
/-- The crossed braiding commutes with the translations. -/
theorem crossedBraiding_action (a : G)
    (hM' : IsTwisted (translationEnd T (a * g * a⁻¹))
      (T.regularRightAction ((T.translationFunctor a).obj M)))
    (N : Mod D T.regularAlgebra.X) :
    (T.translationFunctor a).map (crossedBraiding hβ h hM N).hom ≫
        Functor.OplaxMonoidal.δ (T.translationFunctor a) ((T.translationFunctor g).obj N) M ≫
        (T.translationComp a g).hom.app N ▷ (T.translationFunctor a).obj M =
      Functor.OplaxMonoidal.δ (T.translationFunctor a) M N ≫
        (crossedBraiding hβ h hM' ((T.translationFunctor a).obj N)).hom ≫
        ((T.translationComp (a * g * a⁻¹) a).hom.app N ≫
          eqToHom (congrArg (fun m => (T.translationFunctor m).obj N)
            (inv_mul_cancel_right (a * g) a))) ▷ (T.translationFunctor a).obj M := by
  have e0 : proj T M N ≫ ((T.translationFunctor a).map (crossedBraiding hβ h hM N).hom).hom =
      (β_ M.X N.X).hom ≫ tproj T g N M :=
    proj_crossedBraiding hβ h hM N
  have e1 : tproj T g N M ≫
      (Functor.OplaxMonoidal.δ (T.translationFunctor a) ((T.translationFunctor g).obj N) M).hom ≫
        ((T.translationComp a g).hom.app N ▷ (T.translationFunctor a).obj M).hom =
      tprojB T (a * g) a N M :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (proj_δ hs a ((T.translationFunctor g).obj N) M)))).trans
        (tproj₃_translationComp a g N ((T.translationFunctor a).obj M))
  have e2 : tproj₂ T a M N ≫
      (crossedBraiding hβ h hM' ((T.translationFunctor a).obj N)).hom.hom ≫
        ((T.translationComp (a * g * a⁻¹) a).hom.app N ▷ (T.translationFunctor a).obj M).hom =
      (β_ M.X N.X).hom ≫ tprojB T (a * g * a⁻¹ * a) a N M :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (proj_crossedBraiding hβ h hM' ((T.translationFunctor a).obj N)))).trans
        ((Category.assoc _ _ _).trans (congrArg _
          (tproj₃_translationComp (a * g * a⁻¹) a N ((T.translationFunctor a).obj M))))
  have e3 : tprojB T (a * g * a⁻¹ * a) a N M ≫
      (eqToHom (congrArg (fun m => (T.translationFunctor m).obj N)
        (inv_mul_cancel_right (a * g) a)) ▷ (T.translationFunctor a).obj M).hom =
      tprojB T (a * g) a N M :=
    tproj_eqToHom (inv_mul_cancel_right (a * g) a) N ((T.translationFunctor a).obj M)
  rw [comp_whiskerRight]
  refine Mod.hom_ext _ _ (proj_hom_ext h M N ?_)
  change proj T M N ≫ ((T.translationFunctor a).map (crossedBraiding hβ h hM N).hom).hom ≫ _ ≫ _ =
    proj T M N ≫ (Functor.OplaxMonoidal.δ (T.translationFunctor a) M N).hom ≫ _ ≫ _ ≫ _
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e0).trans
    ((Category.assoc _ _ _).trans (congrArg _ e1)))).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (proj_δ hs a M N)).trans ?_)
  exact (congrArg _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e2).trans ((Category.assoc _ _ _).trans (congrArg _ e3))))

end Action

end TensorCat.Gauging
